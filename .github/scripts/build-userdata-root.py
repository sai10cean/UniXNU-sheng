#!/usr/bin/env python3
"""Stream a userdata-root.img for the 6S Pro (210 GiB macOS) to GitHub Release assets.

The assembled userdata-root.img is ~15 GiB — larger than the ~14 GB free disk on
a GitHub-hosted macOS runner and far larger than the free Actions artifact quota.
This script never writes the assembled image to disk. It builds the SHNGROOT
manifest and the three root windows sequentially, writes fixed-size slices,
uploads each slice to a GitHub Release as soon as it is complete, and deletes the
local slice immediately afterwards.

Reassembly on the host:
    cat userdata-root.img.part.* > userdata-root.img
    shasum -a 256 -c SHA256SUMS
"""
import argparse
import base64
import hashlib
import json
import os
import plistlib
import re
import struct
import subprocess
import sys
import time
import tomllib
import urllib.request
import zlib
from pathlib import Path

MIB = 1 << 20
DISK_BLOCK = 8 * MIB
HEADER_SIZE = 4096
AEA_HEAD_BYTES = 64 * 1024


def log(msg):
    print(f'[userdata-root] {msg}', flush=True)


def run(cmd, **kwargs):
    return subprocess.run(cmd, check=True, **kwargs)


def retry(fn, attempts=5, delay=5, label='operation'):
    for i in range(1, attempts + 1):
        try:
            return fn()
        except Exception as exc:
            if i == attempts:
                raise
            log(f'{label} failed ({i}/{attempts}): {exc}; retrying in {delay}s')
            time.sleep(delay)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while chunk := f.read(8 * MIB):
            h.update(chunk)
    return h.hexdigest()


class RemoteZip:
    """Range-request ZIP64 reader for the remote IPSW."""

    def __init__(self, url, timeout=180):
        self.url = url
        self.timeout = timeout
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        self.entries = {}
        self._load_central_dir()

    def _range(self, start, end):
        def fetch():
            req = urllib.request.Request(
                self.url,
                headers={'Range': f'bytes={start}-{end}', 'User-Agent': 'unixnu-userdata-root/1.0'},
            )
            with self.opener.open(req, timeout=self.timeout) as resp:
                data = resp.read()
                cr = resp.headers.get('Content-Range')
            if len(data) != end - start + 1:
                raise IOError(f'short range {start}-{end}: got {len(data)} bytes ({cr})')
            return data
        return retry(fetch, attempts=6, delay=3, label=f'HTTP range {start}-{end}')

    def _total_size(self):
        req = urllib.request.Request(self.url, headers={'Range': 'bytes=0-0', 'User-Agent': 'unixnu-userdata-root/1.0'})
        with self.opener.open(req, timeout=self.timeout) as resp:
            return int(resp.headers['Content-Range'].rsplit('/', 1)[1])

    def _load_central_dir(self):
        total = retry(self._total_size, label='IPSW HEAD')
        tail = self._range(max(0, total - 256 * 1024), total - 1)
        loc = tail.rfind(b'PK\x06\x07')
        if loc < 0:
            raise RuntimeError('ZIP64 end-of-central-directory locator not found')
        z64_off = struct.unpack_from('<Q', tail, loc + 8)[0]
        z64 = self._range(z64_off, z64_off + 56)
        if z64[:4] != b'PK\x06\x06':
            raise RuntimeError('invalid ZIP64 EOCD')
        cd_size, cd_off = struct.unpack_from('<QQ', z64, 40)
        cd = self._range(cd_off, cd_off + cd_size - 1)
        i = 0
        while i + 46 <= len(cd):
            if cd[i:i + 4] != b'PK\x01\x02':
                raise RuntimeError('invalid central directory entry')
            method = struct.unpack_from('<H', cd, i + 10)[0]
            comp, uncomp = struct.unpack_from('<II', cd, i + 20)
            nl, el, cl = struct.unpack_from('<HHH', cd, i + 28)
            lo = struct.unpack_from('<I', cd, i + 42)[0]
            name = cd[i + 46:i + 46 + nl].decode()
            extra = cd[i + 46 + nl:i + 46 + nl + el]
            if 0xFFFFFFFF in (comp, uncomp, lo):
                k, vals = 0, []
                while k + 4 <= len(extra):
                    hid, hlen = struct.unpack_from('<HH', extra, k)
                    if hid == 1:
                        vals = struct.unpack_from('<' + 'Q' * (hlen // 8), extra, k + 4)
                    k += 4 + hlen
                if uncomp == 0xFFFFFFFF:
                    uncomp = vals[0]
                if comp == 0xFFFFFFFF:
                    comp = vals[1]
                if lo == 0xFFFFFFFF and len(vals) > 2:
                    lo = vals[2]
            lh = self._range(lo, lo + 30)
            lnl, lel = struct.unpack_from('<HH', lh, 26)
            self.entries[name] = {
                'name': name, 'method': method, 'comp_size': comp,
                'uncomp_size': uncomp, 'data_start': lo + 30 + lnl + lel,
            }
            i += 46 + nl + el + cl
        log(f'IPSW central directory loaded: {len(self.entries)} entries ({total / 2**30:.2f} GiB)')

    def info(self, name):
        return self.entries[name]

    def open(self, name):
        return RemoteMember(self, self.entries[name])


class RemoteMember:
    """Seekable BinaryIO over one IPSW ZIP member (HTTP Range)."""

    def __init__(self, zf, info):
        self.zf = zf
        self.info = info
        self.pos = 0
        self.size = info['uncomp_size']
        self.method = info['method']
        self._comp_pos = 0
        self._inflate = zlib.decompressobj(-15) if self.method == 8 else None
        self._buf = b''

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.pos

    def seek(self, offset, whence=0):
        target = offset if whence == 0 else (self.pos + offset if whence == 1 else self.size + offset)
        if target < 0 or target > self.size:
            raise ValueError('seek outside member')
        if target != self.pos:
            if self.method == 8:
                self._comp_pos = 0
                self._inflate = zlib.decompressobj(-15)
                self._buf = b''
            self.pos = target
        return self.pos

    def read(self, n=-1):
        if n is None or n < 0:
            n = self.size - self.pos
        n = min(n, self.size - self.pos)
        if n <= 0:
            return b''
        if self.method == 0:
            start = self.info['data_start'] + self.pos
            out = self.zf._range(start, start + n - 1)
            self.pos += len(out)
            return out
        if self.method != 8:
            raise RuntimeError(f'unsupported ZIP method {self.method}')
        while len(self._buf) < n:
            chunk_start = self.info['data_start'] + self._comp_pos
            chunk_end = min(self.info['data_start'] + self.info['comp_size'], chunk_start + 4 * MIB)
            if chunk_start >= chunk_end:
                break
            cdata = self.zf._range(chunk_start, chunk_end - 1)
            self._comp_pos += len(cdata)
            self._buf += self._inflate.decompress(cdata)
        out, self._buf = self._buf[:n], self._buf[n:]
        self.pos += len(out)
        return out


def load_configs(repo, unixnu, os_profile):
    board = tomllib.loads((repo / 'board.toml').read_text())
    pins = tomllib.loads((repo / 'configs' / 'companion-pins.toml').read_text())
    os_dirs = sorted(p.name for p in (unixnu / 'profiles' / 'os').iterdir() if p.is_dir())
    if os_profile in os_dirs:
        name = os_profile
    else:
        family, version = ('ipados-', os_profile)
        for prefix in ('ipados-', 'macos-', 'ios-'):
            if os_profile.startswith(prefix):
                family, version = prefix, os_profile[len(prefix):]
                break
        matches = [n for n in os_dirs if n.startswith(f'{family}{version}.') or n.startswith(f'{family}{version}-')]
        if len(matches) != 1:
            raise SystemExit(f'--os-profile {os_profile}: expected one of {os_dirs}')
        name = matches[0]
    profile = tomllib.loads((unixnu / 'profiles' / 'os' / name / 'profile.toml').read_text())
    merged = {**profile, **board}
    merged['os_profile_name'] = name
    merged['unixnu_commit'] = pins['companion']['unixnu']['commit']
    return merged


def read_header_aea_key(zf, member):
    """Fetch the first 64 KiB of an AEA archive and resolve its symmetric key."""
    head_path = Path('aea-head.bin')
    src = zf.open(member['name'])
    with head_path.open('wb') as out:
        out.write(src.read(min(AEA_HEAD_BYTES, member['uncomp_size'])))
    try:
        res = subprocess.run(['ipsw', 'fw', 'aea', '--key', str(head_path)],
                             capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f'ipsw fw aea --key failed: {res.stderr.strip()}')
        for line in res.stdout.splitlines():
            if line.strip().startswith('base64:'):
                return base64.b64decode(line.strip()[len('base64:'):])
        raise RuntimeError(f'no key in ipsw output: {res.stdout.strip()}')
    finally:
        head_path.unlink(missing_ok=True)


def decrypt_aea_to_disk(zf, member, path, key):
    import aea
    src = zf.open(member['name'])
    with path.open('wb') as out:
        def decode_once():
            src.seek(0)
            out.seek(0)
            out.truncate()
            aea.decode_stream(src, out, symmetric_key=key)
        retry(decode_once, attempts=2, delay=2, label=f'decode {member["name"]}')
        out.flush()
        os.fsync(out.fileno())


def image_size(path):
    info = subprocess.run(['hdiutil', 'imageinfo', '-plist', str(path)],
                          capture_output=True, check=False)
    if info.returncode == 0:
        try:
            return plistlib.loads(info.stdout)['Size Information']['Total Bytes']
        except (KeyError, plistlib.InvalidFileException):
            pass
    return path.stat().st_size


def disk_blocks(dmg, size):
    """Raw disk blocks via hdiutil; raw APFS images are streamed directly."""
    proc = subprocess.run(['hdiutil', 'attach', '-nomount', '-readonly', '-noverify', '-noautofsck', str(dmg)],
                          capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        log(f'hdiutil attach failed ({proc.stderr.strip()}); treating image as raw disk')
        with open(dmg, 'rb', buffering=0) as handle:
            done = 0
            while done < size:
                data = handle.read(min(DISK_BLOCK, size - done))
                if len(data) != min(DISK_BLOCK, size - done):
                    raise IOError(f'short read from {dmg} at {done}')
                yield data
                done += len(data)
        return
    match = re.search(r'(/dev/disk\d+)\s', proc.stdout)
    if not match:
        raise RuntimeError(f'could not find attached disk device in: {proc.stdout}')
    device = match.group(1)
    raw = device.replace('/dev/disk', '/dev/rdisk')
    try:
        done = 0
        with open(raw, 'rb', buffering=0) as handle:
            while done < size:
                want = min(DISK_BLOCK, size - done)
                data = handle.read(want)
                if len(data) != want:
                    raise IOError(f'short read from {raw} at {done}')
                yield data
                done += want
    finally:
        subprocess.run(['hdiutil', 'detach', device], capture_output=True)


class ChunkUploader:
    """Convert a sequential (offset, data) stream into uploaded Release slices."""

    def __init__(self, tag, repo, out_dir, chunk_size, dry_run=False):
        if chunk_size <= HEADER_SIZE:
            raise ValueError('chunk_size must be larger than the manifest header')
        self.tag = tag
        self.repo = repo
        self.out_dir = out_dir
        self.chunk_size = chunk_size
        self.dry_run = dry_run
        self.chunks = {}
        self.current = None       # (index, file handle, sha256, size)
        self.last_pos = 0
        self.out_dir.mkdir(parents=True, exist_ok=True)

    def _chunk_path(self, index):
        return self.out_dir / f'userdata-root.img.part.{index:04d}'

    def _start_chunk(self, index):
        if index in self.chunks:
            raise RuntimeError(f'chunk {index} already finalized')
        self.current = (index, self._chunk_path(index).open('wb'), hashlib.sha256(), 0)

    def _finish_chunk(self, upload=True):
        if self.current is None:
            return
        index, fh, digest, size = self.current
        fh.close()
        self.current = None
        if size != self.chunk_size:
            raise RuntimeError(f'chunk {index} is {size} bytes, expected {self.chunk_size}')
        path = self._chunk_path(index)
        rec = {'name': path.name, 'start': index * self.chunk_size,
               'size': size, 'sha256': digest.hexdigest()}
        self.chunks[index] = rec
        if upload:
            self._upload(path)
        log(f'slice {path.name} ready ({size / MIB:.0f} MiB, sha256 {rec["sha256"][:16]}...)')

    def _upload(self, path):
        if self.dry_run:
            log(f'DRY RUN: would upload {path.name}')
            return
        def do_upload():
            cmd = ['gh', 'release', 'upload', self.tag, str(path), '--repo', self.repo, '--clobber']
            res = subprocess.run(cmd, capture_output=True, text=True)
            if res.returncode != 0:
                raise RuntimeError(f'gh release upload {path.name}: {res.stderr.strip()}')
        retry(do_upload, attempts=6, delay=10, label=f'upload {path.name}')
        path.unlink(missing_ok=True)

    def _emit(self, data):
        if not data:
            return
        pos = self.last_pos
        while data:
            index = pos // self.chunk_size
            in_chunk = pos % self.chunk_size
            if self.current is None or self.current[0] != index:
                if self.current is not None and self.current[0] == 0:
                    # Hold chunk 0 until the SHNGROOT manifest header is known.
                    self._finish_chunk(upload=False)
                elif self.current is not None:
                    self._finish_chunk(upload=True)
                self._start_chunk(index)
            _, fh, digest, size = self.current
            take = min(len(data), self.chunk_size - in_chunk)
            piece = data[:take]
            fh.write(piece)
            digest.update(piece)
            self.current = (index, fh, digest, size + take)
            data = data[take:]
            pos += take
        self.last_pos = pos

    def write(self, offset, data):
        if offset < self.last_pos:
            raise RuntimeError(f'out-of-order write at {offset} (last {self.last_pos})')
        if offset > self.last_pos:
            self._emit(bytes(offset - self.last_pos))
        self._emit(data)

    def finish(self, total, manifest):
        self.write(total, b'')
        # Finalize the trailing slice (chunk 0 is held back for the manifest).
        if self.current is not None and self.current[0] != 0:
            self._finish_chunk(upload=True)
        path0 = self._chunk_path(0)
        with path0.open('r+b') as fh:
            fh.seek(0)
            fh.write(manifest)
            fh.seek(0)
            h = hashlib.sha256()
            while part := fh.read(8 * MIB):
                h.update(part)
        size0 = path0.stat().st_size
        if size0 != self.chunk_size:
            raise RuntimeError(f'chunk 0 is {size0} bytes, expected {self.chunk_size}')
        self.chunks[0] = {'name': path0.name, 'start': 0, 'size': size0, 'sha256': h.hexdigest()}
        self.current = None
        self._upload(path0)
        log(f'slice {path0.name} ready (manifest written)')
        return self.chunks


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--repo', required=True, type=Path)
    p.add_argument('--unixnu', required=True, type=Path)
    p.add_argument('--os-profile', default='macos-27')
    p.add_argument('--tag', default='userdata-root')
    p.add_argument('--chunk-mib', type=int, default=128)
    p.add_argument('--data-size-gib', type=int, default=210)
    p.add_argument('--work-dir', default='userdata-root-work')
    p.add_argument('--dry-run', action='store_true')
    args = p.parse_args()

    cfg = load_configs(args.repo, args.unixnu, args.os_profile)
    userdata = cfg['userdata']
    capacity = (userdata['last_lba'] - userdata['first_lba'] + 1) * userdata.get('lba_bytes', 4096)
    windows = userdata.get('windows') or []
    if not windows:
        raise SystemExit('no [userdata] windows defined')
    ipsw_url = cfg['ipsw']['url']
    log(f'board={cfg["board"]["name"]} os={cfg["os_profile_name"]} unixnu={cfg["unixnu_commit"][:12]}')
    log(f'IPSW: {ipsw_url}')
    log(f'userdata capacity {capacity} bytes ({capacity / 2**30:.2f} GiB); data_size_gib={args.data_size_gib}')

    zf = RemoteZip(ipsw_url)
    manifest = plistlib.loads(zf.open('BuildManifest.plist').read())
    identity = next((item for item in manifest['BuildIdentities']
                     if item['Info'].get('RestoreBehavior') == 'Erase'), None)
    if identity is None:
        raise SystemExit('no Erase build identity in BuildManifest.plist')

    work = Path(args.work_dir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    uploader = ChunkUploader(args.tag, os.environ.get('GITHUB_REPOSITORY', ''), work,
                             args.chunk_mib * MIB, dry_run=args.dry_run)

    cursor = MIB
    entries = []
    for win in windows:
        comp, name = win['component'], win['name']
        try:
            member_name = identity['Manifest'][comp]['Info']['Path']
        except KeyError:
            if win.get('optional'):
                log(f'window {name}: component {comp} missing, skipping')
                continue
            raise SystemExit(f'window {name}: component {comp} missing from BuildManifest')
        member = zf.info(member_name)
        pin = cfg.get('root', {}).get(name.lower() + '_image_sha256')
        log(f'window {name}: {member_name} ({member["uncomp_size"] / 2**30:.2f} GiB AEA/DMG)')

        plain = work / f'{name}.dmg'
        if member_name.endswith('.aea'):
            key = read_header_aea_key(zf, member)
            decrypt_aea_to_disk(zf, member, plain, key)
        else:
            with zf.open(member_name) as src, plain.open('wb') as dst:
                while chunk := src.read(8 * MIB):
                    dst.write(chunk)
        got = sha256_file(plain)
        if pin and got != pin:
            raise SystemExit(f'{name}: plain image sha256 {got} != pinned {pin}')
        log(f'{name}: plain image verified ({got[:16]}...)')

        size = image_size(plain)
        offset = cursor
        cursor += (size + MIB - 1) // MIB * MIB
        digest = hashlib.sha256()
        done = 0
        for data in disk_blocks(plain, size):
            digest.update(data)
            uploader.write(offset + done, data)
            done += len(data)
        if done != size:
            raise SystemExit(f'{name}: {done} raw disk bytes, expected {size}')
        plain.unlink(missing_ok=True)
        entries.append((name, offset, size, digest.digest()))
        log(f'{name}: {size} bytes at {offset:#x}, window sha256 {digest.hexdigest()[:16]}...')

    total = cursor
    if total > capacity:
        raise SystemExit(f'image {total} bytes exceeds userdata partition {capacity} bytes')
    header = bytearray(HEADER_SIZE)
    header[0:8] = b'SHNGROOT'
    struct.pack_into('<IIQ', header, 8, 1, len(entries), total)
    for index, (name, offset, size, digest) in enumerate(entries):
        struct.pack_into('<32sQQII32s40s', header, 24 + 128 * index,
                         name.encode(), offset, size, 512, 1, digest, bytes(40))
    header[4064:4096] = hashlib.sha256(bytes(header[:4064])).digest()
    chunks = uploader.finish(total, bytes(header))

    # Integrity value for the ordered slice sequence (reassembly checksum is computed on host).
    slice_tree = hashlib.sha256()
    for idx in sorted(chunks):
        slice_tree.update(bytes.fromhex(chunks[idx]['sha256']))
    manifest_sha = hashlib.sha256(bytes(header)).hexdigest()

    report = {
        'image_bytes': total, 'manifest_sha256': manifest_sha,
        'slice_sequence_sha256': slice_tree.hexdigest(),
        'windows': [{'name': n, 'offset': o, 'size': s, 'sha256': d.hex()} for n, o, s, d in entries],
        'objects': [], 'userdata_bytes': capacity,
        'flash_command': 'fastboot flash userdata userdata-root.img',
        'source': 'remote', 'hardware_tested': False,
        'os_profile': cfg['os_profile_name'], 'unixnu_commit': cfg['unixnu_commit'],
        'ipsw_url': ipsw_url, 'chunk_size': args.chunk_mib * MIB,
        'data_size_gib': args.data_size_gib, 'release_tag': args.tag,
        'chunks': [chunks[i] for i in sorted(chunks)],
    }
    (work / 'userdata-root.json').write_text(json.dumps(report, indent=2) + '\n')
    (work / 'SHA256SUMS').write_text(
        ''.join(f'{chunks[i]["sha256"]}  {chunks[i]["name"]}\n' for i in sorted(chunks)))
    (work / 'README.txt').write_text(
        'userdata-root.img slices for Xiaomi Pad 6S Pro (12+512G, 210 GiB macOS Data)\n'
        '=========================================================================\n'
        'Reassemble on a host with enough free disk:\n'
        '    cat userdata-root.img.part.* > userdata-root.img\n'
        'Verify slices:\n'
        '    shasum -a 256 -c SHA256SUMS\n'
        'Verify the reassembled image (expected size below):\n'
        f'    shasum -a 256 userdata-root.img   # {total} bytes, manifest sha256 {manifest_sha}\n'
        'Flash (fastboot):\n'
        '    fastboot flash userdata userdata-root.img\n'
        'Also use init_data=true and data_size_gib=210 in package.yml to generate data.dbr.\n')
    for fname in ('userdata-root.json', 'SHA256SUMS', 'README.txt'):
        uploader._upload(work / fname)
    log(f'DONE: {total} bytes ({total / 2**30:.2f} GiB), {len(chunks)} slices')


if __name__ == '__main__':
    main()
