"""Reject malformed fixtures with the normal decoder, never via a crash."""

from pathlib import Path
import subprocess
import sys


def invalid(data):
    for n in (0, 7, 8, 19, 20, 59, 100, len(data)-1):
        yield data[:n], b'invalid table'
    yield data + b'\0', b'invalid table'
    for offset in (0, 8, 12, 16, 100, 104, 108):
        changed = bytearray(data)
        changed[offset:offset+4] = b'\xff'*4
        yield changed, b'invalid table'
    for i in range(10):
        changed = bytearray(data)
        changed[20 + 4*i + 3] ^= 128
        yield changed, b'scalar mismatch:'
    changed = bytearray(data)
    changed[-1-4*39] ^= 1
    yield changed, b'scalar mismatch:'
    changed = bytearray(data)
    changed[-1] ^= 1
    yield changed, b'binary32 mismatch'


if __name__ == '__main__':
    binary, = sys.argv[1:]
    path = Path('build/invalid.bin')
    try:
        for index, (fixture, reason) in enumerate(invalid(Path('build/batch.bin').read_bytes()), 1):
            path.write_bytes(fixture)
            p = subprocess.run([binary, path], capture_output=True, timeout=30, check=False)
            if p.returncode != 1 or not p.stderr.startswith(reason) or p.stderr.count(b'\n') != 1:
                raise RuntimeError(f'fixture {index} status {p.returncode}: {p.stderr!r}')
        print(f'{binary} rejected {index}/{index} invalid fixtures')
    finally:
        path.unlink(missing_ok=True)
