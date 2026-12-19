"""Check rejection at the native input boundary, including under sanitizers."""

import subprocess
import sys
from pathlib import Path


def cases(raw):
    yield b"", "expected unsigned integer"
    yield b"-1", "expected unsigned integer"
    yield b"99999999999999999999", "integer out of range"
    yield b"2x", "missing separator"
    yield b"3 1 4", "field order"
    yield b"2 1 1", "nonmonic field modulus"
    yield b"2 1 3 0 0 0 0 1 1", "field identity"
    yield raw.rsplit(b"\n", 2)[0], "expected unsigned integer"
    yield raw + b"0", "trailing data or read error"


def main(binary, source):
    raw = Path(source).read_bytes()
    for count, (data, expected) in enumerate(cases(raw), 1):
        result = subprocess.run([binary], input=data, capture_output=True, timeout=30, check=False)
        message = f"native verification failed: {expected}\n".encode("ascii")
        if result.returncode != 1 or result.stderr != message:
            raise RuntimeError(f"unexpected response to stream {count}: {result.stderr!r}")
    print("Malformed native streams rejected", count)


if __name__ == "__main__":
    main(*sys.argv[1:])
