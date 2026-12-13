"""Read certificates from standard input and print one verdict per line."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from control_certs.records import LIMIT, verify_line


def stream(src):
    seen = False
    while line := src.readline(LIMIT + 2):
        seen = True
        if len(line) > LIMIT + 1:
            while line and not line.endswith(b"\n"):
                line = src.readline(LIMIT + 2)
            yield b""
        else:
            yield line
    if not seen:
        yield b""


def main():
    explain = sys.argv[1:] == ["--explain"]
    if len(sys.argv) > 1 and not explain:
        return 2
    failed = False
    for number, line in enumerate(stream(sys.stdin.buffer), 1):
        try:
            verify_line(line)
        except ValueError as exc:
            if explain:
                print(f"line {number}: {exc}", file=sys.stderr)
            print("NO")
            failed = True
        else:
            print("OK")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
