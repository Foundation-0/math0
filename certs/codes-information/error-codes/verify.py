#!/usr/bin/env python3
"""Isolated entry point for certificate construction and verification."""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from errorcodes import catalog


def main(args: list[str]) -> int:
    if args == ["--generate"]:
        sys.stdout.buffer.writelines(catalog.generate())
        return 0
    if args == ["--batch"]:
        # One independent verdict per line. No claim of catalog completeness.
        count = 0
        failed = False
        stream = sys.stdin.buffer
        while line := stream.readline(catalog.MAX_LINE + 1):
            count += 1
            try:
                catalog.check(line)
            except ValueError:
                failed = True
                while line and not line.endswith(b"\n"):
                    line = stream.readline(catalog.MAX_LINE + 1)
                print("REJECT")
            else:
                print("OK")
        return int(failed or not count)
    if len(args) > 1 or (args and args[0].startswith("-")):
        print("usage: verify.py [FILE | --generate | --batch]", file=sys.stderr)
        return 2
    path = Path(args[0]) if args else ROOT / "certs/catalog.txt"
    try:
        with path.open("rb") as stream:
            output = catalog.verify_file(stream)
    except (OSError, ValueError) as exc:
        print(f"REJECT {exc}", file=sys.stderr)
        return 1
    sys.stdout.write(output)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
