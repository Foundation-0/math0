"""Run from the repository root, including in isolated interpreter mode."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from polytope.certificate import check, generate
from polytope.core import Invalid


def main(args):
    if len(args) > 1:
        print("usage: verify.py [--generate | FILE | -]", file=sys.stderr)
        return 2
    path = args[0] if args else "certificates/polytope.txt"
    expected = generate()
    if path == "--generate":
        sys.stdout.buffer.write(expected)
        return 0
    try:
        if path == "-":
            check(sys.stdin.buffer, expected)
        else:
            with open(path, "rb") as stream:
                check(stream, expected)
    except (Invalid, OSError):
        print("REJECT certificate", file=sys.stderr)
        return 1
    print("OK", expected.count(b"\n"), "records", len(expected), "bytes")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
