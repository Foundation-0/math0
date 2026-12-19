"""Emit the catalogue, or verify each named transcript by exact recomputation."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from elliptic.catalogue import matches, transcript


def main(args):
    data = transcript()
    if not args:
        sys.stdout.buffer.write(data)
        return 0
    ok = True
    for arg in args:
        valid = matches(Path(arg), data)
        print("verified" if valid else "rejected")
        ok &= valid
    return int(not ok)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
