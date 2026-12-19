"""Isolated-mode entry point. All certificates and output use ASCII bytes."""

import os
from pathlib import Path
import stat
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from symplectic.verify import MAX_BYTES, verify


def read_data(path):
    if path == "-":
        return sys.stdin.buffer.read(MAX_BYTES + 1)
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("expected a regular file")
        return stream.read(MAX_BYTES + 1)


def main(args):
    if args == ["emit"]:
        from symplectic.examples import frame, records
        output = frame(records())
    elif not args or args == ["verify"]:
        output = verify(read_data(ROOT / "certificates" / "examples.sc"))
    elif len(args) == 2 and args[0] == "verify":
        output = verify(read_data(args[1]))
    else:
        raise ValueError("usage: run.py [emit | verify [FILE | -]]")
    sys.stdout.buffer.write(output)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except (ArithmeticError, OSError, ValueError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
