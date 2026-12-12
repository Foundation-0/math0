"""Generate or independently replay the complete certificate file or one row."""

import argparse
from pathlib import Path
import re
import sys

SRC = Path(__file__).resolve().parent
sys.path.insert(0, str(SRC))
import interval
import obstructions
import torus

DEFAULT = SRC.parent / "data" / "certificates.txt"
FAMILIES = (interval, torus, obstructions)
VERIFIERS = {kind: module.verify for module in FAMILIES for kind in module.KINDS}
LINE = re.compile(rb"[a-z]+(?: (?:0|-?[1-9][0-9]{0,18})){1,18}\n")
MAX_LINE = 512
COUNT = 148


def encode(row):
    return (" ".join(map(str, row)) + "\n").encode("ascii")


def decode(line):
    if len(line) > MAX_LINE or not LINE.fullmatch(line):
        raise ValueError("malformed record")
    name, *fields = line.split()
    values = tuple(map(int, fields))
    if any(v < -(1 << 63) or v >= 1 << 63 for v in values):
        raise ValueError("field out of range")
    return (name.decode("ascii"), *values)


def verify_row(row):
    if type(row) is not tuple or not row or type(row[0]) is not str or row[0] not in VERIFIERS:
        raise ValueError("unknown record type")
    VERIFIERS[row[0]](row)


def records():
    for module in FAMILIES:
        yield from module.records()


def generate():
    rows = list(records())
    if len(rows) != COUNT or len(set(rows)) != COUNT:
        raise ValueError("incorrect generator coverage")
    for row in rows:
        verify_row(row)
    return b"".join(map(encode, rows))


def verify(data, *, single=False):
    count = 1 if single else COUNT
    if len(data) > MAX_LINE * count:
        raise ValueError("oversized input")
    lines = data.splitlines(keepends=True)
    if len(lines) != count:
        raise ValueError(f"expected {count} records")
    for i, line in enumerate(lines, 1):
        try:
            verify_row(decode(line))
        except ValueError as error:
            raise ValueError(f"record {i}: {error}") from error
    if not single and data != generate():
        raise ValueError("incorrect coverage or order")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--row", action="store_true", help="check a single proof")
    group.add_argument("--generate", action="store_true", help="write the suite to stdout")
    parser.add_argument("file", nargs="?", help="input file or - for stdin")
    args = parser.parse_args()
    try:
        if args.generate:
            if args.file:
                parser.error("generation takes no input")
            sys.stdout.buffer.write(generate())
            return 0
        limit = MAX_LINE * (1 if args.row else COUNT) + 1
        if args.file == "-":
            data = sys.stdin.buffer.read(limit)
        else:
            with open(args.file or DEFAULT, "rb") as stream:
                data = stream.read(limit)
        count = verify(data, single=args.row)
        print("verified 1 record" if count == 1 else f"verified {count} records")
        return 0
    except (ValueError, OSError) as error:
        print(f"rejected: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
