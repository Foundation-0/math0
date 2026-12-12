"""Produce the public examples deterministically on standard output."""

import sys
from fractions import Fraction
from io import BytesIO
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import coalitions
import games
import markets
from common import require
from verify import verify


def corpus():
    rows = [row for family in (coalitions, games, markets) for row in family.records()]
    output = bytearray()
    for kind, name, *args in sorted(rows, key=lambda row: row[1]):
        require(all(type(a) in (int, Fraction) for a in args), "non-rational argument")
        output.extend(" ".join(map(str, (kind, name, *args))).encode("ascii") + b"\n")
    verify(BytesIO(output))
    return bytes(output)


if __name__ == "__main__":
    sys.stdout.buffer.write(corpus())
