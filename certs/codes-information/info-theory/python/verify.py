"""Canonical ITC1 reader and independent Python verification entry point."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import channels
import coding
import cones
import graphs

MODULES = (channels, coding, cones, graphs)
CHECKERS = {kind: m.verify for m in MODULES for kind in m.KINDS}
LABEL = re.compile(rb"[a-z][a-z0-9_]{0,62}")
NUMBER = re.compile(rb"(?:0|-?[1-9][0-9]{0,38}(?:/[1-9][0-9]{0,38})?)")
MAX_LINE = 262144


def number(token):
    if not NUMBER.fullmatch(token):
        raise ValueError("invalid rational")
    x = Fraction(token.decode("ascii"))
    if abs(x.numerator) >= 2**127 or x.denominator >= 2**127:
        raise ValueError("integer too large")
    if str(x).encode("ascii") != token:
        raise ValueError("noncanonical rational")
    return x


def verify(stream):
    digest = sha256()

    def read():
        line = stream.readline(MAX_LINE + 1)
        if len(line) > MAX_LINE or not line.endswith(b"\n"):
            raise ValueError("invalid line length or missing LF")
        digest.update(line)
        return line[:-1]

    header = re.fullmatch(rb"ITC1 ([1-9][0-9]{0,4})", read())
    if not header:
        raise ValueError("bad ITC1 header")
    previous = ("", "")
    for index in range(2, int(header[1])+2):
        try:
            row = read().split(b" ")
            if not 3 <= len(row) <= 8194 or not all(map(LABEL.fullmatch, row[:2])):
                raise ValueError("bad record header or field count")
            kind, name = (s.decode("ascii") for s in row[:2])
            if (kind, name) <= previous or kind not in CHECKERS:
                raise ValueError("out of order, duplicate or unknown kind")
            previous = kind, name
            CHECKERS[kind](kind, name, list(map(number, row[2:])))
        except (ValueError, ArithmeticError, IndexError, KeyError) as error:
            raise ValueError(f"line {index}, {error}") from error
    if stream.read(1):
        raise ValueError("trailing data")
    return digest.hexdigest()


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: verify.py FILE")
    try:
        with open(sys.argv[1], "rb") as src:
            result = verify(src)
    except (OSError, ValueError) as error:
        sys.exit(f"rejected at {error}")
    print(result)
