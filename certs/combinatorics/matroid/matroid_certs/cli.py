"""Stream the reproducible catalogue or check independent input instances."""

import argparse
import re
import sys

from . import core, rigidity, tutte
from .matrix import camion

MAX_ROW = 131072


def catalogue(output, verify=False):
    """Generate every fact from scratch. Optionally compare with an input stream."""
    keys = set()

    def emit(key, *values):
        if key in keys or any(type(x) is not int for x in values):
            raise ValueError(f"bad certificate record {key}")
        keys.add(key)
        row = (key + " " + " ".join(map(str, values)) + "\n").encode("ascii")
        if verify:
            if output.read(len(row)) != row:
                raise ValueError(f"disagreement at {key}")
        else:
            output.write(row)

    tables = core.certify(emit)
    rigidity.certify(emit)
    tutte.certify(emit, tables)
    if verify and output.read(1):
        raise ValueError("trailing input")


def check_case(line):
    """Require a canonical ASCII row and prove its numeric claim."""
    if len(line) > MAX_ROW or not line.endswith(b"\n"):
        raise ValueError("incomplete record")
    kind, *tokens = line[:-1].split(b" ")
    if not all(re.fullmatch(rb"(?:0|-?[1-9][0-9]{0,6})", token) for token in tokens):
        raise ValueError("invalid decimal")
    numbers = list(map(int, tokens))
    pos = 0

    def take(size=1):
        nonlocal pos
        pos += size
        if pos > len(numbers):
            raise ValueError("short record")
        return numbers[pos-size:pos]

    def bounded(lo, hi):
        x, = take()
        if not lo <= x <= hi:
            raise ValueError("out of range")
        return x

    def matrix(h, n):
        return [take(n) for _ in range(h)]

    if kind == b"hinge":
        rigidity.check_hinge(take(24))
    elif kind == b"tu":
        camion(matrix(bounded(1, 5), bounded(1, 10)))
    else:
        n = bounded(0, 14)
        ranks = take(1 << n)
        core.check_ranks(ranks)
        if kind == b"matrix":
            p, = take()
            core.check_representation(ranks, matrix(bounded(1, 5), n), p)
        elif kind == b"minor":
            c, d = take(2)
            expected = core.minor(ranks, c, d)
            if tuple(take(len(expected))) != expected:
                raise ValueError("minor mismatch")
        elif kind == b"tutte":
            poly = tutte.polynomial(ranks)
            if bounded(1, (n+1)**2) != len(poly):
                raise ValueError("term count")
            for (i, j), v in sorted(poly.items()):
                if take(3) != [i, j, v]:
                    raise ValueError("coefficient mismatch")
        elif kind != b"rank":
            raise ValueError("unknown certificate type")
    if pos != len(numbers):
        raise ValueError("extra tokens")


def check_stream(source, output):
    valid = True
    while line := source.readline(MAX_ROW + 1):
        try:
            check_case(line)
        except ValueError:
            while line and not line.endswith(b"\n"):
                line = source.readline(MAX_ROW + 1)
            output.write(b"REJECT\n")
            valid = False
        else:
            output.write(b"ACCEPT\n")
    return int(not valid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", choices=("certify", "verify", "check"),
                        default="certify")
    args = parser.parse_args()
    try:
        if args.mode == "check":
            return check_stream(sys.stdin.buffer, sys.stdout.buffer)
        if args.mode == "verify":
            catalogue(sys.stdin.buffer, verify=True)
            print("ACCEPT")
        else:
            catalogue(sys.stdout.buffer)
        return 0
    except (ValueError, ArithmeticError, OSError) as exc:
        print(f"REJECT {exc}", file=sys.stderr)
        return 1
