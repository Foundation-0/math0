"""Binary64 experiments. No floating-point results enter a certificate."""

import sys
from fractions import Fraction as F
from math import sqrt
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src.exact import check, ldl
from src.sdp import verify_pair


def borderline():
    a, b, c = F(10), F(11), F(12099999999999999, 10**15)
    det = a*c - b*b
    # Fix these three entries by affine constraints in a 2x2 feasibility SDP.
    try:
        ldl([[a, b], [b, c]])
    except ValueError as exc:
        check(str(exc) == "negative pivot", "unexpected rejection")
    else:
        raise ArithmeticError("indefinite matrix passed LDL")
    x, y, z = map(float, (a, b, c))
    lower = y / sqrt(x)
    pivot = z - lower*lower
    eigen = (x+z - sqrt((x-z)*(x-z) + 4*y*y)) / 2
    return det, det/a, pivot, eigen


def cancellation():
    # min <S,X> with fixed trace. Orthogonal vectors make both the gap
    # and every entry of XS vanish in exact arithmetic.
    a, b = 10**8+1, 10**8
    x = [[a*a, a*b], [a*b, b*b]]
    s = [[b*b, -a*b], [-a*b, a*a]]
    verify_pair([[[1, 0], [0, 1]]], [a*a+b*b], s, x, [0], ldl(x), ldl(s), 0, 0)
    return [[sum(float(u)*float(v) for u, v in zip(row, col)) for col in zip(*s)]
            for row in x]


if __name__ == "__main__":
    det, exact, rounded, eigen = borderline()
    print(f"det = {det}, LDL pivot = {exact}, binary64 pivot = {rounded}, lambda_min = {eigen}")
    print(f"XS = 0 exactly, binary64 XS = {cancellation()}")
