"""Isolated floating-point contrast. The verification entry points never import it."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import check, const, ring
from elimination import CANCELLATION, adjugate_row, bareiss, problem, sylvester


def main():
    check(sys.float_info.radix == 2 and sys.float_info.mant_dig == 53 and
          sys.float_info.max_exp == 1024 and sys.float_info.rounds == 1,
          "binary64 with round-to-nearest required")
    ring(1)
    for name in CANCELLATION:
        f, g = problem(name)
        matrix = sylvester(f, g)
        exact = bareiss(matrix)
        a, b = adjugate_row(matrix, 1)
        check(a*f + b*g == exact, "Bézout identity")
        integers = [[int(p.get((0,), 0)) for p in row] for row in matrix]
        # The determinant loses information *after* the conversion.
        check(all(float(k) == k for row in integers for k in row), "inexact input")
        (u, v, w), (x, y, z), (r, s, t) = [map(float, row) for row in integers]
        naive = u*(y*t-z*s) - v*(x*t-z*r) + w*(x*s-y*r)
        expected, rounded = {"cancel_zero": (0, -1), "cancel_sign": (2, -16)}[name]
        check(exact == const(expected) and naive == rounded, "unexpected cancellation")
        print(f"{name}   binary64 {naive:g}   exact {expected}   Bézout residual 0")


if __name__ == "__main__":
    main()
