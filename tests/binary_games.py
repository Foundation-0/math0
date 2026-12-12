"""Independent oracle for every binary-payoff 2 by 2 bimatrix game."""

from fractions import Fraction
from itertools import product


def cases():
    # The only possible isolated interior indifference point is 1/2.
    # Midpoints 1/4 and 3/4 sample the two open intervals on each axis.
    for index, pay in enumerate(product((0, 1), repeat=8)):
        a, b, c, d, e, f, g, h = pay
        points = {}
        finite = True
        for i, j in product(range(5), repeat=2):
            row_diff = (a - c) * j + (b - d) * (4 - j)
            col_diff = (e - f) * i + (g - h) * (4 - i)
            if (i < 4 and row_diff > 0) or (i > 0 and row_diff < 0):
                continue
            if (j < 4 and col_diff > 0) or (j > 0 and col_diff < 0):
                continue
            if i % 2 or j % 2:
                finite = False
            support = (i > 0, i < 4, j > 0, j < 4)
            points[support] = tuple(Fraction(z, 4) for z in (i, 4 - i, j, 4 - j))
        # A continuum still gets one genuine equilibrium for each support.
        witnesses = [x for pair in points.values() for x in pair]
        fields = ("all-nash", f"binary-{index}", 2, 2, *pay, len(points), *witnesses)
        yield finite, (" ".join(map(str, fields)) + "\n").encode("ascii")
