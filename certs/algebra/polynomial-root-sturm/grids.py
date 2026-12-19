"""Portable fixtures for bitwise checks of the signed 64-bit kernels."""

from fractions import Fraction as Q

from exact import (bounds, changes, evaluate, integer_chain, poly, primitive,
                   require, sturm)
from families import linear_product, orthogonal


def grid(p, d, radius):
    rows = integer_chain(p)
    require(rows == tuple(map(primitive, sturm(p))), "unexpected grid chain")
    z = rows[0]
    row = [d, len(rows), 2 * radius + 1]
    for f in rows:
        row.extend([len(f) - 1, *f])
    row.extend([changes(z), changes(c * (-1)**i for i, c in enumerate(z))])
    cauchy, _ = bounds(z)
    # Bound absolute partial sums even in the absence of cancellation.
    limit = 2**63 - 1
    for f in rows:
        n = len(f) - 1
        require(sum(abs(c) * radius**i * d**(n-i) for i, c in enumerate(f))
                <= limit, "grid too wide")
    require(d * cauchy * abs(z[-1]) <= limit, "bound product overflow")
    for x in range(-radius, radius + 1):
        point = Q(x, d)
        values = []
        for f in rows:
            h = evaluate(f, point) * d**(len(f) - 1)
            require(h.denominator == 1, "nonintegral grid value")
            values.append(h.numerator)
        row.extend([x, changes(values), int(abs(point) <= cauchy), *values])
    return row


def cases():
    for name in ("T", "P"):
        for n in range(2, 21):
            p = orthogonal(name, n)
            d, radius = ((32, 128) if n <= 6 else (16, 67) if n <= 8 else
                         (4, 16) if n <= 11 else (2, 5) if n <= 15 else (1, 2))
            yield grid(p, d, radius)
    for n in range(2, 9):
        yield grid(linear_product(range(1, n+1)), 8, 81)
    yield grid(poly([2**34 + 1, 0, -(2**33 + 3)]), 64, 195)
    yield grid(poly([0, -1, 0, 1]), 1024, 2047)
    yield grid(poly([-1] + [0]*19 + [1]), 4, 8)
