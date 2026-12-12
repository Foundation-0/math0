"""Period, sign and binary64 counterexamples with exact controls."""

from fractions import Fraction
from math import comb
from sys import float_info


def require(test, message):
    if not test:
        raise ValueError(message)


def period_two():
    # x + 2y <= t. Each additional horizontal row loses two lattice points.
    counts = []
    for t in range(33):
        count = sum(x + 2*y <= t for x in range(t+1) for y in range(t+1))
        k, odd = divmod(t, 2)
        require(count == (k+1)*(k+1+odd), "parity formula")
        counts.append(count)
    d2 = [a - 2*b + c for a, b, c in zip(counts, counts[1:], counts[2:])]
    require(d2 == [1 - (t % 2) for t in range(len(d2))], "second difference")
    return {"name": "period-two", "vertices": [["0", "0"], ["1", "0"], ["0", "1/2"]],
            "counts_from_zero": counts, "second_differences": d2}


def even_part():
    # Unit cube at t=2. Strictly interior points have three coordinates in (0, 2).
    closed, interior = 3**3, 1**3
    even = 12 * (3*2**2 + 1)
    require(6*(closed-interior) == even != 6*(closed+interior), "reciprocity sign")
    return {"name": "cube-sign", "t": 2, "closed": closed, "interior": interior,
            "six_sum": 6*(closed+interior), "six_difference": 6*(closed-interior),
            "twelve_even_part": even}


def solve(nodes, samples, field):
    """Monomial Vandermonde elimination with partial pivoting, in the indicated field."""
    a = [[field(x**k) for k in range(4)] + [field(y)]
         for x, y in zip(nodes, samples, strict=True)]
    for k in range(4):
        p = max(range(k, 4), key=lambda j: abs(a[j][k]))
        a[k], a[p] = a[p], a[k]
        for j in range(k+1, 4):
            ratio = a[j][k] / a[k][k]
            for s in range(k+1, 5):
                a[j][s] -= ratio * a[k][s]
    c = [field(0)] * 4
    for k in reversed(range(4)):
        c[k] = (a[k][4] - sum(a[k][s]*c[s] for s in range(k+1, 4))) / a[k][k]
    return c


def numerator(c):
    vals = [sum(a*x**j for j, a in enumerate(c)) for x in range(4)]
    return [sum((-1)**j * comb(4, j) * vals[k-j] for j in range(k+1))
            for k in range(4)]


def drift(r, start):
    require((float_info.radix, float_info.mant_dig) == (2, 53), "requires binary64")
    nodes = list(range(start, start+4))
    # Reeve numerator gives counts independently of the power basis.
    samples = [comb(t+3, 3) + (r-1)*comb(t+1, 3) for t in nodes]
    require(max(nodes[-1]**3, *samples) < 2**53, "inexact input risk")
    exact = solve(nodes, samples, Fraction)
    approx = solve(nodes, samples, float)
    h = [1, 0, r-1, 0]
    require([6*x for x in exact] == [6, 12-r, 6, r] and numerator(exact) == h,
            "exact Vandermonde control")
    rounded = list(map(round, numerator(approx)))
    require(rounded != h, "missing drift")
    return {"name": f"binary64-reeve-{r}", "nodes": nodes, "samples": samples,
            "coefficients": list(map(str, exact)), "h": h,
            "binary64_hex": [v.hex() for v in approx], "rounded_h": rounded}
