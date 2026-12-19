"""Deterministic polynomials and exact binary32 rounding witnesses."""

from fractions import Fraction as Q

from exact import add, mul, poly, scale


def orthogonal(family, n):
    a, b = poly([1]), poly([0, 1])
    if n == 0:
        return a
    for k in range(2, n + 1):
        x_b = (Q(0),) + b
        if family == "T":
            c = add(scale(x_b, 2), scale(a, -1))
        elif family == "P":
            c = scale(add(scale(x_b, 2*k - 1), scale(a, 1-k)), Q(1, k))
        else:
            raise ValueError(family)
        a, b = b, c
    return b


def linear_product(roots):
    p = poly([1])
    for r in roots:
        p = mul(p, [-r, 1])
    return p


def mignotte(m, a):
    return poly([-1, 2*a, -a*a] + [0] * (2*m - 3) + [1])


def tangency_parameter(m):
    d = 1 << 96
    lo, hi = d, 2*d
    while hi - lo > 1:
        k = (lo + hi) // 2
        if k**m * (m-1)**(m-1) > (m*d)**m:
            hi = k
        else:
            lo = k
    return Q(hi, d)


def root_cases():
    """Yield name, polynomial, width bits and expected distinct real count."""
    for n in range(2, 21):
        for family in ("T", "P"):
            yield f"{family}{n}", orthogonal(family, n), 14, n
    yield "rational", scale(linear_product([Q(-3, 7), 0, Q(1, 5), Q(17, 9)]),
                            Q(-7, 13)), 16, 4
    yield "no-real", poly([1, 0, -1, 0, 1]), 14, 0
    yield "sparse", poly([0, -1] + [0] * 18 + [1]), 14, 2
    yield "close-dyadic", linear_product([1, 1 + Q(1, 2**84), 2]), 14, 3
    w = linear_product(range(1, 21))
    yield "W20", w, 16, 20
    yield "W20-perturbed", add(w, [0]*19 + [-Q(1, 2**23)]), 16, 10
    for m in (3, 4, 5):
        yield f"integer-{2*m}", mignotte(m, 1024), 192, 4
        yield f"tangent-{2*m}", mignotte(m, tangency_parameter(m)), 80, 4
        p = mignotte(m, tangency_parameter(m))
        for k in (1, 11):
            rounded = tuple(binary32(k*c) for c in p)
            count = 4 if (m, k) == (5, 1) else 2
            yield f"rounded-{2*m}-{k}", rounded, 24, count


def repeated_cases():
    for m in range(2, 9):
        yield f"power-{m}", [Q(1, 3)] * m
    yield "endpoint", [1, 1, 2]
    yield "mixed", [-2] * 3 + [0] * 4 + [Q(1, 3)] * 5 + [4] * 2


def binary32(x):
    """Correct rounding to nearest, ties to even, for normal results here."""
    x = Q(x)
    if not x:
        return Q(0)
    if x < 0:
        return -binary32(-x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**e:
        e -= 1
    if not -126 <= e <= 127:
        raise ValueError("outside normal binary32 range")
    unit = Q(2)**(e - 23)
    y = round(x / unit) * unit
    if y >= 2**128:
        raise ValueError("binary32 overflow")
    return y
