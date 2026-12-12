"""Hilbert reciprocity and local isotropy of non-degenerate diagonal forms."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod

from common import check, factors, prime, vp


def _places(xs):
    return [0, *sorted({2}.union(*(factors(abs(x)) for x in xs)))]


def _audit_places(xs, rows):
    """Check a complete prime support and recover signed squarefree parts."""
    check(len(rows) >= 2 and [r[0] for r in rows[:2]] == [0, 2], "missing place")
    rest = list(xs)
    reduced = [1 if x > 0 else -1 for x in xs]
    last = 0
    for p, *_ in rows[1:]:
        check(p > last and prime(p), "invalid prime ordering")
        last = p
        check(p == 2 or any(x % p == 0 for x in rest), "extraneous prime")
        for i, x in enumerate(rest):
            e = vp(x, p)
            rest[i] //= p**e
            if e % 2:
                reduced[i] *= p
    check(all(abs(x) == 1 for x in rest), "incomplete factorisation")
    return reduced


def _symbol_row(a, b, p):
    """Expand the three exponent bits separately at each place."""
    if p == 0:
        u, v = (1 if x > 0 else -1 for x in (a, b))
        alpha = beta = t = w = 0
        s = int(a < 0 and b < 0)
    else:
        alpha, beta = vp(a, p), vp(b, p)
        m = 8 if p == 2 else p
        u, v = (a // p**alpha) % m, (b // p**beta) % m
        if p == 2:
            s = (u - 1) // 2 * ((v - 1) // 2)
            t = alpha * ((v*v - 1) // 8)
            w = beta * ((u*u - 1) // 8)
        else:
            e = (p - 1) // 2
            s = alpha * beta * e
            t = alpha * (pow(v, e, p) == p - 1)
            w = beta * (pow(u, e, p) == p - 1)
    return [p, alpha, beta, u, v, s % 2, t % 2, w % 2, (-1)**((s + t + w) % 2)]


def hilbert(a, b, p):
    """Return (a,b)_p for nonzero rationals, with p=0 for infinity."""
    check(type(p) is int and (p == 0 or prime(p)), "invalid place")
    check(all(type(x) in (int, Fraction) and x for x in (a, b)), "nonzero rationals")
    # Multiplying by the square of each denominator preserves the square class.
    x, y = (z.numerator * z.denominator for z in (a, b))
    return _symbol_row(x, y, p)[-1]


def _is_square(x, p):
    if p == 0:
        return x > 0
    k = vp(x, p)
    u = x // p**k
    return k % 2 == 0 and (u % 8 == 1 if p == 2 else pow(u, (p - 1) // 2, p) == 1)


def _invariants(coeff, p):
    n, det = len(coeff), prod(coeff)
    c = prod(_symbol_row(a, b, p)[-1] for a, b in combinations(coeff, 2))
    square = _is_square(det, p)
    ternary = 0
    if n == 3:
        a, b, d = coeff
        ternary = _symbol_row(-a*b, -a*d, p)[-1]
        check(ternary == c * _symbol_row(-1, -det, p)[-1], "ternary invariant")
    if p == 0:
        isotropic = min(coeff) < 0 < max(coeff)
    elif n == 3:
        isotropic = ternary == 1
    elif n == 4:
        isotropic = not square or c == _symbol_row(-1, -1, p)[-1]
    else:
        isotropic = True
    return [p, c, int(square), ternary, int(isotropic)]


def _value(coeff, point):
    return sum(a*x*x for a, x in zip(coeff, point))


def _verify_form(r):
    _, coeff, sol, rows, bad = r
    n = len(coeff)
    check(3 <= n <= 5 and all(0 < abs(x) <= 4095 for x in coeff), "form range")
    _audit_places(coeff, rows)
    failed = []
    for row in rows:
        p, _, _, _, iso, point = row
        check(row[:5] == _invariants(coeff, p), "wrong local invariant")
        if p:
            check(len(point) == n and all(0 <= x < p for x in point), "modular point")
            check(any(point) and _value(coeff, point) % p == 0, "no modular zero")
        else:
            check(point == [], "real place")
        if not iso:
            failed.append(p)
    check(prod(row[1] for row in rows) == 1, "Hasse reciprocity")
    check(bad == failed, "wrong obstructions")
    if n == 3:
        check(len(bad) % 2 == 0, "ternary parity")
    if bad:
        check(sol == [], "obstructed form")
    else:
        check(all(abs(x) < 1 << 55 for x in sol), "point range")
        check(len(sol) == n and gcd(*sol) == 1, "primitive point")
        check(_value(coeff, sol) == 0, "global residual")


def verify(r):
    if r[0] == 41:
        _verify_form(r)
        return
    tag, a, b, x, y, rows = r
    check(tag == 40 and a != 0 and b != 0, "invalid pair")
    check([x, y] == _audit_places([a, b], rows), "squarefree parts")
    for row in rows:
        check(row == _symbol_row(x, y, row[0]), "Hilbert expansion")
    check(prod(row[-1] for row in rows) == 1, "Hilbert reciprocity")


def reciprocity(a, b):
    """Construct a tag 40 certificate for a pair of nonzero integers."""
    check(all(type(z) is int and z for z in (a, b)), "nonzero integers")
    x, y = ((1 if z > 0 else -1) * prod(q for q, k in factors(abs(z)).items() if k % 2)
            for z in (a, b))
    return [40, a, b, x, y, [_symbol_row(x, y, p) for p in _places([a, b])]]


def _mod_point(coeff, p):
    # At every odd critical prime some coefficient vanishes. At 2 any pair
    # of odd coefficients also gives a zero. Singular zeros need not lift.
    if p == 0:
        return []
    for i, a in enumerate(coeff):
        if a % p == 0:
            return [int(i == j) for j in range(len(coeff))]
    check(p == 2, "unexpected place")
    return [1, 1] + [0] * (len(coeff) - 2)


def form(coeff, solution):
    """Attach place data to a primitive solution, or [] for an obstruction."""
    check(3 <= len(coeff) <= 5 and all(0 < abs(x) <= 4095 for x in coeff), "form range")
    rows = [_invariants(coeff, p) + [_mod_point(coeff, p)] for p in _places(coeff)]
    return [41, coeff, solution, rows, [row[0] for row in rows if not row[4]]]


def records():
    # All ordered pairs of square classes in Q_2, plus shared odd factors,
    # high powers, and sign changes that retain the same finite support.
    classes = (1, -1, 5, -5, 2, -2, 10, -10)
    for a, b in product(classes, repeat=2):
        yield reciprocity(a, b)
    for a, b in [
        (2, 3), (3, 2), (3, 3), (-3, -3), (3, -3), (-1, 7), (6, 15), (15, 21),
        (7, 11), (11, 13), (13, 17), (17, 19), (19, 23), (23, 29), (29, 31), (31, 37),
        (-12, 15), (-30, 42), (231, 385), (-105, -165), (-17, 51), (45, -75),
        (4, 9), (49, -121), (81, 125), (32, -128), (-225, 147), (1009, 1013),
        (65537, -257), (2**31 - 1, 3), (-(2**49), 3**23), (5**18, -(7**15)),
    ]:
        yield reciprocity(a, b)
    for coeff, solution in [
        ([1, 1, -5], [1, 2, 1]), ([1, 1, -3], []), ([1, -2, -3], []),
        ([1, 1, 1], []), ([3, 4, -5], []), ([3, 4, -7], [1, 1, 1]),
        ([1, 1, -21], []), ([1, 1, -231], []), ([1, 1, -65], [1, 8, 1]),
        ([2, 3, -5], [1, 1, 1]), ([5, -13, 8], [1, 1, 1]), ([1, 1, -7], []),
        ([1, 1, -7, -7], []), ([1, 1, 1, -7], []), ([1, 1, 1, 1], []),
        ([1, 1, 1, -3], [1, 1, 1, 1]), ([1, 1, -5, -5], [1, 3, 1, 1]),
        ([2, -3, 7, -6], [1, 1, 1, 1]),
        ([1, 1, -7, -7, 1], [1, 2, 1, 1, 3]), ([1, 1, 1, 1, -7], [1, 1, 1, 2, 1]),
        ([2, 3, 5, 7, -17], [1, 1, 1, 1, 1]), ([1, 1, 1, 1, 1], []),
    ]:
        yield form(coeff, solution)
