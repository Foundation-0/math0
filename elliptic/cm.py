"""Enclose singular moduli using Eisenstein series and rational arithmetic."""

from fractions import Fraction as Q
from math import gcd, isqrt

from .models import invariants, require


# Positive magnitudes of order discriminants and short integral models.
CM_MODELS = (
    (3, 0, 1), (4, -1, 0), (7, -35, 98), (8, -30, 56),
    (11, -264, 1694), (12, -15, 22), (16, -11, 14),
    (19, -152, 722), (27, -120, 506), (28, -595, 5586),
    (43, -3440, 77658), (67, -29480, 1948226), (163, -8697680, 9873093538),
)


def _class_one(d):
    forms = []
    for a in range(1, isqrt(d // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(d + b*b, 4*a)
            if rem or a > c or gcd(a, b, c) != 1:
                continue
            if b < 0 and (a == c or a == -b):
                continue
            forms.append((a, b, c))
    require(len(forms) == 1 and forms[0][:2] == (1, d % 2), "reduced forms")


def _atan(n):
    # Two consecutive partial sums of arctan(1/n).
    terms = [Q((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(55)]
    return sum(terms[:-1]), sum(terms)


def _q_abs(d):
    a, b = _atan(5)
    c, e = _atan(239)
    scale = 1 << 160
    r = isqrt(d * scale**2)
    lo = (16*a - 4*e) * r // 64
    hi = -(-(16*b - 4*c) * (r+1) // 64)
    require(0 < lo < hi < scale, "argument reduction")
    # exp(x), 0 < x < 1. Enclose each term in units of 1/scale.
    low = high = t = u = scale
    for k in range(1, 51):
        t = t*lo // (scale*k)
        u = -(-u*hi // (scale*k))
        low += t
        high += u
    # The omitted terms total less than 2/51! < 1/scale.
    high += 1
    lower = (low**64) // scale**63
    upper = -(-(high**64) // scale**63)
    # Round outwards again before taking high powers in the series.
    return Q(scale**2 // upper, scale), Q(-(-scale**2 // lower), scale)


def _series(d, weight, coefficient):
    q, r = _q_abs(d)
    require(0 < q <= r < Q(1, 200), "nome bound")
    left = right = Q(1)
    for n in range(1, 25):
        sigma = sum(m**(weight-1) for m in range(1, n+1) if n % m == 0)
        term = coefficient * sigma * (-1)**(d*n)
        x, y = term * q**n, term * r**n
        left += min(x, y)
        right += max(x, y)
    tail = Q(2 * 504 * 25**6, 200**25)
    return left - tail, right + tail


def _singular_modulus(d, j):
    _class_one(d)
    a, b = _series(d, 4, 240)
    c, e = _series(d, 6, -504)
    # j = 1728 E4^3 / (E4^3 - E6^2).
    low_square = 0 if c <= 0 <= e else min(c*c, e*e)
    den = a**3 - max(c*c, e*e), b**3 - low_square
    require(den[0]*den[1] > 0, "nonvanishing discriminant")
    for u in (a, b):
        for v in den:
            require(abs(1728*u**3/v - j) < Q(1, 2), "CM enclosure")


def _factor(n):
    if n == 0:
        return "0"
    x = abs(n)
    p, factors = 2, []
    while p*p <= x:
        k = 0
        while x % p == 0:
            x //= p
            k += 1
        if k:
            factors.append(f"{p}^{k}")
        p += 1
    if x > 1:
        factors.append(f"{x}^1")
    return ("-" if n < 0 else "") + ("*".join(factors) or "1")


def rows():
    for d, a, b in CM_MODELS:
        inv = invariants((0, 0, 0, a, b))
        require(inv.j.denominator == 1, "CM integrality")
        j = inv.j.numerator
        _singular_modulus(d, j)
        fields = ("cm", -d, a, b, *inv, j, _factor(j), _factor(j - 1728))
        yield " ".join(map(str, fields))
