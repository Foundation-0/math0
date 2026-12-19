"""Rational p-adic geometry. None denotes +infinity in the public API."""

from fractions import Fraction
from itertools import product
from math import gcd

from common import check, factors, prime, vp


def v_p(x, p):
    check(type(x) in (int, Fraction) and type(p) is int and prime(p), "expected rational and prime")
    if not x:
        return None
    return vp(x.numerator, p) - vp(x.denominator, p)


def encode(x):
    return [x.numerator, x.denominator]


def rational(row):
    a, b = row
    check(b > 0 and gcd(a, b) == 1, "noncanonical rational")
    return Fraction(a, b)


def order(x, p):
    value = v_p(x, p)
    return [] if value is None else value


def minimum(a, b):
    if a == []:
        return b
    if b == []:
        return a
    return min(a, b)


def relation(dist, r, s):
    if dist != [] and dist < min(r, s):
        return 0
    if r == s:
        return 1
    return 2 if r > s else 3


def verify(row):
    tag = row[0]
    if tag == 10:
        _, p, x, value = row
        check(value == order(rational(x), p), "valuation mismatch")
    elif tag == 11:
        _, p, a, b, c, sides, mask = row
        a, b, c = map(rational, (a, b, c))
        x, y = b - a, c - b
        u, v, w = order(x, p), order(y, p), order(x + y, p)
        check(sides == [u, v, w], "incorrect side valuations")
        m = minimum(u, v)
        check(minimum(m, w) == m, "ultrametric inequality")
        check(u == v or w == m, "unequal orders force equality")
        longest = [i for i, value in enumerate(sides) if value == m]
        check(len(longest) >= 2 and mask == sum(1 << i for i in longest), "longest sides")
    elif tag == 12:
        _, p, a, r, b, s, dist, code = row
        check(type(r) is int and type(s) is int, "radius exponents")
        check(dist == order(rational(a) - rational(b), p), "centre distance")
        check(code == relation(dist, r, s), "incorrect ball relation")
    elif tag == 13:
        _, pair, support = row
        x = rational(pair)
        check(x != 0, "product formula excludes zero")
        left, right = abs(x.numerator), x.denominator
        prev = 1
        for p, exponent in support:
            check(prev < p and prime(p), "prime support must be strictly increasing")
            check(exponent != 0 and exponent == v_p(x, p), "factor exponent")
            if exponent < 0:
                left *= p ** (-exponent)
            else:
                right *= p ** exponent
            prev = p
        check(left == right, "incomplete finite support")
    elif tag == 14:
        _, n, expected = row
        check(int(prime(n)) == expected, "primality classification")
    else:
        raise ValueError("unknown geometry tag")


def records():
    rationals = {Fraction(a, b) for a, b in product(
        (-343, -81, -30, -1, 0, 1, 2, 5, 13, 17, 45, 64, 121, 625, 1001, 1729),
        (1, 2, 3, 5, 7, 11, 16, 27, 65, 2310))}
    rationals.update((Fraction(2**61 - 1, 3**30), Fraction(1, 2**61),
                      Fraction(-(5**18) * 7**4, 2**37 * 3**5), Fraction(1 << 61, 5**26)))
    for x in sorted(rationals):
        for p in (2, 3, 5, 7, 11, 13, 17, 41, 2**61 - 1):
            yield [10, p, encode(x), order(x, p)]
        if x:
            support = set(factors(abs(x.numerator))) | set(factors(x.denominator))
            yield [13, encode(x), [[p, v_p(x, p)] for p in sorted(support)]]
    for p in (2, 3, 5, 7, 11, 101):
        a = Fraction(-1, 6)
        steps = (0, 1, -1, p, 1 - p**4, Fraction(1, p), Fraction(p + 1, p**2))
        for x, y in product(steps, repeat=2):
            sides = [order(t, p) for t in (x, y, x + y)]
            m = minimum(*sides[:2])
            mask = sum(1 << i for i, e in enumerate(sides) if e == m)
            yield [11, p, encode(a), encode(a + x), encode(a + x + y), sides, mask]
        for x, r, s in product(steps, (-2, 0, 1, 3), (-2, 0, 1, 3)):
            d = order(x, p)
            yield [12, p, encode(a), r, encode(a + x), s, d, relation(d, r, s)]
    # Independently specified expected answers, including strong pseudoprimes.
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 101, 107, 257,
              1009, 1013, 65537, 2**31 - 1, 2**61 - 1):
        yield [14, p, 1]
    for n in (0, 1, 4, 561, 1105, 1729, 2047, 1373653, 3215031751,
              341550071728321, 3825123056546413051, 2**62 - 1):
        yield [14, n, 0]
