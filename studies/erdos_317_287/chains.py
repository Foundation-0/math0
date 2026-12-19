"""Check consecutive forbidden denominators and the order witnesses for 287."""

from math import gcd, isqrt


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0 or n % 3 == 0:
        return n in (2, 3)
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def small(row):
    p, q, end = row
    if p <= 3 or not prime(p) or not prime(q) or abs(q - 2 * p) != 1:
        raise AssertionError("bad pair")
    if end != 3 * p - 1:
        raise AssertionError("invalid two-multiple endpoint")
    return max(2 * p, q), end


def large(row):
    q, e = row
    if q <= 137 or e < 1 or not prime(q):
        raise AssertionError("invalid power")
    h = q**e
    p = 2 * h + 1
    w = pow(2, (p - 1) // q, p)
    if pow(w, q, p) != 1 or gcd(w - 1, p) != 1 or h <= isqrt(p):
        raise AssertionError("order certificate failed")
    return p, 27 * h // 5


def extend(end, interval):
    lo, hi = interval
    if lo > end + 1 or hi <= end:
        raise AssertionError(("disconnected or redundant row", end, lo, hi))
    return hi
