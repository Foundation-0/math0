"""Integer primitives. Every public field parameter is checked by its caller."""

from math import isqrt


def check(condition, message="invalid witness"):
    if not condition:
        raise ValueError(message)


def prime(p):
    """Deterministic for 0 <= p < 2^64 by Sorenson and Webster."""
    if not 2 <= p < 1 << 64:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if p in bases:
        return True
    if any(p % q == 0 for q in bases):
        return False
    s = ((p - 1) & (1 - p)).bit_length() - 1
    d = (p - 1) >> s
    for a in bases:
        x = pow(a, d, p)
        if x == 1 or x == p - 1:
            continue
        for _ in range(s - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True


def vp(n, p):
    """Finite valuation at a previously checked prime."""
    check(n != 0 and p > 1, "finite valuation requires a nonzero input")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def factors(n):
    check(n > 0, "factorisation requires a positive integer")
    result = {}
    d = 2
    while d <= isqrt(n):
        if prime(n):
            break
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result
