"""Small prime fields. Distinct degrees, trial splitting and Rabin checks."""

from itertools import product
from math import isqrt

from .poly import mul, sub, trim

X = (0, 1)


def prime(p):
    return type(p) is int and p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def reduce_poly(f, p):
    return trim(c % p for c in f)


def monic(f, p):
    f = reduce_poly(f, p)
    scale = pow(f[-1], -1, p)
    return reduce_poly((scale * c for c in f), p)


def division(f, g, p):
    f, g = reduce_poly(f, p), reduce_poly(g, p)
    if g == (0,):
        raise ZeroDivisionError("zero divisor modulo p")
    q = [0] * max(1, len(f) - len(g) + 1)
    inv = pow(g[-1], -1, p)
    while f != (0,) and len(f) >= len(g):
        offset = len(f) - len(g)
        q[offset] = c = f[-1] * inv % p
        f = reduce_poly(sub(f, (0,)*offset + tuple(c*b for b in g)), p)
    return trim(q), f


def gcd(a, b, p):
    while b != (0,):
        a, b = b, division(a, b, p)[1]
    return monic(a, p)


def power(a, n, f, p):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative exponent")
    b = (1,)
    while n:
        if n & 1:
            b = division(mul(a, b), f, p)[1]
        n //= 2
        if n:
            a = division(mul(a, a), f, p)[1]
    return b


def rabin(f, p):
    if not prime(p) or len(f) < 2 or f[-1] % p == 0:
        return False
    f = monic(f, p)
    n = len(f) - 1
    x = division(X, f, p)[1]
    for q in range(2, n+1):
        if n % q == 0 and prime(q):
            h = sub(power(x, p**(n//q), f, p), x)
            if gcd(f, reduce_poly(h, p), p) != (1,):
                return False
    return power(x, p**n, f, p) == x


def distinct_degrees(f, p):
    """Yield (degree, product of all factors of this degree) for good p."""
    if not prime(p) or len(f) < 2 or f[-1] % p == 0:
        raise ValueError("bad prime or degree loss")
    f = monic(f, p)
    df = reduce_poly((i*c for i, c in enumerate(f) if i), p)
    if gcd(f, df, p) != (1,):
        raise ValueError("ramified reduction")
    x, d = X, 1
    while 2*d <= len(f)-1:
        x = power(x, p, f, p)
        bucket = gcd(f, reduce_poly(sub(x, X), p), p)
        if bucket != (1,):
            yield d, bucket
            f, rem = division(f, bucket, p)
            if rem != (0,):
                raise ArithmeticError("inexact degree split")
        d += 1
    if len(f) > 1:
        yield len(f)-1, f


def factors(f, p):
    """Split equal degrees by enumeration, then verify each factor and product."""
    parts = []
    for d, h in distinct_degrees(f, p):
        if len(h) > d+1:
            for low in product(range(p), repeat=d):
                g = low + (1,)
                q, r = division(h, g, p)
                if r == (0,):
                    parts.append(g)
                    h = q
                    if len(h) == d+1:
                        break
        parts.append(h)
    target = (f[-1] % p,)
    for g in parts:
        if not rabin(g, p):
            raise ArithmeticError("reducible factor")
        target = reduce_poly(mul(target, g), p)
    if len(set(parts)) != len(parts) or target != reduce_poly(f, p):
        raise ArithmeticError("bad factorization")
    return tuple(sorted(parts, key=lambda h: (len(h), h)))


def shape(parts):
    return "".join(str(len(g)-1) for g in parts)
