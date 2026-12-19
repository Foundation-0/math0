"""Small dense polynomials over the rationals. Zero has one coefficient."""

from fractions import Fraction as Q
from itertools import zip_longest
from math import comb

ZERO = (Q(0),)
ONE = (Q(1),)


def trim(coeffs):
    end = len(coeffs)
    while end and not coeffs[end - 1]:
        end -= 1
    return tuple(coeffs[:end]) if end else ZERO


def add(p, q):
    return trim([a + b for a, b in zip_longest(p, q, fillvalue=0)])


def scale(p, c):
    return tuple(c * a for a in p) if c else ZERO


def mul(p, q):
    coeffs = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    coeffs[i+j] += a * b
    return trim(coeffs)


def divide(p, d):
    if not d[-1]:
        raise ZeroDivisionError("divisor needs a nonzero leading term")
    rem = list(p)
    quot = [0] * (len(p) - len(d) + 1)
    for i in reversed(range(len(quot))):
        quot[i] = Q(rem[i + len(d) - 1], d[-1])
        for j, c in enumerate(d):
            rem[i+j] -= c * quot[i]
    return trim(quot), trim(rem)


def value(p, x):
    y = 0
    for c in reversed(p):
        y = y * x + c
    return y


def derivative(p):
    return trim([i * p[i] for i in range(1, len(p))])


def weight(a, b):
    left = tuple((-1)**i * comb(a, i) for i in range(a+1))
    right = tuple(comb(b, i) for i in range(b+1))
    return mul(left, right)


def integral(p):
    return sum((Q(2*p[i], i+1) for i in range(0, len(p), 2)), Q(0))


class Mismatch(ArithmeticError):
    """One of the exact certificate comparisons failed."""


def require(condition, detail):
    if not condition:
        raise Mismatch(detail)


def reject(test, *args):
    """Only an explicit mathematical failure counts as a detected mutation."""
    try:
        test(*args)
    except Mismatch:
        return 1
    raise RuntimeError(f"mutation survived {test.__name__}")
