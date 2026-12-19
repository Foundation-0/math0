"""Dense polynomials in ascending order over Z or Q. Zero is (0,)."""

from fractions import Fraction
from itertools import zip_longest
from math import isqrt


def trim(f):
    a = list(f)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a) or (0,)


def add(f, g):
    return trim(a + b for a, b in zip_longest(f, g, fillvalue=0))


def sub(f, g):
    return trim(a - b for a, b in zip_longest(f, g, fillvalue=0))


def mul(f, g):
    product = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            product[i+j] += a * b
    return trim(product)


def evaluate(f, x):
    result = 0
    for a in reversed(f):
        result = result * x + a
    return result


def divrem(f, g):
    """Euclidean division in Q[x], including nonmonic divisors."""
    f, g = trim(f), trim(g)
    if g == (0,):
        raise ZeroDivisionError("zero polynomial")
    q = [0] * max(1, len(f) - len(g) + 1)
    while f != (0,) and len(f) >= len(g):
        offset = len(f) - len(g)
        c = Fraction(f[-1], g[-1])
        q[offset] = c
        f = sub(f, (0,) * offset + tuple(c * a for a in g))
    return trim(q), f


def divexact(f, g):
    """Require divisibility in Z[x]."""
    q, r = divrem(f, g)
    if r != (0,) or any(c.denominator != 1 for c in q):
        raise ValueError("nonintegral or inexact polynomial quotient")
    return tuple(map(int, q))


def monic_integral(f):
    """Clear denominators and scale roots by the integral leading coefficient."""
    from math import lcm

    if not all(type(c) in (int, Fraction) for c in f):
        raise TypeError("integer or rational coefficients required")
    f = trim(f)
    if len(f) < 2:
        raise ValueError("nonconstant polynomial required")
    l = lcm(*(c.denominator for c in f))
    a = tuple(int(c * l) for c in f)
    n = len(a) - 1
    return tuple(a[i] * a[-1]**(n-1-i) for i in range(n)) + (1,)


def determinant(rows):
    """Fraction-free Bareiss elimination with row pivoting."""
    m = [list(row) for row in rows]
    n = len(m)
    if any(len(row) != n for row in m):
        raise ValueError("nonsquare matrix")
    sign = previous = 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if m[i][k]), None)
        if i is None:
            return 0
        if i != k:
            m[k], m[i] = m[i], m[k]
            sign = -sign
        pivot = m[k][k]
        for row in m[k+1:]:
            for j in range(k+1, n):
                t = row[j] * pivot - row[k] * m[k][j]
                row[j], r = divmod(t, previous)
                if r:
                    raise ArithmeticError("inexact pivot")
        previous = pivot
    return sign * m[-1][-1] if n else 1


def resultant(f, g):
    """Sylvester resultant for integral coefficients."""
    if any(type(a) is not int for a in (*f, *g)):
        raise TypeError("integer coefficients required")
    f, g = trim(f), trim(g)
    if f == (0,) or g == (0,):
        return 0
    matrix = []
    for h, count in ((f, len(g)-1), (g, len(f)-1)):
        for i in range(count):
            matrix.append([0]*i + list(reversed(h)) + [0]*(count-1-i))
    return determinant(matrix)


def discriminant(f):
    f = trim(f)
    n = len(f) - 1
    if n < 1:
        raise ValueError("nonconstant polynomial required")
    derivative = tuple(i * f[i] for i in range(1, n+1))
    value = (-1)**(n*(n-1)//2) * resultant(f, derivative)
    d, r = divmod(value, f[-1])
    if r:
        raise ArithmeticError("nonintegral discriminant")
    return d


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def integer_roots(f):
    """Distinct roots via divisors of the first nonzero coefficient."""
    if trim(f) == (0,):
        raise ValueError("infinitely many roots")
    c = abs(next(x for x in f if x))
    candidates = {0} if not f[0] else set()
    for i in range(1, isqrt(c)+1):
        if c % i == 0:
            candidates.update((i, -i, c//i, -c//i))
    return tuple(x for x in sorted(candidates) if evaluate(f, x) == 0)
