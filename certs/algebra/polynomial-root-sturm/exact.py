"""Exact univariate arithmetic. Coefficients run from constant to leading."""

from fractions import Fraction as Q
from itertools import zip_longest
from math import gcd, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("expected int or Fraction")
    return Q(x)


def poly(coefficients):
    p = [rational(x) for x in coefficients]
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def add(a, b):
    return poly(x + y for x, y in zip_longest(a, b, fillvalue=0))


def scale(a, c):
    return poly(c * x for x in a)


def mul(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return poly(result)


def derivative(p):
    return poly(i * c for i, c in enumerate(p) if i)


def divrem(p, d):
    """Long division in Q[x]. The empty tuple represents zero."""
    p, d = list(poly(p)), poly(d)
    if not d:
        raise ZeroDivisionError("zero polynomial divisor")
    q = [Q(0)] * (len(p) - len(d) + 1)
    while len(p) >= len(d):
        k = len(p) - len(d)
        t = q[k] = p[-1] / d[-1]
        for i, c in enumerate(d):
            p[k + i] -= c * t
        while p and not p[-1]:
            p.pop()
    return tuple(q), tuple(p)


def polynomial_gcd(a, b):
    a, b = poly(a), poly(b)
    while b:
        a, b = b, divrem(a, b)[1]
    return scale(a, 1 / a[-1]) if a else ()


def square_free_part(p):
    p = poly(p)
    require(len(p) > 1, "expected a nonconstant polynomial")
    g = polynomial_gcd(p, derivative(p))
    result, remainder = divrem(p, g)
    require(not remainder and mul(result, g) == p, "inexact square-free division")
    return result, g


def signed_remainders(p):
    p = poly(p)
    require(len(p) > 1, "expected a nonconstant polynomial")
    chain = [p, derivative(p)]
    while True:
        remainder = divrem(*chain[-2:])[1]
        if not remainder:
            return tuple(chain)
        chain.append(scale(remainder, -1))


def sturm(p):
    p = poly(p)
    require(polynomial_gcd(p, derivative(p)) == (1,), "expected square-free input")
    return signed_remainders(p)


def primitive(p):
    """Clear denominators and content, preserving the sign."""
    denominator = lcm(*(c.denominator for c in p))
    z = [int(c * denominator) for c in p]
    content = gcd(*z)
    return tuple(x // content for x in z) if content else ()


def integer_chain(p):
    """Independent signed pseudo-remainders with positive rescaling only."""
    p = primitive(poly(p))
    require(len(p) > 1, "expected a nonconstant polynomial")
    rows = [p, primitive([i * p[i] for i in range(1, len(p))])]
    while len(rows[-1]) > 1:
        a, b = rows[-2:]
        while len(a) >= len(b):
            factor = a[-1] if b[-1] > 0 else -a[-1]
            shifted = (0,) * (len(a) - len(b)) + b
            a = [abs(b[-1]) * x - factor * y for x, y in zip(a, shifted)]
            while a and not a[-1]:
                a.pop()
        require(a, "nonconstant polynomial gcd")
        rows.append(primitive([-x for x in a]))
    return tuple(rows)


def sign(x):
    return (x > 0) - (x < 0)


def changes(values):
    previous = total = 0
    for value in values:
        if value:
            current = sign(value)
            total += previous == -current
            previous = current
    return total


def evaluate(p, x):
    x = rational(x)
    value = Q(0)
    for c in reversed(p):
        value = value * x + c
    return value


def homogeneous(p, x, d):
    """Return d**deg(p) p(x/d), without constructing a rational."""
    value, power = p[-1], 1
    for c in reversed(p[:-1]):
        power *= d
        value = value * x + c * power
    return value


def variation(rows, x):
    x = rational(x)
    return changes(homogeneous(p, x.numerator, x.denominator) for p in rows)


def infinities(rows):
    return (changes(p[-1] * (-1)**(len(p)-1) for p in rows),
            changes(p[-1] for p in rows))


def bounds(p):
    """Cauchy radius and least Fujiwara majorant on the 2^-12 grid."""
    z = primitive(poly(p))
    require(len(z) > 1, "expected a nonconstant polynomial")
    a, n = abs(z[-1]), len(z) - 1
    cauchy = 1 + Q(max(map(abs, z[:-1])), a)
    d = 1 << 12
    targets = [(abs(c) * (2*d)**(n-i) // (1 if i else 2), n-i)
               for i, c in enumerate(z[:-1]) if c]

    def covers(k):
        return all(a * k**j >= target for target, j in targets)

    low, high = -1, 1
    while not covers(high):
        high *= 2
    while high - low > 1:
        mid = (low + high) // 2
        if covers(mid):
            high = mid
        else:
            low = mid
    return cauchy, Q(high, d)
