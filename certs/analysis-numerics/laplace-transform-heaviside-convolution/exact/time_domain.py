"""Classical right-hand calculus on sums of polynomial times exponential.

Public terms (c, a, m) denote c exp(a t) t**m / m!. Internally each
dictionary entry (a, m) stores the ordinary coefficient of exp(a t) t**m.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, factorial


def _rational(x):
    if type(x) not in (int, Fraction):
        raise TypeError("expected an integer or a Fraction")
    return Fraction(x)


def _order(n):
    if type(n) is not int:
        raise TypeError("expected an integer order")
    if n < 0:
        raise ValueError("negative order")
    return n


def _ordinary(f):
    p = defaultdict(Fraction)
    for c, a, m in f:
        _order(m)
        p[_rational(a), m] += _rational(c) / factorial(m)
    return {key: v for key, v in p.items() if v}


def _signal(p):
    return tuple((v * factorial(m), a, m) for (a, m), v in sorted(p.items()) if v)


def canonical(f):
    """Collect equal terms, drop zeros and sort by exponent and degree."""
    return _signal(_ordinary(f))


def _differentiate(p):
    result = defaultdict(Fraction)
    for (a, m), v in p.items():
        result[a, m] += a * v
        if m:
            result[a, m - 1] += m * v
    return result


def _nth(f, n):
    p = _ordinary(f)
    for _ in range(_order(n)):
        p = _differentiate(p)
    return p


def derivative(f, n=1):
    """Differentiate n times on the open positive half-line."""
    return _signal(_nth(f, n))


def initial(f, n=0):
    """Return the right limit of the nth derivative at zero."""
    return sum((v for (_, m), v in _nth(f, n).items() if m == 0), Fraction(0))


def operator(f, coefficients):
    """Apply a polynomial in d/dt by Horner's rule, lowest coefficient first."""
    p = _ordinary(f)
    result = {}
    for coefficient in reversed(tuple(coefficients)):
        c = _rational(coefficient)
        result = _differentiate(result)
        for key, v in p.items():
            result[key] += c * v
    return _signal(result)


def shift(f, a):
    """Multiply by exp(a t)."""
    a = _rational(a)
    return _signal({(b + a, m): v for (b, m), v in _ordinary(f).items()})


def times_power(f, m):
    """Multiply by t**m."""
    _order(m)
    return _signal({(b, k + m): v for (b, k), v in _ordinary(f).items()})


def _integral(rate, degree):
    """Yield ordinary terms of the integral of x**degree exp(rate x) from 0 to t."""
    if rate == 0:
        yield rate, degree + 1, Fraction(1, degree + 1)
        return

    # Solve P' + rate P = x**degree from the highest coefficient down.
    # The two endpoints contribute exp(rate t) P(t) and -P(0).
    coefficient = 1 / rate
    for k in range(degree, 0, -1):
        yield rate, k, coefficient
        coefficient *= -k / rate
    yield rate, 0, coefficient
    yield Fraction(0), 0, -coefficient


def convolve(f, g):
    """Expand g(t-x) and integrate f(x) g(t-x) term by term on [0, t]."""
    left, right = _ordinary(f), _ordinary(g)
    result = defaultdict(Fraction)
    for (a, m), c in left.items():
        for (b, n), d in right.items():
            for j in range(n + 1):
                scale = c * d * comb(n, j) * (-1) ** j
                for rate, k, v in _integral(a - b, m + j):
                    result[b + rate, n - j + k] += scale * v
    return _signal(result)


def _add(p, q):
    result = [Fraction(0)] * max(len(p), len(q))
    for terms in (p, q):
        for i, v in enumerate(terms):
            result[i] += v
    while len(result) > 1 and not result[-1]:
        result.pop()
    return tuple(result)


def _multiply(p, q):
    result = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        for j, w in enumerate(q):
            result[i + j] += v * w
    return tuple(result)


def laplace(f):
    """Return numerator and denominator in ascending powers of s.

    For Re(s) > a the upper endpoint vanishes. Integration by parts gives
    (s-a) I[p] = p(0) + I[p'] for I[p] = integral of exp((a-s)t) p(t).
    Each derivative adds one boundary term and one denominator factor.
    """
    groups = defaultdict(dict)
    for (a, m), c in _ordinary(f).items():
        groups[a][m] = c
    zero, one = (Fraction(0),), (Fraction(1),)
    numerator, denominator = zero, one
    for a, terms in groups.items():
        p = [terms.get(k, Fraction(0)) for k in range(max(terms) + 1)]
        factor = (-a, Fraction(1))
        top, bottom = zero, one
        while p:
            top = _add(_multiply(top, factor), (p[0],))
            bottom = _multiply(bottom, factor)
            p = [k * p[k] for k in range(1, len(p))]
        numerator = _add(_multiply(numerator, bottom), _multiply(top, denominator))
        denominator = _multiply(denominator, bottom)
    return numerator, denominator
