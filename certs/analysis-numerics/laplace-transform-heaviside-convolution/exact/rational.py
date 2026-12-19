"""Frequency-domain arithmetic. Coefficients are dense, constant term first."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb


def scalar(value):
    if type(value) not in (int, Q):
        raise TypeError("expected int or Fraction")
    return Q(value)


def order(n):
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer order")
    return n


ZERO, ONE = (Q(0),), (Q(1),)


def poly(values):
    p = [scalar(c) for c in values] or [Q(0)]
    while len(p) > 1 and not p[-1]:
        p.pop()
    return tuple(p)


def add(p, q):
    v = [Q(0)] * max(len(p), len(q))
    for part in (p, q):
        for i, c in enumerate(part):
            v[i] += c
    return poly(v)


def mul(p, q):
    v = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                v[i + j] += x * y
    return poly(v)


def scale(p, a):
    return poly(a * x for x in p)


def division(p, q):
    """Euclidean division over Q."""
    p, q = poly(p), poly(q)
    if q == ZERO:
        raise ZeroDivisionError("zero divisor polynomial")
    v = [Q(0)] * max(1, len(p) - len(q) + 1)
    while p != ZERO and len(p) >= len(q):
        i = len(p) - len(q)
        v[i] = p[-1] / q[-1]
        p = add(p, (Q(0),) * i + scale(q, -v[i]))
    return poly(v), p


def quotient(p, q):
    v, remainder = division(p, q)
    if remainder != ZERO:
        raise ValueError("inexact polynomial division")
    return v


def translate(p, a):
    """Taylor coefficients of p(a+x) by nested multiplication."""
    result = ZERO
    for c in reversed(p):
        result = add(mul(result, (a, Q(1))), (c,))
    return result


def diff(p):
    return poly(i * p[i] for i in range(1, len(p)))


def factored(poles):
    d = ONE
    for a, m in poles.items():
        if not order(m):
            raise ValueError("multiplicity must be positive")
        for _ in range(m):
            d = mul(d, (-scalar(a), Q(1)))
    return d


@dataclass(frozen=True, init=False)
class RF:
    """Reduced fraction with monic denominator."""

    num: tuple
    den: tuple

    def __init__(self, num, den=ONE):
        p, q = poly(num), poly(den)
        if q == ZERO:
            raise ZeroDivisionError("zero denominator")
        u, v = p, q
        while v != ZERO:
            u, v = v, division(u, v)[1]
        n, d = quotient(p, u), quotient(q, u)
        object.__setattr__(self, "num", scale(n, 1 / d[-1]))
        object.__setattr__(self, "den", scale(d, 1 / d[-1]))

    def __add__(self, other):
        return RF(add(mul(self.num, other.den), mul(other.num, self.den)), mul(self.den, other.den))

    def __sub__(self, other):
        return self + RF(scale(other.num, -1), other.den)

    def __mul__(self, other):
        return RF(mul(self.num, other.num), mul(self.den, other.den))

    def shifted(self, a):
        a = scalar(a)
        return RF(translate(self.num, -a), translate(self.den, -a))

    def differentiated(self, n=1):
        result = self
        for _ in range(order(n)):
            p, q = result.num, result.den
            result = RF(add(mul(diff(p), q), scale(mul(p, diff(q)), -1)), mul(q, q))
        return result

    def strictly_proper(self):
        return self.num == ZERO or len(self.num) < len(self.den)


def image(signal):
    """Construct the transform directly from the divided-power table."""
    result = RF(ZERO)
    for c, a, m in signal:
        result += RF((c,), factored({scalar(a): order(m) + 1}))
    return result


def derivative_image(h, jets):
    """s^n H(s) minus the unilateral boundary polynomial."""
    return RF((0,) * len(jets) + (1,)) * h - RF(reversed(jets))


def initial_jet(signal, n):
    """Coefficient of s^(-n-1) in the Laurent expansion at infinity."""
    order(n)
    return sum(
        (scalar(c) * comb(n, m) * scalar(a) ** (n - m) for c, a, m in signal if order(m) <= n), Q(0)
    )


def cover(num, den, poles):
    """Principal parts by Taylor division at each pole, including zero residues."""
    n, d = poly(num), poly(den)
    if d == ZERO or scale(factored(poles), d[-1]) != d:
        raise ValueError("incorrect denominator factorisation")
    if n != ZERO and len(n) >= len(d):
        raise ValueError("improper fraction")
    result = {}
    for a, m in poles.items():
        p = translate(n, a)
        # D(a+x)/x^m has invertible constant coefficient.
        q = translate(d, a)[m:]
        jet = []
        for j in range(m):
            value = p[j] if j < len(p) else Q(0)
            for i in range(1, min(j + 1, len(q))):
                value -= q[i] * jet[j - i]
            jet.append(value / q[0])
            result[a, m - j] = jet[j]
    return result
