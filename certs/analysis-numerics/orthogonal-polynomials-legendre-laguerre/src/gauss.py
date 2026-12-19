"""Gauss–Legendre certificates by radical evaluation and rational division."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial, isqrt


class InvalidCertificate(ValueError):
    """An exact quadrature identity failed."""


@dataclass(frozen=True)
class Quadratic:
    """a + b sqrt(d), with coefficients in the same lower field."""

    a: F | Quadratic
    b: F | Quadratic
    d: int | Quadratic

    def __add__(self, other):
        if isinstance(other, Quadratic):
            if self.d != other.d:
                raise TypeError("different quadratic extensions")
            return Quadratic(self.a + other.a, self.b + other.b, self.d)
        return Quadratic(self.a + other, self.b, self.d)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Quadratic):
            if self.d != other.d:
                raise TypeError("different quadratic extensions")
            return Quadratic(self.a * other.a + self.d * self.b * other.b,
                             self.a * other.b + self.b * other.a, self.d)
        return Quadratic(self.a * other, self.b * other, self.d)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def descend(self):
        if self.b != 0 * self.b:
            raise InvalidCertificate("uncancelled radical")
        return self.a

    def norm(self):
        return self.a * self.a - self.d * self.b * self.b


def _sign(x):
    """If the summands have opposite signs, compare their squares."""
    if not isinstance(x, Quadratic):
        return (x > 0) - (x < 0)
    a, b = _sign(x.a), _sign(x.b)
    return a * _sign(x.norm()) if a * b < 0 else a or b


def _root(d, denominator):
    # A square in a quadratic field has square norm in the rationals.
    test = d.norm() if isinstance(d, Quadratic) else F(d)
    if (_sign(d) <= 0 or test.denominator != 1 or test <= 0
            or isqrt(test.numerator) ** 2 == test):
        raise InvalidCertificate("expected a positive nonsquare radicand")
    zero = F(0) * d
    return Quadratic(zero, zero + F(1, denominator), d)


def _rule(n):
    """Return (nonnegative node, per-node weight) for each sign orbit."""
    if n == 1:
        return [(F(0), F(2))]
    if n == 2:
        return [(_root(3, 3), F(1))]
    if n == 3:
        return [(F(0), F(8, 9)), (_root(15, 5), F(5, 9))]
    if n not in (4, 5):
        raise ValueError("unsupported rule order")
    groups = [] if n == 4 else [(F(0), F(128, 225))]
    for s in (-1, 1):
        if n == 4:
            d = Quadratic(F(525), F(70 * s), 30)
            w = Quadratic(F(1, 2), F(-s, 36), 30)
            x = _root(d, 35)
        else:
            d = Quadratic(F(245), F(14 * s), 70)
            w = Quadratic(F(322, 900), F(-13 * s, 900), 70)
            x = _root(d, 21)
        groups.append((x, Quadratic(w, 0 * w, d)))
    return groups


def _bonnet(n, x):
    """Evaluate P_n and P'_n together by differentiating the recurrence."""
    p, prev = 1 + 0 * x, 0 * x
    dp, dprev = 0 * x, 0 * x
    for j in range(n):
        a, b = F(2 * j + 1, j + 1), F(-j, j + 1)
        dp, dprev = a * (p + x * dp) + b * dprev, dp
        p, prev = a * x * p + b * prev, p
    return p, dp


def _radical_moments(n, groups):
    moments = [F(0)] * (2 * n + 1)
    last_square = F(-1)
    count = 0
    for x, w in groups:
        if _sign(w) <= 0 or _sign(x) < 0:
            raise InvalidCertificate("invalid node sign or weight")
        pair = isinstance(x, Quadratic)
        square = (x * x).descend() if pair else x * x
        if _sign(square - last_square) <= 0 or _sign(1 - square) <= 0:
            raise InvalidCertificate("repeated, unordered or exterior node")
        if pair != (_sign(x) > 0):
            raise InvalidCertificate("invalid sign orbit")
        last_square = square
        local = [0 * x] * len(moments)
        for t in ((-x, x) if pair else (x,)):
            count += 1
            p, dp = _bonnet(n, t)
            if p != 0 * t:
                raise InvalidCertificate("node fails the Legendre recurrence")
            if w * (1 - t * t) * dp * dp != 2 + 0 * t:
                raise InvalidCertificate("incorrect derivative weight")
            term = w + 0 * t
            for k in range(len(local)):
                local[k] += term
                term *= t
        # Only add the two quartic orbits after cancelling their outer radicals.
        for k, value in enumerate(local):
            moments[k] += value.descend() if pair else value
    if count != n:
        raise InvalidCertificate("incorrect node count")
    result = [v.descend() if isinstance(v, Quadratic) else v for v in moments]
    leading = F(1)
    for j in range(n):
        leading *= F(2 * j + 1, j + 1)
    for m, moment in enumerate(result):
        error = F(1 - (-1) ** (m + 1), m + 1) - moment
        expected = F(2, 2 * n + 1) if m == 2 * n else 0
        if leading * leading * error != expected:
            raise InvalidCertificate("incorrect radical moment")
    return result


# Rational path. All polynomials here are in ascending powers of x.
def _rodrigues(n):
    p = [F(0)] * (n + 1)
    for j in range(n // 2 + 1):
        p[n - 2 * j] = F((-1) ** j * factorial(2 * n - 2 * j),
                         2**n * factorial(j) * factorial(n - j) * factorial(n - 2 * j))
    return p


def _divide(m, p):
    """Divide x^m by p, padding the remainder to deg(p) coefficients."""
    n = len(p) - 1
    rem = [F(0)] * max(m + 1, n)
    rem[m] = F(1)
    q = [F(0)] * max(0, m + 1 - n)
    for i in reversed(range(len(q))):
        q[i] = rem[i + n] / p[n]
        for j, c in enumerate(p):
            rem[i + j] -= q[i] * c
    return q, rem[:n]


def _integral(poly):
    return sum((F(2, k + 1) * poly[k] for k in range(0, len(poly), 2)), F(0))


def _product(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def _check_division(n, m, p, q, r):
    if len(r) != n or len(q) != max(0, m + 1 - n):
        raise InvalidCertificate("incorrect division degrees")
    product = _product(q, p)
    for j in range(len(product)):
        if product[j] + (r[j] if j < n else 0) != int(j == m):
            raise InvalidCertificate("division fails coefficient reconstruction")
    error = _integral(product)
    expected = F(0) if m < 2 * n else F(2, 2 * n + 1) / p[n] ** 2
    if error != expected:
        raise InvalidCertificate("incorrect quotient contribution")
    return _integral(r), error


def _encode(x):
    if isinstance(x, Quadratic):
        return {"a": _encode(x.a), "b": _encode(x.b), "d": _encode(x.d)}
    return str(x)


def _check_legendre(n, p):
    if len(p) != n + 1 or sum(p) != 1:
        raise InvalidCertificate("incorrect Legendre normalization")
    norm = _integral(_product(p, p))
    if norm != F(2, 2 * n + 1):
        raise InvalidCertificate("incorrect Legendre square integral")
    return norm


def certificates():
    rules, moments = [], []
    for n in range(1, 6):
        groups = _rule(n)
        values = _radical_moments(n, groups)
        p = _rodrigues(n)
        norm = _check_legendre(n, p)
        rules.append({
            "n": n, "P": list(map(str, p)), "square_error": str(norm),
            "orbits": [{"x": _encode(x), "weight": _encode(w)} for x, w in groups],
        })
        for m, value in enumerate(values):
            q, r = _divide(m, p)
            remainder, error = _check_division(n, m, p, q, r)
            if remainder != value:
                raise InvalidCertificate("radical sum and integrated remainder differ")
            moments.append({
                "n": n, "m": m, "q": list(map(str, q)), "r": list(map(str, r)),
                "quadrature": str(value), "integral": str(value + error), "error": str(error),
            })
    return {"gauss_rules": rules, "gauss_moments": moments}


def mutations():
    killed = 0

    def reject(label, check, *args):
        nonlocal killed
        try:
            check(*args)
        except InvalidCertificate as error:
            if str(error) != label:
                raise
            killed += 1
            return
        raise RuntimeError(f"surviving Gauss mutation in {check.__name__}")

    for n in range(1, 6):
        groups = _rule(n)
        x, w = groups[-1]
        reject("incorrect node count", _radical_moments, n, groups[:-1])
        reject("invalid node sign or weight", _radical_moments, n, groups[:-1] + [(x, -w)])
        reject("incorrect derivative weight", _radical_moments, n,
               groups[:-1] + [(x, w + F(1, 97))])
        if n > 1:
            reject("node fails the Legendre recurrence", _radical_moments, n,
                   groups[:-1] + [(x * F(99, 100), w)])
        if n >= 4:
            reject("repeated, unordered or exterior node", _radical_moments, n,
                   groups[:-1] + [groups[-2]])
        p = _rodrigues(n)
        reject("incorrect Legendre normalization", _check_legendre, n, [-a for a in p])
        bad = p.copy()
        bad[0] += 1
        bad[1] -= 1
        reject("incorrect Legendre square integral", _check_legendre, n, bad)
        for m in range(2 * n + 1):
            q, r = _divide(m, p)
            reject("division fails coefficient reconstruction", _check_division,
                   n, m, p, q, [r[0] + 1] + r[1:])
            if q:
                reject("division fails coefficient reconstruction", _check_division,
                       n, m, p, q[:-1] + [q[-1] - 1], r)
    return killed
