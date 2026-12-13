"""Construct rational evidence from the defining binomial recurrence."""

from fractions import Fraction
from math import comb, factorial, isqrt, prod


def binomial(limit=60):
    values = [Fraction(1)]
    for m in range(1, limit + 1):
        total = sum(comb(m + 1, k) * x for k, x in enumerate(values))
        values.append(-total / (m + 1))
    return values


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def clausen(b):
    rows = []
    for m in range(2, 61, 2):
        factors = [p for p in primes(m + 1) if m % (p - 1) == 0]
        lifted = b[m] + sum(Fraction(1, p) for p in factors)
        if lifted.denominator != 1:
            raise ValueError(f"non-integral lift at {m}")
        rows.append(dict(m=m, primes=factors, denominator=prod(factors),
                         lifted=lifted.numerator))
    return rows


def kummer(b):
    # Reduce the quotient *before* inverting. A prime may divide an index.
    rows = []
    for p in primes(61)[1:]:
        irregular = [[m, b[m].numerator // p] for m in range(2, p - 1, 2)
                     if b[m].numerator % p == 0]
        pairs = []
        for m in range(2, 61, 2):
            if m % (p - 1) == 0:
                continue
            value = b[m] / m
            residue = value.numerator * pow(value.denominator, -1, p) % p
            for n in range(m + p - 1, 61, p - 1):
                pairs.append([m, n, residue])
        rows.append(dict(prime=p, irregular=irregular, pairs=pairs))
    return rows


def faulhaber(b):
    points = [*range(101), 257, 1024]
    plus = [*b]
    plus[1] = Fraction(1, 2)
    rows = []
    for p in range(21):
        # Descending powers, including the zero constant.
        coefficients = [comb(p + 1, k) * plus[k] / (p + 1)
                        for k in range(p + 1)] + [Fraction(0)]
        values = []
        for n in points:
            result = Fraction(0)
            for c in coefficients:
                result = result * n + c
            if result.denominator != 1:
                raise ValueError(f"non-integral sum for {p}, {n}")
            values.append(result.numerator)
        rows.append(dict(p=p, coefficients=list(map(str, coefficients)), sums=values))
    return dict(points=points, polynomials=rows)


def zeta(b):
    even = [(-1)**(k + 1) * 2**(2*k - 1) * b[2*k] / factorial(2*k)
            for k in range(1, 31)]
    nonpositive = [Fraction(-1, 2)] + [-b[n + 1] / (n + 1) for n in range(1, 60)]
    return dict(even=list(map(str, even)), nonpositive=list(map(str, nonpositive)))
