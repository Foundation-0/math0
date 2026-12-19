"""Coefficient oracle B. Closed sums only, independent of polynomial arithmetic."""

from fractions import Fraction
from math import comb, factorial


def coefficients(kind, degree, alpha=0, beta=0):
    if degree < 0 or not isinstance(degree, int):
        raise ValueError("expected a nonnegative degree")
    out = [Fraction(0)] * (degree + 1)
    if kind == "J":
        # Leibniz expansion of Rodrigues in powers of x-1 and x+1.
        for m in range(degree + 1):
            r = degree - m
            factor = comb(degree + alpha, m) * comb(degree + beta, r)
            for i in range(r + 1):
                signed = (-1)**(r-i) * comb(r, i) * factor
                for j in range(m + 1):
                    out[i+j] += Fraction(signed * comb(m, j), 2**degree)
    elif kind == "P":
        # Differentiate the binomial expansion of (x^2-1)^degree.
        for j in range(degree // 2 + 1):
            out[degree - 2*j] = Fraction(
                (-1)**j * comb(degree, j) * factorial(2*degree - 2*j),
                2**degree * factorial(degree) * factorial(degree - 2*j))
    elif kind == "T" and degree == 0:
        out[0] = Fraction(1)
    elif kind in ("T", "U"):
        for j in range(degree // 2 + 1):
            power = degree - 2*j
            term = (-1)**j * comb(degree - j, j) * 2**power
            if kind == "T":
                out[power] = Fraction(degree * term, 2 * (degree - j))
            else:
                out[power] = Fraction(term)
    else:
        raise ValueError("unknown polynomial")
    return tuple(out)
