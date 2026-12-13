"""Closed finite sums for the native kernels. No backward recurrence or SIMD."""

from fractions import Fraction
from functools import lru_cache
from math import comb, factorial


@lru_cache(maxsize=8192)
def mode(family, n, x, q):
    """T, Legendre or physicists' Hermite evaluated by a binomial expansion."""
    if family not in range(3) or n < 0 or q <= 0:
        raise ValueError("unknown mode")
    if n == 0:
        return 1
    value = Fraction(0)
    for k in range(n//2+1):
        d = n-2*k
        if family == 0:
            a = Fraction(n*comb(n-k, k)*2**d, 2*(n-k))
        elif family == 1:
            a = Fraction(factorial(n)*comb(n, k)*comb(2*n-2*k, n), 2**n)
        else:
            a = Fraction(factorial(n)*2**d, factorial(k)*factorial(d))
        value += a * (-q*q)**k * x**d
    if value.denominator != 1:
        raise ArithmeticError("nonintegral scaled polynomial")
    return value.numerator


def series(family, coeff, x, q):
    return sum(a*mode(family, k, x, q) for k, a in enumerate(coeff) if a)


@lru_cache(maxsize=2048)
def discrete(nodes, k, j):
    """Uniform Hahn polynomial from its terminating binomial series."""
    if not (0 <= j < nodes and 0 <= k < nodes):
        raise ValueError("grid or order")
    total = sum(Fraction((-1)**h * comb(k, h)*comb(k+h, h)*comb(j, h),
                         comb(nodes-1, h)) for h in range(k+1))
    total *= (-1)**k * factorial(k)**2 * comb(nodes-1, k)
    if total.denominator != 1:
        raise ArithmeticError("nonintegral discrete polynomial")
    return total.numerator


def transform(nodes, degree, samples, count):
    return [sum(discrete(nodes, k, j)*samples[j*count+i] for j in range(nodes))
            for k in range(degree+1) for i in range(count)]
