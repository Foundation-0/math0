"""Permutation definition, with exact integer marginals in common units."""

from fractions import Fraction
from itertools import permutations
from math import factorial, lcm


def average(v, visit=None):
    """Optionally pass each (order, scaled marginal vector, scale) to visit."""
    n = len(v).bit_length() - 1
    if (n < 1 or len(v) != 1 << n or v[0] != 0
            or any(type(a) not in (int, Fraction) for a in v)):
        raise ValueError("expected a normalized game on a power set")
    scale = lcm(*(a.denominator for a in v))
    table = [a.numerator * (scale // a.denominator) for a in v]
    totals = [0] * n
    vector = [0] * n
    for order in permutations(range(n)):
        prefix = 0
        previous = 0
        for i in order:
            prefix |= 1 << i
            worth = table[prefix]
            delta = worth - previous
            totals[i] += delta
            vector[i] = delta
            previous = worth
        if visit is not None:
            visit(order, tuple(vector), scale)
    return tuple(Fraction(t, factorial(n) * scale) for t in totals)
