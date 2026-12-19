"""Exact payoff convention. The empty and grand coalitions are included."""

from fractions import Fraction
from math import lcm


def dimension(v):
    n = len(v).bit_length() - 1
    if not 3 <= n <= 6 or len(v) != 1 << n or v[0] != 0:
        raise ValueError("expected a normalized game with 3 to 6 players")
    if any(type(z) not in (int, Fraction) for z in v):
        raise ValueError("expected exact rational values")
    return n


def subset_sums(x):
    paid = [0]
    for amount in x:
        paid.extend([a + amount for a in paid])
    return paid


def excesses(v, x):
    if dimension(v) != len(x) or any(type(z) not in (int, Fraction) for z in x):
        raise ValueError("expected one exact share per player")
    return tuple(z - a for z, a in zip(v, subset_sums(x)))


def member(v, x):
    e = excesses(v, x)
    return e[-1] == 0 and max(e[1:-1]) <= 0


def integers(numbers):
    scale = lcm(*(z.denominator for z in numbers))
    return tuple(z.numerator * (scale // z.denominator) for z in numbers), scale


def violations(v):
    """Return the number of failed supermodularity tests, over ordered pairs."""
    dimension(v)
    table, _ = integers(v)
    return sum(table[s | t] + table[s & t] < a + b
               for s, a in enumerate(table) for t, b in enumerate(table))
