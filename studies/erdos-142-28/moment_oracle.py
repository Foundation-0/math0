"""Independent expansion of the Laguerre moment certificate in Hesse's §4."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, factorial
from pathlib import Path


def polynomials(degree):
    """Return M_n(t) = 4**n L_n(t/4) from the monic three-term recurrence."""
    table = [[1], [-1, 1]]
    for n in range(1, degree):
        row = [0, *table[n]]
        for k, c in enumerate(table[n]):
            row[k] -= (4*n + 1) * c
        for k, c in enumerate(table[n - 1]):
            row[k] -= 2*n * (2*n - 1) * c
        table.append(row)
    return table


def polarise(left, right):
    """Symmetrise M_i(4s) M_j(4v) in X=2(s+v), V=sv.

    Put z=2(s-v). Discard odd powers of z and use z²=X²-16V.
    """
    terms = defaultdict(int)
    for a, u in enumerate(left):
        for b, v in enumerate(right):
            for h in range((a + b)//2 + 1):
                # Coefficient of z**(2h) in (1+z)**a (1-z)**b.
                c = sum((-1)**k * comb(b, k) * comb(a, 2*h - k)
                        for k in range(max(0, 2*h - a), min(b, 2*h) + 1))
                for r in range(h + 1):
                    terms[a + b - 2*r, r] += u * v * c * comb(h, r) * (-16)**r
    return [(power, index, c) for (power, index), c in terms.items() if c]


def expand(rows):
    first, second, third, fourth, product = rows
    degree = len(first) - len(third)
    if degree < 5 or any(type(c) is not int for row in rows for c in row):
        raise AssertionError("invalid rows")
    strict = list(combinations(range(degree + 1), 2))
    diagonal = [(i, i) for i in range(degree)]
    fifth = list(combinations_with_replacement(range(6), 2))[:-1]
    scale = 10**32 * 4**(2*degree)
    laguerre = polynomials(degree)
    pairs = {(i, j): polarise(left, right)
             for i, left in enumerate(laguerre) for j, right in enumerate(laguerre)}

    weights = defaultdict(int)
    means = 0
    for sign, row in [(1, first), (1, second), (-1, third), (-1, fourth), (0, product)]:
        positions = {1: diagonal + strict, -1: strict, 0: fifth}[sign]
        entries = []
        for (i, j), num in zip(positions, row, strict=True):
            if num:
                value = num * 4**(2*degree - i - j)
                entries.append((i, j, value))
                if sign and i != j:
                    entries.append((j, i, sign * value))
        if sign:
            means += sum(w * factorial(2*i) for i, j, w in entries if i == j)**2
        for i, j, x in entries:
            for k, l, y in entries:
                # For an intensity row conjugation swaps the latter two indices.
                key = ((i, l), (j, k)) if sign else ((i, j), (k, l))
                weights[key] += x * y

    # Powers of X already include the powers of two in the denominator of (4.1).
    facts = [factorial(n) for n in range(4*degree + 1)]
    ell = defaultdict(int)
    for (left, right), weight in weights.items():
        if weight:
            for a, i, u in pairs[left]:
                for b, j, v in pairs[right]:
                    n = 2*(i + j)
                    key = (i, j) if i <= j else (j, i)
                    ell[key] += weight * u * v * (facts[n + a + b] // facts[n])
    return [str(Fraction(means, scale**2)),
            [[i, j, str(Fraction(c, scale**2))] for (i, j), c in sorted(ell.items()) if c]]


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("rows.json").read_text(encoding="utf-8"))
    print(json.dumps(expand(data)))
