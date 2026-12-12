"""Formal series, congruences, and exact witnesses against binary64 tests."""

import sys

from . import divisors, pentagonal
from .checks import expect_rejection, require

LIMIT = 600
PROGRESSIONS = ((5, 4), (7, 5), (11, 6))


def product(degree):
    # Descending order multiplies by (1 - q^part) exactly once.
    coefficients = [1] + [0] * degree
    for part in range(1, degree + 1):
        for n in range(degree, part - 1, -1):
            coefficients[n] -= coefficients[n - part]
    return coefficients


def check_inverse(counts, factors):
    limit = len(counts) - 1
    signed = [0] * (limit + 1)
    # Both signs of the index occur. Exponents for |m| > limit exceed limit.
    for m in range(-limit, limit + 1):
        degree = (3 * m * m - m) // 2
        if degree <= limit:
            signed[degree] += 1 if m % 2 == 0 else -1
    require(factors == signed, "distinct product differs from pentagonal series")
    residuals = []
    for n in range(limit + 1):
        value = sum(counts[n - j] * factors[j] for j in range(n + 1))
        residuals.append(value - int(n == 0))
        require(residuals[-1] == 0, f"inverse residual at q^{n}")
    return residuals


def agree(euler, divisor):
    require(len(euler) == len(divisor) == LIMIT + 1, "series length")
    for n, (a, b) in enumerate(zip(euler, divisor)):
        require(type(a) is int and type(b) is int and a == b > 0,
                f"recurrence disagreement at {n}")
    for n, value in ((0, 1), (28, 3718), (200, 3972999029388),
                     (400, 6727090051741041926), (406, 9725512513742021729)):
        require(euler[n] == value, f"incorrect p({n})")


def congruences(counts):
    rows = []
    for modulus, offset in PROGRESSIONS:
        for n in range(offset, len(counts), modulus):
            quotient, remainder = divmod(counts[n], modulus)
            require(remainder == 0, f"mod {modulus} at {n}")
            rows.append(dict(n=n, modulus=modulus, quotient=quotient))
    return rows


def obstructions(counts):
    # Either of these disjoint complete sets of representatives suffices.
    rows = []
    for n in range(26):
        k, r = divmod(n, 13)
        residue = counts[n] % 13
        require(residue != 0, f"invalid obstruction at {n}")
        rows.append(dict(r=r, k=k, n=n, p=counts[n], residue=residue))
    return rows


def nearest_binary64_integer(value):
    """Round positive integers by keeping 53 bits and breaking ties to even."""
    step = 1 << max(0, value.bit_length() - 53)
    high, low = divmod(value, step)
    if 2 * low > step or (2 * low == step and high % 2):
        high += 1
    return high * step


def precision(counts):
    info = sys.float_info
    require((info.radix, info.mant_dig, info.max_exp) == (2, 53, 1024), "need binary64")
    rounded = [int(float(x)) for x in counts]
    require(rounded == [nearest_binary64_integer(x) for x in counts],
            "binary64 conversion differs from integer rounding")
    above = next(n for n, x in enumerate(counts) if x > 2**53)
    loss = next(n for n, x in enumerate(counts) if rounded[n] != x)
    wide = next(n for n, x in enumerate(counts) if x >= 2**64)
    require((above, loss, wide) == (300, 301, 417), "wrong precision boundaries")
    require(rounded[406] - counts[406] == 927, "p(406) conversion")
    for (m, r), first, later in zip(PROGRESSIONS, (304, 306, 314), (409, 411, 413)):
        bad = [n for n in range(r, len(counts), m) if rounded[n] % m]
        require(bad and bad[0] == first and counts[first] % m == 0,
                f"first binary64 false negative mod {m}")
        require(later in bad and counts[later] % m == 0, f"later witness mod {m}")
    rows = []
    for n in range(above - 1, len(counts)):
        exact = counts[n]
        approx = rounded[n]
        rows.append(dict(n=n, p=exact, binary64_integer=approx, error=approx - exact,
                         exact_residues=[exact % m for m, _ in PROGRESSIONS],
                         rounded_residues=[approx % m for m, _ in PROGRESSIONS],
                         false_negatives=[m for m, r in PROGRESSIONS
                                          if n % m == r and approx % m]))
    return rows


def certificates():
    p = pentagonal.counts(LIMIT)
    independent, sigma = divisors.solve(LIMIT)
    agree(p, independent)
    factors = product(LIMIT)
    residuals = check_inverse(p, factors)
    series = [dict(n=n, p=value, sigma1=sigma[n], euler=factors[n],
                   inverse_residual=residuals[n]) for n, value in enumerate(p)]
    return p, {"series": series, "ramanujan": congruences(p),
               "mod13": obstructions(p), "binary64": precision(p)}


def mutation_tests(p):
    def changed(index, value):
        copy = p.copy()
        copy[index] = value
        return copy

    factors = product(LIMIT)
    tests = expect_rejection(agree, p, changed(52, p[52] + 1))
    tests += expect_rejection(agree, changed(8, float(p[8])), p)
    tests += expect_rejection(agree, p, p[:-1])
    tests += expect_rejection(check_inverse, changed(0, 0), factors)
    tests += expect_rejection(check_inverse, changed(200, p[200] - 1), factors)
    factors[12] *= -1
    tests += expect_rejection(check_inverse, p, factors)
    for m, r in PROGRESSIONS:
        n = 8 * m + r
        tests += expect_rejection(congruences, changed(n, p[n] ^ 1))
    tests += expect_rejection(obstructions, changed(12, 78))
    tests += expect_rejection(obstructions, changed(13, 104))
    tests += expect_rejection(precision, changed(301, int(float(p[301]))))
    tests += expect_rejection(precision, changed(406, p[406] + 1))
    return tests
