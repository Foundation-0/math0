# SPDX-License-Identifier: Apache-2.0
"""Independent checks by rational enumeration and integer trial division."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt, lcm


def values(n):
    """All signed sums using each reciprocal at most once."""
    sums = {Fraction(0)}
    for j in range(1, n + 1):
        step = Fraction(1, j)
        sums = {value + delta for value in sums for delta in (-step, 0, step)}
    return sums


def single(a, b, p):
    """Union of supports with p-integral sum and no two adjacent omissions.

    Either endpoint of [a,b] may be omitted.
    """
    terms = range(a, b + 1)
    unit = {j: Fraction(1, j) for j in terms}
    available = set()
    for bits in product((0, 1), repeat=len(terms)):
        if any(left + right == 0 for left, right in zip(bits, bits[1:])):
            continue
        chosen = [j for j, take in zip(terms, bits) if take]
        total = sum((unit[j] for j in chosen), Fraction(0))
        if total.denominator % p:
            available.update(chosen)
    return available


def _prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def first_failure(n):
    """First prime above n/2 that cannot give scaled residue one."""
    scale = lcm(*range(1, n + 1))
    for p in range(n // 2 + 1, n + 1):
        if _prime(p):
            residues = {(scale // p * digit) % p for digit in (-1, 0, 1)}
            if 1 not in residues:
                return p
    return None


def bad(k):
    """Prime divisors of reduced numerators of nonempty reciprocal subsums."""
    primes = set()
    terms = [Fraction(1, j) for j in range(1, k + 1)]
    for size in range(1, k + 1):
        for selection in combinations(terms, size):
            rest = sum(selection, Fraction(0)).numerator
            d = 2
            while d * d <= rest:
                if rest % d == 0:
                    primes.add(d)
                    while rest % d == 0:
                        rest //= d
                d += 1
            if rest > 1:
                primes.add(rest)
    return primes


def certify_chain(rows):
    """Verify consecutive forbidden pairs and continuous coverage from row one."""
    end = None
    for i, row in enumerate(rows, start=1):
        if not isinstance(row, (list, tuple)) or len(row) != 3:
            raise AssertionError(f"Expected a triple at row {i}")
        if any(type(x) is not int for x in row):
            raise AssertionError(f"Expected integers at row {i}")
        p, q, hi = row
        if p < 5 or max(p, q) > 10**13 or abs(q - 2 * p) != 1:
            raise AssertionError(f"Invalid pair at row {i}")
        if not _prime(p) or not _prime(q):
            raise AssertionError(f"Composite factor at row {i}")
        lo = max(q, 2 * p)
        if hi < lo or min(q, 2 * p) < (hi + 1) // 2:
            raise AssertionError(f"Pair outside the common interval at row {i}")
        if hi >= 3 * p or hi >= 2 * q:
            raise AssertionError(f"Too many multiples at row {i}")
        if end is not None and lo > end + 1:
            raise AssertionError(f"Uncovered integer before row {i}")
        end = hi if end is None else max(end, hi)
    if end is None:
        raise AssertionError("Empty chain")
    return end


def peak(a, b, p, forced, omitted):
    """Find an admissible support by checking every possible completion."""
    required = set(forced)
    excluded = set(omitted)
    terms = set(range(a, b + 1))
    if required & excluded or not (required | excluded) <= terms:
        return None
    free = sorted(terms - required - excluded)
    for size in range(len(free) + 1):
        for extras in combinations(free, size):
            support = required.union(extras)
            if any(j not in support and j + 1 not in support for j in range(a, b)):
                continue
            total = sum((Fraction(1, j) for j in support), Fraction(0))
            if total.denominator % p:
                return support
    return None


def big_pair(q, e):
    """Certify q by trial division and 2q^e + 1 by the order of 2."""
    from math import gcd

    if type(q) is not int or type(e) is not int or e < 1:
        raise AssertionError("Expected an integer and a positive exponent")
    if not 137 < q < 10**14 or not _prime(q):
        raise AssertionError("Invalid prime base")
    power = q**e
    p = 2 * power + 1
    w = pow(2, q ** (e - 1), p)
    if gcd(w * w - 1, p) != 1 or pow(w, q, p) not in (1, p - 1):
        raise AssertionError("Order check failed")
    if power * power <= p:
        raise AssertionError("Insufficient known factor")
    return p, 27 * power // 5


def count_changes(n):
    """Count prime powers through n by sieving counts on floor quotients."""
    if n < 2:
        return 0
    grid = list(range(1, isqrt(n) + 1))
    keys = sorted(set(grid) | {n // j for j in grid}, reverse=True)
    counts = {x: x - 1 for x in keys}
    higher = 0
    for p in grid[1:]:
        below = counts[p-1]
        if counts[p] == below:
            continue
        power = p*p
        for x in keys:
            if x < power:
                break
            counts[x] -= counts[x // p] - below
        while power <= n:
            higher += 1
            power *= p
    return counts[n] + higher
