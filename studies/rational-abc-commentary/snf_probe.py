#!/usr/bin/env python3
"""Numerical probe for PROPOSAL_SNF.md (evidence only, not a proof).

For every nonzero integer matrix M of size 2x2 with entries in [-3, 3], and for
seeded random 3x3 matrices with entries in [-6, 6], it computes the Smith
invariant factors s_1 | ... | s_d as quotients of determinantal divisors
(gcd of all k x k minors), then checks for q in (2, 3, 5, 7):

  1. prod s_i == |det M|, when det M != 0;
  2. rank of M over F_q == #{i : q does not divide s_i}.

Pure stdlib, exact integer arithmetic. Prints the case count and the number of
mismatches, and exits 1 if any mismatch is found.
"""
from itertools import combinations, product
from math import gcd
import random
import sys

PRIMES = (2, 3, 5, 7)


def det(m):
    n = len(m)
    if n == 1:
        return m[0][0]
    return sum((-1) ** c * m[0][c] * det([row[:c] + row[c + 1:] for row in m[1:]])
               for c in range(n))


def invariant_factors(m):
    """Smith invariant factors via determinantal divisors d_k = gcd of k x k minors."""
    n = len(m)
    d = [1]
    for k in range(1, n + 1):
        g = 0
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                g = gcd(g, det([[m[r][c] for c in cols] for r in rows]))
        d.append(g)
    factors = []
    for k in range(1, n + 1):
        if d[k] == 0:
            factors.append(0)
        else:
            factors.append(d[k] // d[k - 1])
    return factors


def rank_mod(m, q):
    a = [[x % q for x in row] for row in m]
    n, cols = len(a), len(a[0])
    rank = 0
    for c in range(cols):
        piv = next((r for r in range(rank, n) if a[r][c]), None)
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        inv = pow(a[rank][c], -1, q)
        a[rank] = [(x * inv) % q for x in a[rank]]
        for r in range(n):
            if r != rank and a[r][c]:
                f = a[r][c]
                a[r] = [(x - f * y) % q for x, y in zip(a[r], a[rank])]
        rank += 1
    return rank


def cases():
    for e in product(range(-3, 4), repeat=4):
        if any(e):
            yield [list(e[0:2]), list(e[2:4])]
    rng = random.Random(20261216)
    for _ in range(2000):
        m = [[rng.randint(-6, 6) for _ in range(3)] for _ in range(3)]
        if any(any(row) for row in m):
            yield m


def main():
    count = mismatches = 0
    for m in cases():
        s = invariant_factors(m)
        dt = det(m)
        if dt != 0:
            prod = 1
            for x in s:
                prod *= x
            if prod != abs(dt):
                mismatches += 1
        for q in PRIMES:
            predicted = sum(1 for x in s if x % q != 0)
            if rank_mod(m, q) != predicted:
                mismatches += 1
        count += 1
    print(f"matrices={count} primes={len(PRIMES)} mismatches={mismatches}")
    return 1 if mismatches else 0


if __name__ == "__main__":
    sys.exit(main())
