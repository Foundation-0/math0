#!/usr/bin/env python3
"""Deterministic scan behind docs/FUTURE_BACK_UNLOCKS.md.

The big-descent row polynomial is B_n(t) = sum_k b_{n,k} t^k with

    b_{n,k} = sum_j C(k+2-j, j) C(n-k-2+j, k),

binomials outside their support being zero. This script scans every r x r
minor of the array (b_{n,k}) with row indices in {2, ..., N_r} and column
indices in {0, ..., r}, for r = 2, 3, 4, 5 and N_r = 90, 28, 12, 9, and
reports whether any minor is negative; the exit status is 1 if one is. It is the
reproducible source of the counts quoted in the note.
"""
import sys
from itertools import combinations
from math import comb

ROWS = {2: 90, 3: 28, 4: 12, 5: 9}


def b(n, k):
    if k < 0:
        return 0
    total = 0
    for j in range(0, k + 2):
        a = k + 2 - j
        c = n - k - 2 + j
        if 0 <= j <= a and 0 <= k <= c:
            total += comb(a, j) * comb(c, k)
    return total


def det_int(mat):
    # Expansion by permutations; the matrices here have r <= 5.
    n = len(mat)
    total = 0
    for perm in _perms(n):
        sign = _sign(perm)
        prod = 1
        for i, j in enumerate(perm):
            prod *= mat[i][j]
        total += sign * prod
    return total


def _perms(n):
    if n == 0:
        yield ()
        return
    for i in range(n):
        for rest in _perms(n - 1):
            yield (i,) + tuple(j + (j >= i) for j in rest)


def _sign(perm):
    inv = sum(1 for i in range(len(perm)) for j in range(i + 1, len(perm)) if perm[i] > perm[j])
    return -1 if inv % 2 else 1


def main():
    grand = 0
    bad = 0
    for r in (2, 3, 4, 5):
        n_max = ROWS[r]
        cols = list(range(r + 1))
        count = 0
        negatives = 0
        zeros = 0
        for rows in combinations(range(2, n_max + 1), r):
            for cs in combinations(cols, r):
                d = det_int([[b(n, k) for k in cs] for n in rows])
                count += 1
                if d < 0:
                    negatives += 1
                elif d == 0:
                    zeros += 1
        grand += count
        bad += negatives
        print(f"order {r}: rows 2..{n_max}, cols 0..{r}: {count} minors, "
              f"{negatives} negative, {zeros} zero")
    print(f"total minors: {grand}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
