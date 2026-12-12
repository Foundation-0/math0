"""Integer elimination for rational and prime fields, and exact TU tests."""

from itertools import combinations
from math import gcd

from .axioms import check_ranks

FIELDS = (2, 3, 5, 7, 0)  # zero denotes characteristic zero over Q


def _extend(basis, column, p):
    # Each pivot is nonzero in the chosen field. Cross multiplication
    # avoids division, including rational intermediate entries.
    v = column
    for i, u in basis:
        if v[i]:
            v = tuple(u[i] * a - v[i] * b for a, b in zip(v, u))
            if p:
                v = tuple(x % p for x in v)
            else:
                divisor = gcd(*v)
                if divisor > 1:
                    v = tuple(x // divisor for x in v)
    for i, x in enumerate(v):
        if x:
            return basis + ((i, v),)
    return basis


def column_ranks(matrix, p):
    """Compute every subset rank by extending exact echelon bases.

    The row count is in [1,5], the column count in [1,10] and the
    absolute entry bound is 64. All columns use the same field.
    """
    if type(p) is not int or p not in FIELDS:
        raise ValueError("unsupported field")
    if not 1 <= len(matrix) <= 5 or not 1 <= len(matrix[0]) <= 10:
        raise ValueError("unsupported matrix shape")
    n = len(matrix[0])
    for row in matrix:
        if len(row) != n or any(type(x) is not int or abs(x) > 64 for x in row):
            raise ValueError("invalid matrix entries")
    # Before step j, bases[m] represents subset m of the first j columns.
    bases = [()]
    for column in zip(*matrix):
        if p:
            column = tuple(x % p for x in column)
        bases += [_extend(b, column, p) for b in bases]
    return tuple(map(len, bases))


def check_representation(ranks, matrix, p):
    """Require the specified matrix to represent this complete rank table."""
    check_ranks(ranks)
    actual = column_ranks(matrix, p)
    if len(actual) != len(ranks):
        raise ValueError("matrix width does not match the ground set")
    for mask, (observed, target) in enumerate(zip(actual, ranks)):
        if observed != target:
            raise ValueError(f"rank mismatch on subset {mask}")


def determinant(rows):
    """Fraction-free Bareiss elimination on a square integer matrix."""
    a = [list(row) for row in rows]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("expected a square matrix")
    previous = sign = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                t = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(t, previous)
                if remainder:
                    raise ValueError("inexact Bareiss division")
        previous = a[k][k]
    return sign * a[-1][-1] if n else 1


def camion(matrix):
    """Check a proposed signing by Camion's test and by all square minors."""
    counts = [0, 0, 0]
    eulerian = 0
    height, width = len(matrix), len(matrix[0])
    for k in range(1, min(height, width) + 1):
        for rows in combinations(matrix, k):
            for indices in combinations(range(width), k):
                block = [tuple(row[j] for j in indices) for row in rows]
                det = determinant(block)
                if det not in (-1, 0, 1):
                    raise ValueError(f"not totally unimodular, minor {det}")
                counts[det + 1] += 1
                if (all(sum(row) % 2 == 0 for row in block) and
                        all(sum(col) % 2 == 0 for col in zip(*block))):
                    eulerian += 1
                    if sum(map(sum, block)) % 4:
                        raise ValueError("Camion signing fails")
    return sum(counts), *counts, eulerian
