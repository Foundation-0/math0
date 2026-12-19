"""Exact linear algebra. A failed PSD test returns a rational negative direction."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("expected an integer or Fraction")
    return Q(x)


def natural(x, minimum=0):
    if type(x) is not int or x < minimum:
        raise ValueError("expected an integer in range")
    return x


def matrix(rows):
    a = tuple(tuple(rational(x) for x in row) for row in rows)
    if not a or any(len(row) != len(a) for row in a):
        raise ValueError("expected nonempty square matrix")
    return a


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def quadratic(a, x):
    return dot(x, (dot(row, x) for row in a))


@dataclass(frozen=True)
class Factor:
    """With permuted rows, columns form the active columns of a unit lower L."""

    permutation: tuple
    pivots: tuple
    columns: tuple
    negative: tuple = ()

    @property
    def psd(self):
        return not self.negative

    def reconstruct(self):
        if not self.psd:
            raise ValueError("incomplete factorization")
        n = len(self.permutation)
        return tuple(tuple(sum((p * c[i] * c[j] for p, c in
                                zip(self.pivots, self.columns, strict=True)), Q(0))
                           for j in range(n)) for i in range(n))


def ldl(rows):
    """Symmetric diagonal pivoting with exact Schur complements, including rank loss."""
    a = matrix(rows)
    if a != tuple(zip(*a)):
        raise ValueError("matrix is asymmetric")
    n = len(a)
    r = [list(row) for row in a]
    free = list(range(n))
    order, pivots, columns = [], [], []
    while free:
        i = min(free, key=lambda j: r[j][j])
        witness = [Q(0)] * n
        if r[i][i] < 0:
            witness[i] = Q(1)
        else:
            i = max(free, key=lambda j: r[j][j])
            p = r[i][i]
            if p:
                c = tuple(row[i] / p for row in r)
                order.append(i)
                pivots.append(p)
                columns.append(c)
                for j in free:
                    for k in free:
                        r[j][k] -= p * c[j] * c[k]
                free.remove(i)
                continue
            # All residual diagonals vanish. A nonzero 2x2 block is indefinite.
            pair = next(((j, k) for j, k in combinations(free, 2) if r[j][k]), None)
            if pair is None:
                break
            j, k = pair
            witness[j] = Q(1)
            witness[k] = Q(-1 if r[j][k] > 0 else 1)
        # Undo elimination to make each completed column orthogonal to the witness.
        for j, c in reversed(list(zip(order, columns, strict=True))):
            witness[j] -= dot(c, witness)
        if quadratic(a, witness) >= 0:
            raise ArithmeticError("invalid negative direction")
        return Factor(tuple(order + free), tuple(pivots), tuple(columns), tuple(witness))

    factor = Factor(tuple(order + free), tuple(pivots), tuple(columns))
    if factor.reconstruct() != a:
        raise ArithmeticError("factorization residual")
    return factor


def determinant(rows):
    """Gaussian elimination with row exchanges over Q."""
    a = [list(row) for row in matrix(rows)]
    det = Q(1)
    for i in range(len(a)):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return Q(0)
        if k != i:
            a[i], a[k] = a[k], a[i]
            det = -det
        p = a[i][i]
        det *= p
        for row in a[i + 1:]:
            f = row[i] / p
            if f:
                for j in range(i + 1, len(a)):
                    row[j] -= f * a[i][j]
    return det


def minors(rows):
    """All nonempty minors in increasing row and column order."""
    a = matrix(rows)
    for size in range(1, len(a) + 1):
        indices = tuple(combinations(range(len(a)), size))
        for ii in indices:
            for jj in indices:
                yield ii, jj, determinant([[a[i][j] for j in jj] for i in ii])
