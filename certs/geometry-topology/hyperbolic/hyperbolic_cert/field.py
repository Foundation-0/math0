"""Real multiquadratic fields in the embedding with positive square roots."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod


def _rational(value):
    if type(value) not in (int, Fraction):
        raise TypeError("exact rational required")
    return Fraction(value)


class Field:
    """Tuples in mask order. Field(2,5) uses 1, sqrt(2), sqrt(5), sqrt(10)."""

    def __init__(self, *radicands):
        if len(radicands) > 3:
            raise ValueError("at most three generators")
        for d in radicands:
            if type(d) is not int or d < 2:
                raise ValueError("invalid radicand")
        self.basis = tuple(prod(d for i, d in enumerate(radicands) if mask >> i & 1)
                           for mask in range(1 << len(radicands)))
        if any(isqrt(d)**2 == d for d in self.basis[1:]):
            raise ValueError("dependent square classes")
        self.zero = self.element()
        self.one = self.element(1)

    def element(self, *coefficients):
        if len(coefficients) > len(self.basis):
            raise ValueError("too many coefficients")
        return tuple(map(_rational, coefficients)) + (Fraction(0),) * (
            len(self.basis) - len(coefficients))

    def _require(self, a):
        if (type(a) is not tuple or len(a) != len(self.basis)
                or any(type(x) not in (int, Fraction) for x in a)):
            raise ValueError("expected rational basis coordinates")
        return a

    def add(self, a, b):
        return self._add(self._require(a), self._require(b))

    def sub(self, a, b):
        return self._sub(self._require(a), self._require(b))

    def mul(self, a, b):
        return self._mul(self._require(a), self._require(b))

    def inverse(self, a):
        return self._inverse(self._require(a))

    def sign(self, a):
        return self._sign(self._require(a))

    @lru_cache(4096)
    def _add(self, a, b):
        return tuple(x+y for x, y in zip(a, b, strict=True))

    @lru_cache(4096)
    def _sub(self, a, b):
        return tuple(x-y for x, y in zip(a, b, strict=True))

    @lru_cache(4096)
    def _mul(self, a, b):
        result = [Fraction(0)] * len(a)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        result[i ^ j] += self.basis[i & j] * x * y
        return tuple(result)

    @lru_cache(2048)
    def _inverse(self, a):
        if len(a) == 1:
            return (Fraction(1, a[0]),)
        m = len(a) // 2
        conjugate = a[:m] + tuple(-x for x in a[m:])
        norm = self._mul(a, conjugate)[:m]
        return self._mul(self._inverse(norm) + self.zero[:m], conjugate)

    @lru_cache(2048)
    def _sign(self, a):
        if len(a) == 1:
            return (a[0] > 0) - (a[0] < 0)
        m = len(a) // 2
        u, v = a[:m], a[m:]
        x, y = self._sign(u), self._sign(v)
        if not x or not y or x == y:
            return x or y
        # Compare magnitudes in the proper subfield, preserving the embedding.
        delta = self._sub(self._mul(u, u),
                         tuple(self.basis[m]*z for z in self._mul(v, v)))
        return x * self._sign(delta)


K = Field(2, 3, 5)
COS = {
    1: K.one,
    2: K.zero,
    3: K.element(Fraction(-1, 2)),
    4: K.element(0, Fraction(-1, 2)),
    5: K.element(Fraction(-1, 4), 0, 0, 0, Fraction(-1, 4)),
    6: K.element(0, 0, Fraction(-1, 2)),
    0: K.element(-1),
}


def gram(labels):
    """Gram matrix of a symmetric array of orders, with 0 for infinity."""
    n = len(labels)
    if not n or any(len(row) != n for row in labels):
        raise ValueError("square diagram required")
    for i, row in enumerate(labels):
        for j, t in enumerate(row):
            if (type(t) is not int or t not in COS or (i == j) != (t == 1)
                    or t != labels[j][i]):
                raise ValueError("invalid Coxeter diagram")
    return tuple(tuple(COS[t] for t in row) for row in labels)


def inertia(matrix, field=K):
    """Return (positive, negative, null) by exact symmetric LDL^T congruences."""
    n = len(matrix)
    if any(len(row) != n for row in matrix):
        raise ValueError("square matrix required")
    for i, row in enumerate(matrix):
        for j, entry in enumerate(row):
            if (type(entry) is not tuple or len(entry) != len(field.basis)
                    or any(type(x) not in (int, Fraction) for x in entry)
                    or entry != matrix[j][i]):
                raise ValueError("invalid symmetric field matrix")
    a = [list(row) for row in matrix]
    counts = [0, 0, 0]
    z, add, sub, mul = field.zero, field._add, field._sub, field._mul
    for i in range(n):
        if a[i][i] == z:
            # If row i is nonzero, replace e_i by e_i + k*e_j.
            j = next((j for j in range(i+1, n) if a[i][j] != z), None)
            if j is None:
                counts[2] += 1
                continue
            old = a[i][j]
            k = field.one if add(add(old, old), a[j][j]) != z else field.element(-1)
            for h in range(i+1, n):
                a[i][h] = a[h][i] = add(a[i][h], mul(k, a[j][h]))
            a[i][i] = add(mul(k, add(old, old)), a[j][j])
        counts[field._sign(a[i][i]) < 0] += 1
        inv = field._inverse(a[i][i])
        support = [j for j in range(i+1, n) if a[i][j] != z]
        for j in support:
            factor = mul(inv, a[i][j])
            for h in support:
                if h <= j:
                    a[j][h] = a[h][j] = sub(a[j][h], mul(factor, a[i][h]))
    return tuple(counts)
