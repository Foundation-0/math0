"""Rational linear algebra in grouped (q_1,...,q_n,p_1,...,p_n) order."""

from fractions import Fraction as Q
from math import lcm


def _q(x):
    if isinstance(x, Q):
        return x
    if type(x) is int:
        return Q(x)
    raise TypeError("expected an integer or Fraction")


def matrix(rows):
    """Copy nonempty rectangular rows to immutable exact entries."""
    a = tuple(tuple(map(_q, row)) for row in rows)
    if not a or not a[0] or any(len(row) != len(a[0]) for row in a):
        raise ValueError("expected a nonempty rectangular matrix")
    return a


def _square(rows):
    a = matrix(rows)
    if len(a) != len(a[0]):
        raise ValueError("expected a square matrix")
    return a


def eye(n):
    if type(n) is not int or n < 1:
        raise ValueError("dimension must be a positive integer")
    return diag([1] * n)


def diag(values):
    d = tuple(map(_q, values))
    return matrix(tuple(x if i == j else 0 for j in range(len(d)))
                  for i, x in enumerate(d))


def transpose(a):
    return tuple(zip(*matrix(a)))


def add(a, b):
    a, b = matrix(a), matrix(b)
    if len(a) != len(b) or len(a[0]) != len(b[0]):
        raise ValueError("incompatible matrix sum")
    return tuple(tuple(x + y for x, y in zip(u, v)) for u, v in zip(a, b))


def scale(k, a):
    k = _q(k)
    return tuple(tuple(k * x for x in row) for row in matrix(a))


def _dot(u, v):
    return sum((x * y for x, y in zip(u, v)), Q(0))


def dot(u, v):
    u, v = tuple(map(_q, u)), tuple(map(_q, v))
    if len(u) != len(v):
        raise ValueError("incompatible dot product")
    return _dot(u, v)


def mul(a, b):
    a, bt = matrix(a), transpose(b)
    if len(a[0]) != len(bt[0]):
        raise ValueError("incompatible matrix product")
    return tuple(tuple(_dot(row, col) for col in bt) for row in a)


def matvec(a, x):
    a, x = matrix(a), tuple(map(_q, x))
    if len(a[0]) != len(x):
        raise ValueError("incompatible matrix and vector")
    return tuple(_dot(row, x) for row in a)


def inverse(a):
    """Gauss-Jordan elimination with exact nonzero pivots."""
    a = _square(a)
    n = len(a)
    rows = [list(row + basis) for row, basis in zip(a, eye(n))]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("singular matrix")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        x = rows[j][j]
        rows[j] = [y / x for y in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                k = rows[i][j]
                rows[i] = [y - k * z for y, z in zip(rows[i], rows[j])]
    return tuple(tuple(row[n:]) for row in rows)


def bareiss(a):
    """Clear denominators row by row, then work entirely over the integers."""
    rows = []
    denominator = 1
    for row in _square(a):
        d = lcm(*(x.denominator for x in row))
        denominator *= d
        rows.append([x.numerator * (d // x.denominator) for x in row])

    n, previous, sign = len(rows), 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            return Q(0)
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            sign = -sign
        x = rows[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                minor = rows[i][j] * x - rows[i][k] * rows[k][j]
                rows[i][j], remainder = divmod(minor, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss division")
            rows[i][k] = 0
        previous = x
    return Q(sign * rows[-1][-1], denominator)


def J(n):
    """Canonical antisymmetric form for n conjugate pairs."""
    if type(n) is not int or n < 1:
        raise ValueError("mode count must be a positive integer")
    return matrix(tuple(int(j == i + n) - int(i == j + n) for j in range(2 * n))
                  for i in range(2 * n))


def symplectic(s):
    """Test pullback of the two-form and verify orientation independently."""
    s = _square(s)
    if len(s) % 2:
        return False
    j = J(len(s) // 2)
    return mul(transpose(s), mul(j, s)) == j and bareiss(s) == 1


def omega(u, v):
    """Return u^T J v, also the bracket of linear functions with these gradients."""
    u, v = tuple(u), tuple(v)
    if not len(u) or len(u) != len(v) or len(u) % 2:
        raise ValueError("expected two vectors with the same positive even dimension")
    n = len(u) // 2
    return dot(u[:n], v[n:]) - dot(u[n:], v[:n])


def projection_area_sq(s, mode):
    """Squared area divided by pi^2 for a conjugate-plane image of S(unit ball)."""
    s = _square(s)
    n = len(s) // 2
    if type(mode) is not int or not 0 <= mode < n or not symplectic(s):
        raise ValueError("expected a symplectic map and a valid zero-based mode")
    a, b = s[mode], s[mode + n]
    gram = dot(a, a) * dot(b, b) - dot(a, b) ** 2
    if gram < 1 or omega(a, b) != 1:
        raise ArithmeticError("failed the conjugate-plane bound")
    return gram
