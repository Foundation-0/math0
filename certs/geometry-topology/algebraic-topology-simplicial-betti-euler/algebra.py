"""Verification primitives. No reduction code is shared with the Smith producer."""

from fractions import Fraction


def require(valid, reason):
    if not valid:
        raise ValueError(reason)


def product(a, b):
    # Empty outer dimensions give the corresponding empty rows or matrix.
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def determinant(matrix):
    """Bareiss elimination, with row pivoting and checked exact divisions."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign = previous = 1
    for k in range(n - 1):
        if not a[k][k]:
            pivot = next((i for i in range(k+1, n) if a[i][k]), None)
            if pivot is None:
                return 0
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        pivot = a[k][k]
        for row in a[k+1:]:
            if not row[k] and pivot == previous:
                continue
            for j in range(k+1, n):
                row[j], rem = divmod(pivot * row[j] - row[k] * a[k][j], previous)
                require(rem == 0, "inexact determinant step")
        previous = pivot
    return sign * a[-1][-1] if n else 1


def field_rank(matrix, p):
    """Independent row elimination over Q (p=0), F_2 or F_3."""
    basis = {}
    for row in matrix:
        v = [x % p for x in row] if p else list(map(Fraction, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                scale = pow(v[j], -1, p) if p else Fraction(1, v[j])
                basis[j] = [(x * scale) % p if p else x * scale for x in v]
                break
            factor = v[j]
            for i in range(j, len(v)):
                v[i] -= factor * basis[j][i]
                if p:
                    v[i] %= p
    return len(basis)


def check_matrix(a, m, n):
    require(isinstance(a, list) and len(a) == m and
            all(isinstance(row, list) and len(row) == n and
                all(type(x) is int for x in row) for row in a), "matrix dimensions or type")


def check_smith(cert, m, n):
    require(cert.keys() == {"left", "boundary", "right", "diagonal"}, "Smith fields")
    u, a, v, diag = (cert[k] for k in ("left", "boundary", "right", "diagonal"))
    check_matrix(a, m, n)
    check_matrix(u, m, m)
    check_matrix(v, n, n)
    require(isinstance(diag, list) and len(diag) <= min(m, n)
            and all(type(x) is int and x > 0 for x in diag), "Smith diagonal")
    require(all(y % x == 0 for x, y in zip(diag, diag[1:])), "divisibility")
    require(abs(determinant(u)) == abs(determinant(v)) == 1, "unimodularity")
    d = [[diag[i] if i == j and i < len(diag) else 0 for j in range(n)] for i in range(m)]
    require(product(product(u, a), v) == d, "Smith product")
    return diag


def check_cycle(witness, degree, j, lower, cert):
    """A filling gives the upper bound on the order, a dual class the lower."""
    require(witness.keys() == {"degree", "order", "cycle", "filling", "functional"},
            "torsion fields")
    q, a = cert["diagonal"][j], cert["boundary"]
    z, w, dual = (witness[key] for key in ("cycle", "filling", "functional"))
    require(witness["order"] == q > 1 and witness["degree"] == degree, "torsion label")
    require(len(z) == len(a) and w == [row[j] for row in cert["right"]]
            and dual == cert["left"][j], "cycle dimensions or basis")
    require(all(sum(x*y for x, y in zip(row, z)) == 0 for row in lower), "noncycle")
    require([sum(x*y for x, y in zip(row, w)) for row in a] == [q*x for x in z],
            "incorrect filling")
    require(sum(x*y for x, y in zip(dual, z)) == 1, "dual evaluation")
    require(all(x % q == 0 for x in product([dual], a)[0]), "dual on boundaries")


def check_chain(lower, upper):
    require(all(x == 0 for row in product(lower, upper) for x in row), "chain identity")
