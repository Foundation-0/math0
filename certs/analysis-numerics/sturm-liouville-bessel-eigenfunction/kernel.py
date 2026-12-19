"""Recover the eigenvector polynomials from powers of W^{-1} L."""

from fractions import Fraction as Q

from spectral import FAMILIES, chain


def _pencil(family, n):
    p, q, w, ends = chain(family, n)
    a = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        a[i][i] = p[i] + q[i] + p[i + 1]
        if i:
            a[i][i - 1] = a[i - 1][i] = -p[i]
    a[0][0] -= p[0] * ends[0]
    a[-1][-1] -= p[-1] * ends[1]
    return a, w


def _dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True) if x and y)


def _recover(a, w):
    """Solve U_i(B) W^{-1} e_1 = W^{-1} e_i by triangular substitution."""
    n = len(w)
    v = [Q(1) / w[0]] + [Q(0)] * (n - 1)
    powers = [v]
    for _ in range(1, n):
        v = [_dot(row, v) / wi for row, wi in zip(a, w, strict=True)]
        powers.append(v)
    u = []
    for i in range(n):
        coeffs = [Q(0)] * (i + 1)
        for j in range(i, -1, -1):
            rhs = Q(j == i) / w[i]
            rhs -= sum(coeffs[k] * powers[k][j] for k in range(j + 1, i + 1))
            coeffs[j] = rhs / powers[j][j]
        u.append(coeffs)
    return u


def records():
    for family in FAMILIES:
        for n in range(1, 13):
            u = _recover(*_pencil(family, n))
            yield dict(kind="krylov", family=family, n=n,
                       U=[list(map(str, row)) for row in u])


def verify(row):
    """Verify (L-xW)U=e_n T and the entire bivariate kernel identity."""
    n = row["n"]
    a, w = _pencil(row["family"], n)
    u = [list(map(Q, vector)) for vector in row["U"]]
    if (len(u) != n or u[0] != [1] or
            any(len(v) != i + 1 or not v[-1] for i, v in enumerate(u))):
        raise ValueError("invalid eigenvector polynomial normalization or degree")

    # c[j] is the vector coefficient of x^j. Append an explicit zero for x^n.
    c = [[v[j] if j < len(v) else 0 for v in u] for j in range(n + 1)]
    t = []
    for j, column in enumerate(c):
        residual = [_dot(a[i], column) - w[i] * c[j - 1][i] for i in range(n)]
        if any(residual[:-1]):
            raise ValueError("eigenvector polynomial residual")
        t.append(residual[-1])
    if not t[-1]:
        raise ValueError("characteristic degree dropped")

    # Zero padding lets index -1 denote a missing coefficient in either variable.
    gram = [[sum(w[k] * v[k] * z[k] for k in range(n) if v[k] and z[k])
             for z in c] for v in c]
    for i in range(n + 1):
        for j in range(n + 1):
            lhs = gram[i - 1][j] - gram[i][j - 1]
            rhs = c[i][-1] * t[j] - t[i] * c[j][-1]
            if lhs != rhs:
                raise ValueError("Christoffel-Darboux coefficient mismatch")


def mutations():
    row = list(records())[-1]
    for i in range(row["n"]):
        row["U"][i][0] = str(Q(row["U"][i][0]) + 1)
        try:
            verify(row)
        except ValueError:
            row["U"][i][0] = str(Q(row["U"][i][0]) - 1)
        else:
            raise ValueError("undetected polynomial corruption")
    return row["n"]
