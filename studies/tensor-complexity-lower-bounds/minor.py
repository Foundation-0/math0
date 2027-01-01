"""Exact sparse elimination. Row dictionaries use zero-based indices."""

from fractions import Fraction
from math import isqrt
from itertools import combinations
from functools import cache


def require(c, reason):
    if not c:
        raise ValueError(reason)


def add(row, j, z):
    v = row.get(j, 0) + z
    if v:
        row[j] = v
    else:
        row.pop(j, None)


@cache
def wedge(d, k):
    last = {s: i for i, s in enumerate(combinations(range(d), k + 1))}
    return tuple(
        tuple(
            (last[tuple(sorted(s + (a,)))], j, (-1) ** sum(b < a for b in s))
            for j, s in enumerate(combinations(range(d), k))
            if a not in s
        )
        for a in range(d)
    )


def flatten(tensor, operators, rows, outdim):
    """Tensor entries (a,b,c,value), maps operators[a] are triples (i,j,z)."""
    M = [{} for _ in range((1 + max(i for op in operators for i, j, z in op)) * outdim)]
    for a, b, c, v in tensor:
        for i, j, z in operators[a]:
            add(M[i * outdim + c], j * rows + b, v * z)
    return M


def profile(A, p):
    """Independent rows and pivot columns selecting a nonsingular minor."""
    basis = {}
    rr = []
    for i, row in enumerate(A):
        x = {j: a % p for j, a in row.items() if a % p}
        while x:
            j = min(x)
            if j not in basis:
                u = pow(x[j], -1, p)
                basis[j] = {k: v * u % p for k, v in x.items()}
                rr.append(i)
                break
            f = x[j]
            for k, v in basis[j].items():
                a = (x.get(k, 0) - v * f) % p
                if a:
                    x[k] = a
                else:
                    x.pop(k, None)
    return rr, list(basis)


def submatrix(A, r, c):
    pos = {j: k for k, j in enumerate(c)}
    return [{pos[j]: x for j, x in A[i].items() if j in pos} for i in r]


def inverse(A, p):
    n = len(A)
    M = [dict(r) for r in A]
    for i, row in enumerate(M):
        row[n + i] = 1
    det = 1
    for j in range(n):
        t = next(
            (i for i in range(j, n) if (M[i].get(j, 0) % p if p else M[i].get(j, 0))),
            None,
        )
        require(t is not None, "singular minor")
        if j != t:
            M[t], M[j] = M[j], M[t]
            det = -det
        z = M[j][j]
        det = det * z % p if p else det * z
        f = pow(z, -1, p) if p else Fraction(1, z)
        pivot = M[j] = {
            k: (v * f % p if p else v * f) for k, v in M[j].items() if k > j
        }
        for i, row in enumerate(M):
            if i == j:
                continue
            a = row.pop(j, 0)
            if a:
                for k, v in pivot.items():
                    x = row.get(k, 0) - a * v
                    if p:
                        x %= p
                    if x:
                        row[k] = x
                    else:
                        row.pop(k, None)
    return det, [{k - n: x for k, x in row.items() if x} for row in M]


def identity(A, B, p):
    for i, row in enumerate(A):
        out = {i: -1}
        for j, x in row.items():
            for k, y in B[j].items():
                add(out, k, x * y)
        require(
            all(z % p == 0 for z in out.values()) if p else not out, "inverse identity"
        )


def mm(u, v, removed=()):
    return [
        (i - j + v - 1, j, i, 1)
        for i in range(u)
        for j in range(v)
        if i >= len(removed) or j >= removed[i]
    ]


def shapes(u, v, h):
    if h == 0:
        yield ()
    elif u:
        for t in range(1, min(v, h) + 1):
            for s in shapes(u - 1, t, h - t):
                yield (t,) + s


def rational(v):
    return int(v) if int(v) == v else str(v)


def sparse(M):
    return [[[k, rational(v)] for k, v in sorted(row.items()) if v] for row in M]


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def witness(A, p=101):
    require(not p or prime(p), "nonprime")
    rows, cols = profile(A, p or 101)
    M = submatrix(A, rows, cols)
    det, N = inverse(M, p)
    require(det != 0, "zero determinant")
    identity(M, N, p)
    return dict(
        p=p,
        size=len(rows),
        rows=rows,
        cols=cols,
        det=rational(det),
        M=sparse(M),
        N=sparse(N),
    )
