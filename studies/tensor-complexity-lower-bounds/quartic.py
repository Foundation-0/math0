"""Smoothness certificate for the order-four quotient determinant."""

from minor import inverse, flatten, wedge, identity
from itertools import product, combinations_with_replacement
from random import Random


def rank_terms(n, r, seed):
    rng = Random(seed)
    return [
        [[rng.randrange(-2, 3) for _ in range(n)] for _ in range(3)] for _ in range(r)
    ]


def expand(n, terms):
    return [
        (i, j, k, s)
        for i, j, k in product(range(n), repeat=3)
        if (s := sum(a[i] * b[j] * c[k] for a, b, c in terms))
    ]


def dot(m, t):
    z = 1
    for i in m:
        z *= t[i]
    return z


def det(A, p):
    # determinant via sparse elimination
    M = [{j: v % p for j, v in row.items() if v % p} for row in A]
    d = 1
    for j in range(len(A)):
        i = next((i for i in range(j, len(A)) if j in M[i]), None)
        if i is None:
            return 0
        if i != j:
            M[i], M[j] = M[j], M[i]
            d = -d
        d = d * M[j][j] % p
        u = pow(M[j][j], -1, p)
        for i in range(j + 1, len(A)):
            f = M[i].get(j, 0) * u % p
            if f:
                for k, w in M[j].items():
                    x = (M[i].get(k, 0) - w * f) % p
                    if x:
                        M[i][k] = x
                    else:
                        M[i].pop(k, None)
    return d


def quartic(T, p):
    mons = list(combinations_with_replacement(range(4), 4))
    pts = [tuple(m.count(i) for i in range(3)) + (1,) for m in mons]
    V = [{j: dot(m, t) for j, m in enumerate(mons) if dot(m, t)} for t in pts]
    _, W = inverse(V, p)
    identity(V, W, p)
    vals = []
    for t in pts:
        F = flatten(
            [
                (a, j, k, x)
                for i, j, k, v in T
                for a in range(3)
                if (x := v * ((i == a) - t[a] * (i == 3)))
            ],
            wedge(3, 1),
            4,
            4,
        )
        vals.append(det(F, p))
    coeff = [sum(v * vals[j] for j, v in row.items()) % p for row in W]
    return dict(zip(mons, coeff))


def partials(Q, d=9):
    mons = {m: i for i, m in enumerate(combinations_with_replacement(range(4), d))}
    A = []
    for k in range(4):
        for x in combinations_with_replacement(range(4), d - 3):
            row = {}
            for m, c in Q.items():
                if k in m and c:
                    y = list(m)
                    y.remove(k)
                    row[mons[tuple(sorted(y + list(x)))]] = m.count(k) * c
            A.append(row)
    return A
