"""Fox arc presentation and constructive integral Smith reduction."""
from math import prod

from .diagram import require
from .seifert import _det

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def fox_matrix(pd, loose):
    """Coalesce each overpass. Add free generators for isolated circles."""
    colors = list(range(2*len(pd)))
    for _, _, b, _, d in pd:
        x, y = sorted((colors[b-1], colors[d-1]))
        colors = [x if i == y else i for i in colors]
    ids = {x: i for i, x in enumerate(sorted(set(colors)))}
    n = len(ids) + loose
    matrix = [[0]*n for _ in range(n)]
    for row, (_, a, b, c, _) in zip(matrix, pd):
        for e, z in ((a, 1), (b, -2), (c, 1)):
            row[ids[colors[e-1]]] += z
    return matrix


def product(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def check_smith(m, diag, u, v):
    n = len(m)
    require(len(diag) == len(u) == len(v) == n and all(len(r) == n for r in u+v),
            "Smith size")
    require(all(i >= 0 for i in diag) and diag[-1] == 0, "Smith signs or free part")
    require(all(y == 0 or (x and y % x == 0) for x, y in zip(diag, diag[1:])),
            "Smith divisibility")
    for factor in (u, v):
        require(abs(_det([row[:] for row in factor])) == 1, "nonunimodular factor")
    s = product(product(u, m), v)
    require(all(x == (diag[i] if i == j else 0)
                for i, row in enumerate(s) for j, x in enumerate(row)), "Smith equation")
    # A one-dimensional free summand contributes the constant color.
    return prod(diag[:-1]), [sum(x % p == 0 for x in diag) for p in PRIMES]


def smith(m):
    n = len(m)
    a = [row[:] for row in m]
    u = [[int(i == j) for i in range(n)] for j in range(n)]
    v = [row[:] for row in u]

    def add(i, j, k, column=False):
        for b in (a, v if column else u):
            for h in range(n):
                if column:
                    b[h][i] += k*b[h][j]
                else:
                    b[i][h] += k*b[j][h]

    for h in range(n):
        while True:
            # Choose a smallest pivot. Euclidean remainders or a divisibility
            # obstruction strictly decrease its magnitude on the next pass.
            pool = range(h, n)
            choice = min(((abs(a[i][j]), i, j) for i in pool for j in pool if a[i][j]),
                         default=None)
            if not choice:
                break
            _, i, j = choice
            for b in (a, u):
                b[i], b[h] = b[h], b[i]
            for row in a+v:
                row[j], row[h] = row[h], row[j]
            if a[h][h] < 0:
                add(h, h, -2)
            k = a[h][h]
            for i in range(h+1, n):
                add(i, h, -(a[i][h]//k))
                add(i, h, -(a[h][i]//k), True)
            if any(a[i][h] or a[h][i] for i in range(h+1, n)):
                continue
            bad = next((i for i in pool if any(a[i][j] % k for j in pool)), None)
            if bad is None:
                break
            add(h, bad, 1)
    return [a[i][i] for i in range(n)], u, v
