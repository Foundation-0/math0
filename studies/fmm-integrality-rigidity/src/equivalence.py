"""Recover projective conjugacies from cyclic products, then check every factor."""

from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
import json


def read(name):
    obj = json.loads(Path("schemes", name + ".json").read_text())
    return [tuple(list(map(F, v)) for v in term) for term in zip(*map(obj.get, "UVW"))]


def mm(a, b):
    return [
        sum(a[4 * i + k] * b[k * 4 + j] for k in range(4))
        for i, j in product(range(4), repeat=2)
    ]


def cyclic(t, k):
    a, b, c = t[k:] + t[:k]
    return mm(mm(a, b), c)


def conjugacy(x, y, k):
    basis = {}
    for t, u in zip(x, y):
        a, b = cyclic(t, k), cyclic(u, k)
        for i, j in product(range(4), repeat=2):
            r = [F(0)] * 16
            for h in range(4):
                r[4 * i + h] += a[h * 4 + j]
                r[4 * h + j] -= b[i * 4 + h]
            for p, row in basis.items():
                r = [v - r[p] * w for v, w in zip(r, row)]
            if any(r):
                p = next(i for i, v in enumerate(r) if v)
                basis[p] = [v / r[p] for v in r]
    if len(basis) != 15:
        raise ValueError("unexpected solution dimension")
    (free,) = set(range(16)) - basis.keys()
    sol = [F(i == free) for i in range(16)]
    for p, row in reversed(basis.items()):
        sol[p] = -sum(v * w for v, w in zip(row, sol))
    den = lcm(*(v.denominator for v in sol))
    return [int(v * den) for v in sol]


def compare():
    x, y = read("q444"), read("q444b")
    g = [conjugacy(x, y, k) for k in range(3)]
    ratios = []
    for t, u in zip(x, y):
        scale = 1
        row = []
        for k in range(3):
            left = mm(g[k], t[k])
            right = mm(u[k], g[(k + 1) % 3])
            index = next(j for j, v in enumerate(right) if v)
            c = left[index] / right[index]
            if left != [v * c for v in right]:
                raise ValueError("factor mismatch")
            scale *= c
            row.append(str(c))
        if scale != 1:
            raise ValueError("term mismatch")
        ratios.append(row)
    return dict(bases=g, ratios=ratios)


if __name__ == "__main__":
    print(json.dumps(compare()))
