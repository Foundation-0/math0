"""Bound the span of possible middle-factor basis rows by binary rank."""

from pathlib import Path
import runpy
import json
from itertools import product
from math import gcd

helpers = runpy.run_path(str(Path(__file__).with_name("columns.py")))
dot = helpers["dot"]
feasible = helpers["feasible"]
binary_rank = helpers["binary_rank"]
d = json.loads(Path("schemes/z277_shear.json").read_text())
n = 7
vs = [[v[i : i + n] for i in range(0, n * n, n)] for v in d["V"]]
X = []
Y = []
for a in vs:
    i, j = next((i, j) for i, j in product(range(n), repeat=2) if a[i][j])
    if all(
        a[i][j] * a[k][l] == a[k][j] * a[i][l] for k, l in product(range(n), repeat=2)
    ):
        c = [r[j] for r in a]
        X.append(tuple(x // gcd(*c) for x in c))
        Y.append(tuple(x // gcd(*a[i]) for x in a[i]))
h = feasible(X, n)
c = feasible(Y, n)
hist = {}
survivors = []
for x in h:
    tests = [tuple(dot(x, col) for col in zip(*v)) for v in vs]
    neighbors = [y for y in c if all(abs(dot(t, y)) <= 1 for t in tests)]
    rank = binary_rank(neighbors)
    hist[rank] = hist.get(rank, 0) + 1
    if rank == 7:
        survivors.append(x)
print(
    json.dumps(
        dict(
            rank_one=len(X),
            rows=len(h),
            columns=len(c),
            hist=hist,
            survivors=survivors,
            span=binary_rank(survivors),
        )
    )
)
