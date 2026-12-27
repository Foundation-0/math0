"""Exact check by all two-row minors. No imports from the search or second verifier."""

import json
import re
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def points(seed, d):
    a, b = seed["A"], seed["B"]
    require(all(len(p) == 2 and all(type(c) is int for c in p) for p in a + b), 'all(len(p) == 2 and all(type(c) is int for c in p) for p in a + b)')
    return [tuple(p + [0] * (d - 2)) for p in b] + [
        tuple(p + [s * int(j == i) for j in range(d - 2)])
        for p in a
        for i in range(d - 2)
        for s in (-1, 1)
    ]


def verify(X):
    n, d = len(X), len(X[0])
    require(n % 2 == 0 and len(set(X)) == n, 'n % 2 == 0 and len(set(X)) == n')
    # Fraction-free elimination for affine rank
    M = [[y - x for x, y in zip(X[0], q)] for q in X[1:]]
    for j in range(d):
        p = next(row for row in M if row[j])
        M = [[p[j] * a - b * row[j] for a, b in zip(row, p)] for row in M]
    dirs = Counter()
    for x, y in combinations(sorted(X), 2):
        delta = [a - b for a, b in zip(y, x)]
        g = gcd(*delta)
        require(g > 0, 'g > 0')
        dirs[tuple(t // g for t in delta)] += 1
    hist = Counter()
    indices = list(combinations(range(d), 2))
    for u, pairs in dirs.items():
        M = Counter(tuple(u[i] * x[j] - u[j] * x[i] for i, j in indices) for x in X)
        require(sum(m * (m - 1) // 2 for m in M.values()) == pairs, 'sum(m * (m - 1) // 2 for m in M.values()) == pairs')
        require(len(M) % 2 == 0, (u, len(M)))
        hist[len(M)] += 1
    return dict(sorted(hist.items()))


def main():
    root = Path(__file__).resolve().parent
    seeds = json.loads((root / "seeds.json").read_text())
    lean = (
        (root / "LineEven34.lean")
        .read_text()
        .split("def data : List P :=")[1]
        .split("def delta")[0]
    )
    triples = [
        tuple(map(int, x)) for x in re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)", lean)
    ]
    require(len(triples) == 34 and sorted(triples) == sorted(
        (x, y, z + 1) for x, y, z in points(seeds["new"], 3)
    ), 'len(triples) == 34 and sorted(triples) == sorted( (x, y, z + 1) for x, y, z in points(seeds["new"], 3) )')
    for key, s in seeds.items():
        for d in (3, 4, 5, 6):
            X = points(s, d)
            require(len(X) == (16 * d - 14 if key == "new" else 8 * d + 14), 'len(X) == (16 * d - 14 if key == "new" else 8 * d + 14)')
            h = verify(X)
            if key == "new" and d == 3:
                require(h == {
                    10: 1,
                    16: 1,
                    20: 1,
                    22: 2,
                    24: 2,
                    26: 2,
                    28: 6,
                    30: 46,
                    32: 84,
                }, 'h == { 10: 1, 16: 1, 20: 1, 22: 2, 24: 2, 26: 2, 28: 6, 30: 46, 32: 84, }')
                require(len({p[2] for p in X}) == 3, 'len({p[2] for p in X}) == 3')
            print(
                key, "dimension", d, "points", len(X), "directions", sum(h.values()), h
            )


if __name__ == "__main__":
    main()
