"""Second closure check using all ordered shapes and independent indexing."""

import csv
from itertools import product, permutations
from pathlib import Path
from math import prod

R = Path(__file__).resolve().parent / "results"


def solve(raw):
    shapes = sorted(product(range(1, 33), repeat=3), key=prod)
    d = {s: raw.get(s, prod(s)) for s in shapes}
    divs = {
        n: [(d, n // d) for d in range(1, n + 1) if n % d == 0] for n in range(1, 33)
    }
    while True:
        changed = 0
        for i, j, k in shapes:
            old = val = d[i, j, k]
            for a in range(1, i):
                val = min(val, d[a, j, k] + d[i - a, j, k])
            for a in range(1, j):
                val = min(val, d[i, a, k] + d[i, j - a, k])
            for a in range(1, k):
                val = min(val, d[i, j, a] + d[i, j, k - a])
            for (a, x), (b, y), (c, z) in product(divs[i], divs[j], divs[k]):
                val = min(val, d[a, b, c] * d[x, y, z])
            if old != val:
                changed += 1
                d[i, j, k] = val
        for i, j, k in reversed(shapes):
            val = min(
                d[i, j, k],
                d.get((i + 1, j, k), 10**6),
                d.get((i, j + 1, k), 10**6),
                d.get((i, j, k + 1), 10**6),
            )
            if d[i, j, k] > val:
                changed += 1
                d[i, j, k] = val
        if changed == 0:
            return d


def main():
    with (R / "baseline.csv").open() as f:
        old = list(csv.DictReader(f))
    with (R / "scorecard.csv").open() as f:
        points = list(csv.DictReader(f))
    for field in ("F2", "Z", "T", "Q"):
        raw = {}
        expected = {}
        for r in old:
            for t in permutations(map(int, r["format"].split("x"))):
                raw[t] = int(r["raw_" + field])
                expected[t] = int(r[field])
        if len(raw) != 31**3:
            raise ValueError("coverage")
        closed = solve(raw)
        if any(closed[t] != v for t, v in expected.items()):
            raise ValueError("closure error")
        wins = 0
        for r in points:
            if r["field"] != field:
                continue
            for t in permutations(map(int, r["format"].split("x"))):
                if not int(r["rank"]) < closed[t] == int(r["previous_closed"]):
                    raise ValueError(("rank", t))
                wins += 1
        print(
            "PASS",
            field,
            "ordered shapes",
            len(closed),
            "strict comparisons including permutations",
            wins,
        )


if __name__ == "__main__":
    main()
