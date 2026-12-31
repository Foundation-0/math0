"""Exact rational secants. Count a loss once for each later endpoint and slope."""
from fractions import Fraction
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def det(a, b, c):
    return sum(a[i]*(b[i-2]*c[i-1]-c[i-2]*b[i-1]) for i in range(3))


def check(filename):
    pts = [tuple(map(Fraction, row.split())) for row in Path(filename).read_text().splitlines()]
    n = len(pts)
    if not n or len(set(pts)) != n or any(len(p) != 3 for p in pts):
        return 2
    losses = Counter()
    for i, p in enumerate(pts):
        slopes = set()
        for q in pts[:i]:
            v = sub(p, q)
            scale = next(x for x in v if x)
            slopes.add(tuple(x / scale for x in v))
        losses.update(slopes)
    hist = Counter(n-v for v in losses.values())
    odd = sum(v for k, v in hist.items() if k % 2)
    spans = int(any(det(*vs) for vs in combinations([sub(p, pts[0]) for p in pts[1:]], 3)))
    print(f"n={n} spans={spans} directions={len(losses)} odd={odd}",
          *(f"{k}x{v}" for k, v in sorted(hist.items())))
    return int(not spans or odd != 0 or n % 2 != 0)


if __name__ == "__main__":
    sys.exit(check(sys.argv[1]))
