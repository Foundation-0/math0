"""Enumerate planar caps stable under a vertical reflection."""

import sys
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

job = run_path(str(Path(__file__).with_name("jobs.py")))["job"]


def symmetric(w, h, k):
    pairs = list(product(range(-w, 0, 2), range(h + 1)))
    for a in range(0, 1 if w % 2 else min(k, h + 1) + 1):
        if (k - a) % 2:
            continue
        for xs in combinations(pairs, (k - a) // 2):
            if not xs or xs[0][0] != -w:
                continue
            for ys in combinations(range(h + 1), a):
                A = xs + tuple((-x, y) for x, y in xs) + tuple((0, y) for y in ys)
                if min(y for x, y in A) or max(y for x, y in A) != h:
                    continue
                if sorted((x, h - y) for x, y in A) < sorted(A):
                    continue
                yield [(x, 2 * y) for x, y in A]


if __name__ == "__main__":
    k, m, q = map(int, sys.argv[1:])
    for w in range(1, q + 1):
        for h in range(1, q - w + 1):
            for i, A in enumerate(symmetric(w, h, k)):
                job(f"R{k}_{w}_{h}_{i}_{m}", A, m, lim=32)
