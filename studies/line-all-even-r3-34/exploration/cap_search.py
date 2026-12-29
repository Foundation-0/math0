import sys
from itertools import combinations, product
from math import gcd
from pathlib import Path
from runpy import run_path

job = run_path(str(Path(__file__).with_name("jobs.py")))["job"]


def reps(k, w, h):
    for A in combinations(product(range(w + 1), range(h + 1)), k):
        if min(x for x, y in A) or min(y for x, y in A):
            continue
        if max(x for x, y in A) != w or max(y for x, y in A) != h:
            continue
        R = tuple(sorted((w - x, y) for x, y in A))
        if A > R or A > tuple(sorted((x, h - y) for x, y in A)):
            continue
        if w == h and A > tuple(sorted((y, x) for x, y in A)):
            continue
        if h > 0:
            a, b = A[0]
            if (
                gcd(
                    *[
                        (u - a) * (y - b) - (v - b) * (x - a)
                        for (u, v), (x, y) in combinations(A[1:], 2)
                    ]
                )
                != 1
            ):
                continue
        yield [(2 * x, 2 * y) for x, y in A]


if __name__ == "__main__":
    k, m, M = map(int, sys.argv[1:])
    for w in range(1, M + 1):
        for h in range(1, min(w, M + 1 - w) + 1):
            for i, A in enumerate(reps(k, w, h)):
                job(f"{k}_{w}_{h}_{i}_{m}", A, m)
