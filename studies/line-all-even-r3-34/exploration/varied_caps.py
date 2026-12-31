import sys
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

job = run_path(str(Path(__file__).with_name("jobs.py")))["job"]

if __name__ == "__main__":
    w, h, m, lo, hi = map(int, sys.argv[1:])
    space = list(product(range(0, w * 2 + 1, 2), range(0, h * 2 + 1, 2)))
    c = 0
    for s in range(lo, hi + 1):
        for l in range(1, s // 2 + 1):
            for A in combinations(space, l):
                if min(p[0] for p in A) or min(p[1] for p in A):
                    continue
                if A > tuple(sorted((max(x for x, y in A) - x, y) for x, y in A)):
                    continue
                for C in combinations(space, s - l):
                    if min(p[0] for p in C) or min(p[1] for p in C):
                        continue
                    if l * 2 == s and A >= C:
                        continue
                    if (
                        max(x for x, y in A + C) != 2 * w
                        or max(y for x, y in A + C) != 2 * h
                    ):
                        continue
                    c += 1
                    job(f"v{w}_{h}_{s}_{c}", A, m, C, lim=32)
