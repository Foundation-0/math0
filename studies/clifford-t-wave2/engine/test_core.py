"""Small deterministic regression tests. Independent verification is separate."""

from itertools import combinations, product
from math import ceil
from random import Random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import optimize, lempel, partition, prepare, stats


def check(value):
    if not value:
        raise ValueError("self-test failed")


def moments(data, d):
    rows = [sum(((x >> j) & 1) << k for k, x in enumerate(data)) for j in range(d)]
    return tuple((x & y & z).bit_count() % 2 for x in rows for y in rows for z in rows)


def rank(data):
    # Cardinality of the actual span, for small tests.
    span = {0}
    for p in data:
        span |= {x ^ p for x in span}
    return len(span).bit_length() - 1


def main():
    rng = Random(671)
    cases = 0
    for n in range(2, 15):
        for _ in range(12):
            a = [0] * n
            for i, j in combinations(range(n), 2):
                if rng.getrandbits(1):
                    a[i] |= 1 << j
                    a[j] |= 1 << i
            f = lempel(a)
            for i, j in product(range(n), repeat=2):
                check(sum((v >> i) & (v >> j) & 1 for v in f) % 2 == a[i] >> j & 1)
            check(len(f) == (rank(a) + 1 if any(a) else 0))
            cases += 1
    for d, m in [(5, 12), (6, 19), (8, 60), (10, 215), (12, 330), (12, 562)]:
        for seed in range(4):
            labels = rng.sample(range(1, 1 << d), m)
            new = optimize(labels, 120, seed * 2 + 11)
            check(len(new) <= m and moments(new, d) == moments(labels, d))
    for n in range(3, 8):
        for i in range(15):
            data = rng.sample(range(1, 1 << n), min(10, 2**n - 1))
            parts = partition(data, i)
            want = max(
                ceil(len(s) / rank(s))
                for k in range(1, len(data) + 1)
                for s in combinations(data, k)
            )
            check(want == len(parts) and all(rank(p) == len(p) for p in parts))
    for n in [7, 48, 96, 192, 384, 768]:
        data = [rng.getrandbits(n) or 1 for i in range(n - 12 if n > 12 else n - 2)]
        for layer in partition(data, 3):
            pins, net = prepare(layer, n)
            rows = [1 << i for i in range(n)]
            for op, a, b in net:
                check(op == "CNOT" and a != b)
                rows[b] ^= rows[a]
            check([rows[i] for i in pins] == layer)
    print(
        f"PASS {cases} Gram factorizations, 24 full signature checks, 75 exhaustive matroid bounds, 6 network widths"
    )
    print("trials, TODD reductions, neutral TODD moves, RM moves", *stats)


if __name__ == "__main__":
    main()
