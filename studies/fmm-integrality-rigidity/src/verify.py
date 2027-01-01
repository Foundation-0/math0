"""Stand-alone Brent checker. Every factor is row-major, including W (p by n)."""

import hashlib
import itertools
import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def coefficient(v, ring):
    if ring == "Q":
        require(type(v) in (int, str), "inexact rational")
        return Fraction(v)
    require(type(v) is int, "expected integer")
    if ring == "ZT":
        require(-1 <= v <= 1, "outside ternary range")
    if ring == "F2":
        require(v in (0, 1), "outside binary range")
    return v


def check(obj):
    n, m, p = obj["shape"]
    rank, ring = obj["rank"], obj["ring"]
    require(all(type(v) is int and v > 0 for v in (n, m, p, rank)), "bad dimensions")
    require(ring in ("ZT", "Z", "Q", "F2"), "unknown domain")
    factors = []
    scale = 1
    for name, width in zip("UVW", (n * m, m * p, p * n)):
        rows = obj[name]
        require(type(rows) is list and len(rows) == rank, "wrong rank")
        require(
            all(type(row) is list and len(row) == width for row in rows), "wrong width"
        )
        rows = [[coefficient(x, ring) for x in row] for row in rows]
        require(all(any(row) for row in rows), "zero term")
        d = math.lcm(*(x.denominator for row in rows for x in row))
        scale *= d
        factors.append(
            [[x.numerator * (d // x.denominator) for x in row] for row in rows]
        )

    def equal(a, b):
        return (a - b) % 2 == 0 if ring == "F2" else a == b

    terms = list(zip(*factors))
    sums = [0] * (n * m * m * p * p * n)
    for u, v, w in terms:
        for a, b, c in itertools.product(
            *([i for i, x in enumerate(row) if x] for row in (u, v, w))
        ):
            sums[(a * m * p + b) * p * n + c] += u[a] * v[b] * w[c]
    for index, value in enumerate(sums):
        ab, c = divmod(index, p * n)
        a, b = divmod(ab, m * p)
        i, j = divmod(a, m)
        k, l = divmod(b, p)
        h, g = divmod(c, n)
        require(
            equal(value, scale * (j == k and l == h and g == i)),
            f"Brent mismatch {a, b, c}",
        )
    rng = random.Random(4099)
    for trial in range(100):
        A, B = (
            [rng.randrange(-19, 20) for _ in range(size)] for size in (n * m, m * p)
        )
        C = [0] * (n * p)
        for u, v, w in terms:
            t = sum(map(int.__mul__, A, u)) * sum(map(int.__mul__, B, v))
            for h, x in enumerate(w):
                C[(h % n) * p + h // n] += x * t
        for i, l in itertools.product(range(n), range(p)):
            expect = scale * sum(A[i * m + j] * B[j * p + l] for j in range(m))
            require(equal(C[i * p + l], expect), f"matrix mismatch {trial, i, l}")
    return dict(ring=ring, rank=rank, shape=[n, m, p], equations=len(sums), pairs=100)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        raw = Path(name).read_bytes()
        print(
            json.dumps(
                dict(
                    file=Path(name).name,
                    sha256=hashlib.sha256(raw).hexdigest(),
                    **check(json.loads(raw)),
                )
            ),
            flush=True,
        )
