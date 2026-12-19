"""Integer modular codec and exact decoded-error comparisons on synthetic data."""

import argparse
import csv
import sys
from fractions import Fraction as Q
from math import copysign, fsum, hypot, isqrt, sqrt
from random import Random
from struct import pack, unpack
from typing import NamedTuple


def _nearest(x, d):
    return (1 if x >= 0 else -1) * ((abs(x) + d // 2) // d)


def _factor(data, v, step, bound):
    den = sum(a * a for a in v) * step
    if den == 0:
        return [0] * len(data)
    return [max(-bound, min(bound, _nearest(sum(x * y for x, y in zip(row, v)), den)))
            for row in data]


def encode(samples, f, b, q, rank, modular=True):
    """Return integer outer products and coarse wraps, with input in units 2^-f."""
    m, n = len(samples), len(samples[0]) if samples else 0
    if not (1 <= m <= 256 and 1 <= n <= 256 and 0 <= b <= f <= 12
            and 1 <= q <= 10 and 0 <= rank <= min(m, n)
            and all(len(row) == n and all(type(x) is int and abs(x) <= 2**26
                                         for x in row) for row in samples)):
        raise ValueError("invalid codec dimensions, parameters or samples")
    step, period = 1 << (f - b), 1 << (f + q)
    bound = (1 << ((b + q + 1) // 2)) - 1
    residue = [list(row) for row in samples]
    wraps = [[0] * n for _ in range(m)]
    factors = []
    for k in range(rank + 1):
        if modular:
            for row, codes in zip(residue, wraps):
                for j, x in enumerate(row):
                    w = _nearest(x, period)
                    row[j] -= period * w
                    codes[j] += w
        if k == rank:
            break
        pivot = max(residue, key=lambda row: max(map(abs, row)))
        peak = max(map(abs, pivot))
        scale = max(1, min(bound, isqrt(peak // step)))
        v = [_nearest(scale * x, peak or 1) for x in pivot]
        columns = list(zip(*residue))
        for _ in range(5):
            u = _factor(residue, v, step, bound)
            v = _factor(columns, u, step, bound)
        factors.append((u, v))
        for row, a in zip(residue, u):
            for j, d in enumerate(v):
                row[j] -= a * d * step
    return factors, wraps


class Point(NamedTuple):
    method: str
    bits: int
    error2: Q
    rank: int
    b: int
    q: int
    nonzeros: int


def _energy(samples):
    return sum(x * x for row in samples for x in row) or 1


def measure(samples, f, b, q, factors, wraps, modular=True):
    """Budget a sparse index list, both factor matrices, and codec metadata."""
    m, n, rank = len(samples), len(samples[0]), len(factors)
    bits = 32 + (m + n) * rank * (1 + (q + b + 1) // 2)
    nonzero = [w for row in wraps for w in row if w]
    if nonzero:
        width = 1 + max(map(abs, nonzero)).bit_length()
        bits += (17 + 6) + len(nonzero) * ((m * n - 1).bit_length() + width)
    error = 0
    for i, row in enumerate(samples):
        for j, x in enumerate(row):
            z = sum(u[i] * v[j] for u, v in factors)
            error += (x - (z << (f - b)) - (wraps[i][j] << (f + q))) ** 2
    return Point("wrap" if modular else "plain-factor", bits, Q(error, _energy(samples)),
                 rank, b, q, len(nonzero))


def uniform(samples, bits):
    """Symmetric signed uniform quantization, one exact int32 peak per matrix."""
    peak = max(abs(x) for row in samples for x in row) or 1
    levels = 2 ** (bits - 1) - 1
    error = sum((x * levels - _nearest(x * levels, peak) * peak) ** 2
                for row in samples for x in row)
    return Point("uniform", 32 + bits * len(samples) * len(samples[0]),
                 Q(error, levels * levels * _energy(samples)), 0, bits, 0, 0)


def _f32(x):
    return unpack("f", pack("f", x))[0]


def svd(samples):
    """One-sided Jacobi SVD. Evaluate each truncation after binary32 storage."""
    m, n = len(samples), len(samples[0])
    energy = _energy(samples)
    cols = [list(map(float, col)) for col in zip(*samples)]
    right = [[float(i == j) for i in range(n)] for j in range(n)]
    for _ in range(64):
        changed = False
        for i, a in enumerate(cols):
            for j in range(i):
                b = cols[j]
                p, q = fsum(x * x for x in a), fsum(y * y for y in b)
                h = fsum(x * y for x, y in zip(a, b))
                if min(p, q) <= energy * 1e-30 or abs(h) <= 1e-14 * sqrt(p * q):
                    continue
                t = (q - p) / (2 * h)
                tangent = copysign(1 / (abs(t) + hypot(1, t)), t)
                c = 1 / hypot(1, tangent)
                s = c * tangent
                for left, other in ((a, b), (right[i], right[j])):
                    for k, (x, y) in enumerate(zip(left, other)):
                        left[k], other[k] = c * x - s * y, s * x + c * y
                changed = True
        if not changed:
            break
    else:
        raise ArithmeticError("Jacobi SVD failed to converge")
    order = sorted(range(n), key=lambda i: -fsum(x*x for x in cols[i]))
    residual = [[Q(x) for x in row] for row in samples]
    for rank, k in enumerate(order[:min(m, n)], 1):
        v = [Q(_f32(x)) for x in right[k]]
        for row, a in zip(residual, cols[k]):
            u = Q(_f32(a))
            for j, x in enumerate(v):
                row[j] -= u * x
        error = sum(x * x for row in residual for x in row)
        yield Point("svd32", 32 + 32 * rank * (m + n), error / energy, rank, 32, 0, 0)


def synthetic(structured, spikes, seed=41, n=32, jitter=0):
    """Fixed-point f=10 samples. spikes is a count of distinct positions."""
    rng = Random(seed)
    def vector():
        return [rng.randrange(-16, 17) for _ in range(n)]

    def tail():
        level = 0
        while level < 6 and rng.randrange(3) == 0:
            level += 1
        return rng.choice((-1, 1)) * (rng.randrange(256, 512) << level)

    a, b, c, d = vector(), vector(), vector(), vector()
    data = [[4 * (x*y + z*w) + rng.randrange(-4, 5) if structured else tail()
             for y, w in zip(b, d)] for x, z in zip(a, c)]
    positions = rng.sample(range(n*n), spikes)
    for index in positions:
        i, j = divmod(index, n)
        data[i][j] += rng.choice((-1, 1)) * (1 << rng.randrange(13, 17))
    if jitter:
        for index in positions:
            i, j = divmod(index, n)
            data[i][j] += rng.randrange(-jitter, jitter + 1)
    return data


def sweep(samples):
    yield from (uniform(samples, k) for k in range(2, 17))
    yield from svd(samples)
    for q in (2, 3, 4, 5):
        for b in (4, 6, 8, 10):
            for rank in (0, 1, 2, 4, 8):
                for modular in (True, False):
                    encoded = encode(samples, 10, b, q, rank, modular)
                    yield measure(samples, 10, b, q, *encoded, modular)


def best(points, budget):
    """Best decoded error by method at or below a payload budget."""
    chosen = {}
    for point in points:
        if point.bits > budget:
            continue
        old = chosen.get(point.method)
        if old is None or (point.error2, point.bits) < (old.error2, old.bits):
            chosen[point.method] = point
    return chosen


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=41)
    parser.add_argument("--spikes", type=int, default=16)
    parser.add_argument("--jitter", type=int, default=0)
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    if not 0 <= args.spikes <= 1024 or not 0 <= args.jitter <= 65536:
        parser.error("expected spikes in [0,1024] and jitter in [0,65536]")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("source", *Point._fields, "relative_error"))
    for structured in (True, False):
        samples = synthetic(structured, args.spikes, args.seed, jitter=args.jitter)
        points = sweep(samples)
        if args.budget is not None:
            points = best(points, args.budget).values()
        for point in points:
            writer.writerow(("structured" if structured else "heavy-tail", *point,
                             f"{sqrt(point.error2):.9g}"))
