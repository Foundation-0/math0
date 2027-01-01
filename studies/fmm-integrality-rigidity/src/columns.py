"""Exhaust the unimodular orbit through the first two factors of z268_shear."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
from collections import Counter
from math import lcm


def dot(a, b):
    return sum(map(int.__mul__, a, b))


def directions(rows, n):
    # Pick n independent constraints and record each coordinate in that basis.
    basis = {}
    for row in rows:
        r = list(map(Fraction, row)) + [Fraction(0)] * n
        r[n + len(basis)] = Fraction(1)
        for p, v in basis.items():
            r = [x - r[p] * y for x, y in zip(r, v)]
        if any(r[:n]):
            p = next(i for i, x in enumerate(r[:n]) if x)
            r = [x / r[p] for x in r]
            for k, v in basis.items():
                basis[k] = [x - v[p] * y for x, y in zip(v, r)]
            basis[p] = r
            if len(basis) == n:
                break
    if len(basis) != n:
        raise ValueError("short basis")
    return [basis[i][n:] for i in range(n)]


def feasible(rows, n):
    rows = list(dict.fromkeys(tuple(r) for r in rows if any(r)))
    rows.sort(key=lambda r: sum(map(abs, r)))
    inv = directions(rows, n)
    den = lcm(*(x.denominator for r in inv for x in r))
    cols = list(zip(*[[int(x * den) for x in row] for row in inv]))

    # Generate inverse images of ternary values up to global sign.
    def generate(i, v):
        if i == n:
            if any(v) and all(x % den == 0 for x in v):
                w = tuple(x // den for x in v)
                if all(abs(dot(w, r)) <= 1 for r in rows):
                    yield w
            return
        yield from generate(i + 1, v)
        yield from generate(i + 1, tuple(map(int.__add__, v, cols[i])))
        if any(v):
            yield from generate(i + 1, tuple(map(int.__sub__, v, cols[i])))

    return sorted(
        tuple(-x for x in v) if next(x for x in v if x) < 0 else v
        for v in generate(0, (0,) * n)
    )


def binary_rank(rows):
    basis = {}
    for row in rows:
        x = sum((v & 1) << i for i, v in enumerate(row))
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if x:
            basis[x.bit_length()] = x
    return len(basis)


def census():
    d = json.loads(Path("schemes/z268_shear.json").read_text())
    directions2 = [(1, 0), (0, 1), (1, -1)]
    for a, b in directions2:
        if not any(all(a * y == b * x for x, y in zip(u[:6], u[6:])) for u in d["U"]):
            raise ValueError("missing direction")
    sets = []
    for (a, b), (c, e) in combinations([(1, 0), (0, 1), (1, 1)], 2):
        rows = [
            tuple(h * x + k * y for x, y in zip(u[:6], u[6:]))
            for u in d["U"]
            for h, k in [(a, b), (c, e)]
        ]
        qs = feasible(rows, 6)
        print(json.dumps(dict(P=[[a, b], [c, e]], columns=qs)), flush=True)
        if qs not in sets:
            sets.append(qs)
    # Each Q row imposes all 74 tests on each R inverse column.
    cache = {}
    for index, qs in enumerate(sets):
        hist = Counter()
        for choice in combinations(qs, 6):
            if binary_rank(choice) < 6:
                continue
            inv = directions(choice, 6)
            if any(x.denominator != 1 for r in inv for x in r):
                continue
            Q = list(zip(*[[int(x) for x in row] for row in inv]))
            tests = []
            for q in Q:
                if q not in cache:
                    cache[q] = [
                        tuple(dot(q, v[k::8]) for k in range(8)) for v in d["V"]
                    ]
                tests.extend(cache[q])
            cs = feasible(tests, 8)
            rank = binary_rank(cs)
            hist[rank] += 1
            if rank == 8:
                print(json.dumps(dict(Q=Q, C=cs)), flush=True)
        print(json.dumps(dict(group=index, hist=hist)), flush=True)


if __name__ == "__main__":
    census()
