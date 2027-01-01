#!/usr/bin/env python3
"""Check the k=5 certificate, tight support and degree estimate with integers.

Usage: python3 -I -B check_equality.py ERDOS23_K5_CERT.json
The only input is the certificate from Foundation-0/math0 PR 311.
"""

import hashlib
import json
import sys
from collections import defaultdict
from itertools import combinations, permutations, product
from pathlib import Path

DIGEST = "9486070a64a341defddc8e3dd96d457e83449d86e7f29a1ad37bd7678309179a"
COLOURS = range(5)
ROOTS = tuple(product(range(2), COLOURS))
PAIRS = list(combinations(range(4), 2))
DEGREE_CONSTANT = 246023


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def allowed(i, j, k):
    # Apply shortest-walk composition in all three directions.
    for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
        if b and c and (a or 5) > b + c:
            return False
    return not (i and j and k and i + j + k in (3, 5, 7, 9))


FLAGS = {r: [(b, i, j) for b, i, j in product(range(2), COLOURS, COLOURS)
             if allowed(r, i, j)] for r in COLOURS}


def positive(matrix):
    """Successive Schur complements, scaled by preceding leading minors."""
    prev = 1
    while matrix:
        pivot, *cross = matrix[0]
        check(pivot > 0, "not positive definite")
        reduced = []
        for row in matrix[1:]:
            out = []
            for x, y in zip(row[1:], cross):
                q, rem = divmod(pivot*x - row[0]*y, prev)
                check(rem == 0, "inexact division")
                out.append(q)
            reduced.append(out)
        prev, matrix = pivot, reduced


def degree_witness(rect, tag):
    """Sparse deviations from the constant vector -2. Verify R u by substitution."""
    nines = {
        (0, 0): (4, 17, 18), (0, 1): (8,), (0, 2): (1, 2),
        (0, 3): (3, 15, 16), (0, 4): (3, 14, 15),
        (1, 0): (3, 16, 17), (1, 1): (1,), (1, 2): (1, 12, 13),
        (1, 3): (2, 10, 11), (1, 4): (4, 17, 18),
    }
    u = [-2]*len(rect[0])
    for j in nines[tuple(tag)]:
        u[j] = 9
    if tuple(tag) == (0, 2):
        u[3] = -1
    for row, (_, i, _) in zip(rect, FLAGS[tag[1]]):
        check(sum(x*y for x, y in zip(row, u)) == 11*(i == 1) - 2, "degree witness")
    return u


def gram(block, den):
    tag = block["type"]
    p, r = block["P"], block["R"]
    rank = len(p)
    size = 15 if tag == "pair" else len(FLAGS[tag[1]])
    check(len(r) == size and all(len(row) == rank for row in r), "R dimensions")
    check(rank and all(len(row) == i+1 for i, row in enumerate(p)), "P packing")
    check(all(type(x) is int for row in p + r for x in row), "matrix integer")
    full = [[p[max(i, j)][min(i, j)] for j in range(rank)] for i in range(rank)]
    positive(full)
    if tag != "pair":
        u = degree_witness(r, tag)
        # D*p^T R P R^T p / den >= (degree - 2/11)^2.
        positive([[121*DEGREE_CONSTANT*val - den*u[i]*u[j]
                   for j, val in enumerate(row)] for i, row in enumerate(full)])

    def times_transpose(left, right):
        return [[sum(a*b for a, b in zip(s, t)) for t in right] for s in left]
    return times_transpose(times_transpose(r, full), r)


def read(path):
    raw = path.read_bytes()
    check(hashlib.sha256(raw).hexdigest() == DIGEST, "wrong certificate digest")
    data = json.loads(raw)
    check((data["odd_girth"], data["points"], data["colours"], data["bound"])
          == (11, 4, 5, "1/121"), "wrong theorem")
    den = data["den"]
    check(type(den) is int and den > 0, "bad denominator")
    check([len(data[k]) for k in ("cuts", "mincut", "stationarity", "blocks")]
          == [260, 8, 42, 11], "row counts")
    matrices = {}
    for block in data["blocks"]:
        tag = block["type"]
        name = tag if tag == "pair" else tuple(tag)
        matrices[name] = gram(block, den)
    check(set(matrices) == set(ROOTS) | {"pair"}, "square blocks")
    cuts = defaultdict(list)
    for coeff, root, table in data["cuts"]:
        check(tuple(root) in ROOTS and type(coeff) is int and coeff > 0, "cut")
        check(len(table) == len(FLAGS[root[1]]) and
              all(type(x) is int and 0 <= x <= 2 for x in table), "cut states")
        cuts[tuple(root)].append((coeff, [x-1 for x in table]))
    minimum = {tuple(k): val for k, val in data["mincut"]}
    stat = {tuple(k): val for k, val in data["stationarity"]}
    check(len(minimum) == 8 and set(minimum) <= set(ROOTS), "minimum keys")
    check(len(stat) == 42 and all(a >= b and allowed(a, b, c)
                                  for a, b, c in stat), "stationarity keys")
    check(all(type(v) is int for d in (minimum, stat) for v in d.values()), "row integer")
    check(sum(c for c, _, _ in data["cuts"]) <= 11*den, "cut total")
    check(sum(map(abs, minimum.values())) <= 2*den, "price total")
    check(sum(map(abs, stat.values())) <= 10*den, "stationarity total")
    print("sha256", DIGEST)
    print("11 positive definite factors, 10 degree estimates with D =", DEGREE_CONSTANT)
    return matrices, cuts, minimum, stat


def patterns():
    # Digit 5*XOR + colour on each edge. The three edges from vertex
    # zero fix the remaining XOR bits, including on repeated samples.
    for a, b, c in product(range(10), repeat=3):
        for d, e, f in product(COLOURS, repeat=3):
            if (allowed(a%5, b%5, d) and allowed(a%5, c%5, e)
                    and allowed(b%5, c%5, f) and allowed(d, e, f)):
                yield (a, b, c, d+5*(a//5 ^ b//5), e+5*(a//5 ^ c//5),
                       f+5*(b//5 ^ c//5))


def score(word, data):
    # One ordering, return (constant, linear) after multiplying by 4*den.
    matrices, cuts, minimum, stat = data
    r, s, t, u, v, z = (code % 5 for code in word)
    b, x, y = (code // 5 for code in word[:3])
    root = (b, r)
    i, j = FLAGS[r].index((x, s, u)), FLAGS[r].index((y, t, v))
    a = 4*matrices[root][i][j]
    pair = matrices["pair"]
    a += 4*(pair[5*b+r][5*(x+y)+z] + pair[5*(2-b)+r][5*(2-x-y)+z])
    m = minimum.get(root, 0)
    h = stat.get((max(r, s), min(r, s), u), 0)
    a += 2*m*(z == 1 and x == y) + 4*h*(t == 1 and y == 0)
    slope = -4*m - 8*h
    for coeff, table in cuts[root]:
        if z == 1:
            a += coeff*(1 + table[i]*table[j])
        slope -= 4*coeff
    return a, slope


def cycle():
    # One class can receive either cut label. The other ten alternate.
    indices = [(i, i%2) for i in range(11)] + [(0, 1)]
    for sample in product(indices, repeat=4):
        word = []
        for (a, s), (b, t) in combinations(sample, 2):
            step = (a-b) % 11
            dist = min(step, 11-step)
            colour = 2 if not dist else dist % 5
            word.append(colour + 5*(s ^ t))
        yield tuple(word)


def verify(data):
    pulls = [[PAIRS.index(tuple(sorted((perm[i], perm[j])))) for i, j in PAIRS]
             for perm in permutations(range(4))]
    remaining = set(patterns())
    print("ordered patterns modulo label reversal", len(remaining))
    tight = set()
    count = zeros = 0
    while remaining:
        word = remaining.pop()
        orbit = {tuple(word[i] for i in pull) for pull in pulls}
        remaining.difference_update(orbit)
        # Orbit averages have the same signs as permutation sums.
        a, b = map(sum, zip(*(score(w, data) for w in orbit)))
        check(121*a+b <= 0 and 4*a+b < 0, "endpoint sign")
        count += 1
        if 121*a+b == 0:
            tight.update(orbit)
            zeros += 1
    check((count, zeros) == (1359, 190), "orbit counts")
    check(tight == set(cycle()), "tight support differs from split C11")
    print("1359 orbits, strict at 1/4, nonpositive at 1/121")
    print("190 tight orbits, exactly the split C11 patterns")
    print("PASS")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_equality.py ERDOS23_K5_CERT.json")
    verify(read(Path(sys.argv[1])))
