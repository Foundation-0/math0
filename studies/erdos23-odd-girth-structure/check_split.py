#!/usr/bin/env python3
"""Forced zero orbits and ranks for the four-point split-cycle test.

Only counts and necessary conditions are checked. There is no k=6 certificate.
"""

import json
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def allowed(x, y, z, k):
    if x*y*z and (x+y+z) % 2 and x+y+z <= 2*k:
        return False
    return all(not (b*c) or (a or k) <= b+c
               for a, b, c in ((x, y, z), (y, z, x), (z, x, y)))


def colour(i, j, k):
    g = 2*k+1
    d = min((i-j) % g, (j-i) % g)
    return d % k if d else 2


def orbits(k):
    pairs = list(combinations(range(4), 2))
    pulls = [[pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs]
             for p in permutations(range(4))]
    slots = [(i, i % 2) for i in range(2*k+1)] + [(0, 1)]

    def words(vertices):
        return {tuple(k*(s ^ t) + colour(i, j, k)
                      for (i, s), (j, t) in combinations(sample, 2))
                for sample in product(vertices, repeat=4)}

    ordinary, split = words(slots[:-1]), words(slots)
    remaining = set()
    for a, b, c, d, e, f in product(range(k), repeat=6):
        if (allowed(a, b, d, k) and allowed(a, c, e, k)
                and allowed(b, c, f, k) and allowed(d, e, f, k)):
            for x, y, z in product((0, k), repeat=3):
                remaining.add((a+x, b+y, c+z, d+(x ^ y), e+(x ^ z), f+(y ^ z)))
    check(ordinary <= split <= remaining, "inadmissible cycle pattern")
    counts = [len(remaining), len(ordinary), len(split), 0, 0, 0]
    while remaining:
        word = next(iter(remaining))
        orbit = {tuple(word[i] for i in p) for p in pulls}
        for i, group in enumerate((remaining, ordinary, split)):
            if word in group:
                check(orbit <= group, "incomplete orbit")
                counts[3+i] += 1
        remaining.difference_update(orbit)
    print("k", k, "words and orbits (all, ordinary, split)", counts)
    return counts


def rank(rows):
    """Exact row reduction on the sparse integer histograms."""
    basis = {}
    for row in sorted(rows):
        v = {i: Fraction(x) for i, x in enumerate(row) if x}
        while v:
            j = min(v)
            a = v[j]
            if j not in basis:
                basis[j] = {i: x/a for i, x in v.items()}
                break
            for i, x in basis[j].items():
                v[i] = v.get(i, 0) - a*x
                if not v[i]:
                    del v[i]
    return len(basis)


def formula(k, bit, r):
    g = 2*k+1
    if r == 2:
        return 4 if bit else 3*k
    d = r or k
    length = d if d % 2 != bit else g-d
    return length + 2 - 2*(d == 1 and bit == 1)


def histograms(k):
    g = 2*k+1
    cols = range(k)
    roots = list(product(range(2), cols))
    flags = {r: [(b, x, y) for b, x, y in product(range(2), cols, cols)
                 if allowed(r, x, y, k)] for r in cols}
    idx = {r: {f: i for i, f in enumerate(rows)} for r, rows in flags.items()}
    hist = {t: set() for t in roots}
    hist["pair"] = set()
    # Two vertices in class zero with masses u and 4-u, the rest have mass 4.
    # Three distinct interior points span the entire quadratic pair curve.
    for u in (1, 2, 3):
        slots = [(0, 0, u), (0, 1, 4-u)] + [(i, i % 2, 4) for i in range(1, g)]
        pair = [0]*(3*k)
        for (i, a, wi), (j, b, wj) in product(slots, repeat=2):
            r = colour(i, j, k)
            pair[(a+b)*k+r] += wi*wj
            row = [0]*len(flags[r])
            for v, label, w in slots:
                row[idx[r][a ^ label, colour(i, v, k), colour(j, v, k)]] += w
            hist[a ^ b, r].add(tuple(row))
        hist["pair"].add(tuple(pair))
        hist["pair"].add(tuple(pair[2*k:] + pair[k:2*k] + pair[:k]))

    ranks = [rank(hist[t]) for t in roots]
    check(ranks == [formula(k, *t) for t in roots], ("root ranks", k, ranks))
    check(rank(hist["pair"]) == 3, "pair rank")
    caps = [len(flags[t[1]])-z for t, z in zip(roots, ranks)] + [3*k-3]
    print("k", k, "maximal square ranks by root, then pair", caps)
    if k == 5:
        src = Path(__file__).with_name("data") / "ERDOS23_K5_CERT.json"
        data = json.loads(src.read_bytes())
        actual = []
        for block in data["blocks"]:
            key = block["type"]
            tag = key if key == "pair" else tuple(key)
            mat = block["R"]
            check(len(mat) == len(next(iter(hist[tag]))), "flag count")
            for h in hist[tag]:
                check(all(sum(x*y for x, y in zip(h, column)) == 0
                          for column in zip(*mat)), ("nonzero square", tag))
            actual.append(rank(mat))
        print("k 5 ranks used by #311", actual)
        check(actual[:-1] == caps[:-1] and actual[-1] == 11, "k=5 ranks")


if __name__ == "__main__":
    check(orbits(5) == [24504, 2296, 2914, 1359, 157, 190], "k=5 orbits")
    check(orbits(6) == [59928, 3888, 4794, 3126, 248, 295], "k=6 orbits")
    for order in range(3, 11):
        histograms(order)
