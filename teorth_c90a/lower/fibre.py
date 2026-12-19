"""A barrier to replacing the unique class modulo 48 in Zhao and Bi's cover.

First run quotient48.py to verify the modulus ledger for the same input.
"""

import runpy
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod
from pathlib import Path

api = runpy.run_path(str(Path(__file__).with_name("quotient48.py")))
check = api["check"]
nodes = api["parse"](Path(sys.argv[1]) / "tree.dat")
support, mins, ways = api["axes"](nodes)
cursors, graph = api["contexts"](nodes, support)

# Bit z allows the prefix z modulo p**depth, least significant digit first.
masks = {
    2: (4, 0x40),
    3: (4, 0x12492492492492492492),
    5: (3, 0x2D6B5AD6B5AD6B5AD6B5AD6A5AD6B5),
    7: (2, 0xCFBF7EEDFBF7),
    11: (2, 0x3786F0DE9BD3786F4DE9BD37A6F4DE),
    13: (2, 0x9C04E027013809C84E027013909C84E427013809C),
    17: (2, 0xB30059802CC016600B30059802CC016600B38059802CE016700B30059802CE016700B3),
    19: (
        2,
        0x28CC051980A3301466028CC051980A3381466028CE051980A3301466028CE0519C0A3301466028CE0519C0A33,
    ),
}
residues = {}
for p, (depth, mask) in masks.items():
    check(0 < mask and mask.bit_length() <= p**depth, "bad mask")
    residues[p] = (depth, [r for r in range(p**depth) if mask >> r & 1])
for p in cursors:
    if p not in masks:
        check(p >= 23, "missing small axis")
        residues[p] = (10, [20680220950 % p**10])
residues[491] = (1, list(range(11, 491)))
check(
    residues[2] == (4, [6]) and all(t % 3 == 1 for t in residues[3][1]), "wrong fibre"
)

# At each axis read all possible next digits consistent with the prefix.
# An arrow must exit within the fixed digits. A completion class would
# need at least 12 continuation digits, so none meets this product set.
possible = {}
for p, tests in cursors.items():
    D, words = residues[p]
    check(D <= 10, "completion depth")
    for w, arrow in tests:
        k = len(w)
        z = sum(d * p**j for j, d in enumerate(w))
        exits = set()
        for r in words:
            tail, lo = divmod(r, p**k)
            if lo != z:
                continue
            j = k
            if arrow:
                while tail % p == p - 1:
                    tail //= p
                    j += 1
            check(j < D, "unresolved digit")
            exits.add((tail % p, p ** (j - k + 1)))
        possible[p, w, arrow] = exits


@cache
def hits(i):
    if i == 1:
        return (1,)
    key, edges = graph[i]
    if not key:
        return tuple(m for child in edges.values() for m in hits(child))
    return tuple(a * m for d, a in possible[key] if d in edges for m in hits(edges[d]))


check(hits(len(graph) - 1) == (48,), "other hits in product set")
print("Only modulus 48 can meet the test set.")

# Maximum mass of a single residue modulo p**e under the conditional
# uniform measure. Beyond the fixed digits every new digit is uniform.
weights = {}
for p in (*masks, 491):
    D, words = residues[p]
    weights[p] = [
        Fraction(max(Counter(r % p**e for r in words).values()), len(words))
        for e in range(D + 1)
    ]


@cache
def weight(p, e):
    if p not in weights:
        return Fraction(1, p**e)
    row = weights[p]
    if e < len(row):
        return row[e]
    return row[-1] / p ** (e + 1 - len(row))


@cache
def credit(p, a, arrow):
    # Count just the first 16 levels of each ray as occupied.
    if arrow:
        check(491 * sum(b for w, b in cursors[p]) >= 16, "short arrow")
    return sum(weight(p, a + t) for t in range(16 if arrow else 1))


def saved(i, depths):
    if i == 1:
        return prod(credit(p, a, b) for p, (a, b) in depths.items())
    p, arrow, edges = nodes[i]
    if p:
        if p not in masks:
            return 0
        depths = depths | {p: (depths.get(p, (0, 0))[0] + 1, arrow)}
    return sum(saved(c, depths) for c in edges.values())


def below_cutoff(n):
    value = Fraction(1)
    for p in masks:
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        value *= weight(p, a)
    return value if n == 1 else 0


fresh = [p for p in range(492, 524) if api["prime"](p)]
check(len(fresh) == 5, "fresh prime list")
total = prod(
    sum(weight(p, e) for e in range(5)) + weight(p, 5) * Fraction(p, p - 1)
    for p in (*masks, 491, *fresh)
)
small = sum(below_cutoff(m) for m in range(1, 49))
check(mins[-1] == 48 and below_cutoff(48) == 1, "minimum modulus")
occupied = saved(len(nodes) - 1, {}) - below_cutoff(48)
upper = total - small - occupied
for name, term in [
    ("all", total),
    ("below 49", small),
    ("occupied", occupied),
    ("available", upper),
]:
    print(name, term)
check(0 <= upper < Fraction(941, 1000), "insufficient margin")
print("No repair using primes up to 19, 491 and any five primes above 491.")
