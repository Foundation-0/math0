#!/usr/bin/env python3
"""Independent finite check of the five-point certificates from math0 #310."""

from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path

CASES = {
    3: (650, 127, 32, "4ef3c8989d23ac8cb9118ecedacfb469e3c973ea49eb0da34fb7b66214d9f164"),
    4: (2942, 777, 73, "11e5779d38f82521272609b004581db7e711c043ef27fc16d5684c9d8ce10bd8"),
}
EDGES = list(combinations(range(5), 2))
ACTIONS = [[EDGES.index(tuple(sorted((p[i], p[j])))) for i, j in EDGES]
           for p in permutations(range(5))]


def check(condition, msg):
    if not condition:
        raise ValueError(msg)


def psd(matrix):
    """Exact Schur complements, allowing a nullspace anywhere in the order."""
    prev = 1
    while matrix:
        first, *rows = matrix
        d, *v = first
        check(d >= 0, "negative pivot")
        if d == 0:
            check(not any(v), "nonzero off-diagonal at zero pivot")
            matrix = [row[1:] for row in rows]
            continue
        matrix = []
        for a, *rest in rows:
            new = []
            for b, c in zip(rest, v):
                t, rem = divmod(d*b - a*c, prev)
                check(rem == 0, "fraction-free step")
                new.append(t)
            matrix.append(new)
        prev = d


def gram(r, p, size):
    n = len(p)
    check(len(r) == size and all(len(row) == n for row in r + p), "block shape")
    check(all(type(x) is int for row in r + p for x in row), "integer factors")
    check(all(list(col) == row for col, row in zip(zip(*p), p)), "symmetry")
    rp = [[sum(a*b for a, b in zip(row, col)) for col in p] for row in r]
    return [[sum(a*b for a, b in zip(row, col)) for col in r] for row in rp]


def legal(k, triple):
    a, b, c = sorted(triple)
    if a == 0:
        return b == 0 or b + c >= k
    return a + b >= c and ((a+b+c) % 2 == 0 or a+b+c > 2*k)


def prepare(k, data, bound):
    g = 2*k+1
    symbols = range(k)
    types = [r for r in combinations_with_replacement(symbols, 3) if legal(k, r)]
    check(data["kap"] == g*g and data["ncol"] == k, "parameters")
    check(data["keep"] == list(range(len(types)+1)), "block order")
    cuts = [[] for _ in types]
    for weight, block, states in data["cuts"]:
        check(type(weight) is int and weight > 0 and 0 <= block < len(types), "cut")
        check(all(type(x) is int and 0 <= x <= 2 for x in states), "states")
        cuts[block].append((weight, states))
    check(cuts[types.index((2, 2, 2))], "positive root row")
    mass = sum(weight for block in cuts for weight, _ in block)

    # Derive all flag indices from scratch in lexicographic order.
    table = {}
    for b, root in enumerate(types):
        flags = [p for p in product(symbols, repeat=3)
                 if all(legal(k, (t, p[i], p[j]))
                        for t, (i, j) in zip(root, ((0, 1), (0, 2), (1, 2))))]
        q = gram(data["R"][b], data["P"][b], len(flags))
        psd(q)
        for weight, states in cuts[b]:
            check(len(states) == len(flags), "flag count")
        for i, x in enumerate(flags):
            for j, y in enumerate(flags):
                base = q[i][j] - 8*sum(w for w, _ in cuts[b])
                extra = sum(2*g*g*w*(1+(s[i]-1)*(s[j]-1)) for w, s in cuts[b])
                table[root, x, y] = (base, base+extra)

    pairs = [(x, y, z) for x, y, z in product(symbols, repeat=3)
             if x <= y and legal(k, (x, y, z))]
    q = gram(data["R"][-1], data["P"][-1], len(pairs))
    u = [g*((x == 1)+(y == 1))-4 for x, y, _ in pairs]
    # Verify the strengthened square directly, without solving for a preimage.
    psd([[g*g*bound*val - 2*mass*u[i]*u[j] for j, val in enumerate(row)]
         for i, row in enumerate(q)])
    return table, {(x, y): q[i][j] for i, x in enumerate(pairs)
                   for j, y in enumerate(pairs)}


def score(edges, table, pairs):
    ab, ac, ax, ay, bc, bx, by, cx, cy, xy = edges
    h = table.get(((ab, ac, bc), (ax, bx, cx), (ay, by, cy)), (0, 0))
    return h[xy == 1] + pairs[(min(ab, ac), max(ab, ac), bc),
                               (min(ax, ay), max(ax, ay), xy)]


def verify(k):
    bound, expected, tight, digest = CASES[k]
    raw = (Path(__file__).parent / "data" / f"K{k}.json").read_bytes()
    check(sha256(raw).hexdigest() == digest, "source digest")
    table, pairs = prepare(k, json.loads(raw), bound)
    allowed = {r for r in product(range(k), repeat=3) if legal(k, r)}
    triples = [[EDGES.index(edge) for edge in combinations(v, 2)]
               for v in combinations(range(5), 3)]
    seen = set()
    count = zero = 0
    for e in product(range(k), repeat=10):
        if e in seen or any((e[i], e[j], e[l]) not in allowed for i, j, l in triples):
            continue
        orbit = {tuple(e[j] for j in action) for action in ACTIONS}
        total = sum(score(t, table, pairs) for t in orbit)
        check(total <= 0, f"positive orbit sum at {e}")
        count += 1
        zero += total == 0
        seen.update(orbit)
    check((count, zero) == (expected, tight), "orbit census")
    print(f"k={k} labelled={len(seen)} orbits={count} tight={zero} degree constant={bound}")


if __name__ == "__main__":
    for case in CASES:
        verify(case)
    print("PASS")
