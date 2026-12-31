#!/usr/bin/env python3
"""Verify regular.tsv by explicit graph extensions and Bernstein conversion.

Enumerate neighborhoods by growing graphs one vertex at a time. Realize the
boundary by auxiliary occupied vertices. Inspect all 64 completions directly,
then expand each inequality in powers of t on x = (a+t)/16.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def neighborhoods():
    graphs = {()}
    for v in range(5):
        # Every graph is obtained from a smaller graph by adding a vertex.
        # Store its least sorted edge list over all relabelings.
        extended = set()
        for edges in graphs:
            for neighbors in subsets(range(v)):
                new = edges + tuple((u, v) for u in neighbors)
                extended.add(min(tuple(sorted(tuple(sorted((p[u], p[w]))) for u, w in new))
                                 for p in permutations(range(v + 1))))
        graphs = extended
    for edges in graphs:
        if len(edges) < 10:
            N = {i: {5} for i in range(5)}
            N[5] = set(range(5))  # center
            for u, v in edges:
                N[u].add(v)
                N[v].add(u)
            yield N


def extensions(N, remaining):
    if not remaining:
        yield N
        return
    v = min(remaining)
    others = remaining - {v}
    yield from extensions(N, others)  # free
    # One matched contact reproduces either blocking condition.
    y = len(N)
    blocked = {**N, v: N[v] | {y}, y: {v, y+1}, y+1: {y}}
    yield from extensions(blocked, others)
    # The isolated exterior contact of v may be shared by a whole group.
    for group in subsets(others):
        attached = group | {v}
        shared = {**N, y: attached}
        for i in attached:
            shared[i] = N[i] | {y}
        yield from extensions(shared, others - group)


def incidences(N):
    exterior = set(N) - set(range(6))
    old = sum(len(N[y] & exterior) for y in exterior) // 2
    row = Counter()
    for choice in subsets(range(6)):
        A = exterior | choice
        partner = {v: N[v] & A for v in A}
        if any(len(P) > 1 for P in partner.values()):
            continue
        k = sum(map(len, partner.values())) // 2 - old
        row["Z", k] += 1
        if 5 in A and partner[5]:
            row["f", k-1] += 1

        def state(v, u):
            side = (N[v] & A) - N[u] - {u}
            if not side:
                return 0
            if len(side) == 1 and not partner[next(iter(side))]:
                return 1
            return 2

        for v in range(5):
            common = N[5] & N[v]
            t = len(common)
            if v not in A and 5 not in A:
                a, b = state(v, 5), state(5, v)
                if a != b:
                    row[(t, "absent", min(a, b), max(a, b)), k] += 1 if a < b else -1
            if (v in A) != (5 in A):
                on, off = (v, 5) if v in A else (5, v)
                kind = "isolated"
                if partner[on]:
                    kind = "common" if common & partner[on] else "exclusive"
                power = k - int(bool(partner[on]))
                row[(t, kind, state(off, on)), power] += 1 if v == on else -1
    return frozenset((key, value) for key, value in row.items() if value)


def read_table(path):
    columns = ["Z"]
    for t in range(4):
        columns.extend([(t, "isolated", 1), (t, "isolated", 2),
                        (t, "exclusive", 0), (t, "exclusive", 2)])
        columns.extend((t, "absent", a, b) for a, b in combinations(range(3), 2))
        if t:
            columns.extend([(t, "common", 1), (t, "common", 2)])
    records = []
    for line in path.read_text(encoding="ascii").splitlines():
        values = list(map(int, line.split("\t")))
        require(len(values) == len(columns), "wrong column count")
        records.append(dict(zip(columns, values)))
    require(len(records) == 32, "wrong endpoint count")
    return records


def bernstein(key, k, a, left, right):
    """Return coefficients scaled by 60 * 10^6 * 16^5."""
    require(0 <= k <= 5, "unexpected exponent")
    lo, hi = (-10**6, -10**6) if key == "f" else (left.get(key, 0), right.get(key, 0))
    # First expand (lo + (hi-lo)t) * ((a+t)/16)^k in powers of t.
    power = [0] * 7
    for j in range(k + 1):
        c = comb(k, j) * a**(k-j) * 16**(5-k)
        power[j] += lo * c
        power[j+1] += (hi-lo) * c
    # t^j has coefficient C(i,j)/C(6,j) at Bernstein index i >= j.
    return [sum(power[j] * comb(i, j) * (60 // comb(6, j)) for j in range(i + 1))
            for i in range(7)]


def audit(path):
    data = read_table(path)
    graphs = views = 0
    rows = set()
    for N in neighborhoods():
        graphs += 1
        for extension in extensions(N, {i for i in range(5) if len(N[i]) < 5}):
            views += 1
            rows.add(incidences(extension))
    require((graphs, views, len(rows)) == (33, 16643, 6480), "unexpected coverage")
    minimum = None
    for a in range(16):
        cache = {}
        for row in rows:
            coefficients = [0] * 7
            for term, multiplier in row:
                if term not in cache:
                    cache[term] = bernstein(*term, a, data[2*a], data[2*a+1])
                for j, contribution in enumerate(cache[term]):
                    coefficients[j] += multiplier * contribution
            m = min(coefficients)
            require(m >= 0, f"negative coefficient in interval {a}")
            if minimum is None or m < minimum:
                minimum = m
    integral = Fraction(sum(line["Z"] for line in data), 32 * 10**6)
    lower = sum(Fraction(1, (2*j+1)*3**(2*j+1)) for j in range(8))
    require(integral < lower, "integral threshold failed")
    print(f"{graphs} neighborhoods, {views} extensions, {len(rows)} distinct rows")
    print(f"{112 * len(rows)} coefficients, minimum", Fraction(minimum, 60 * 10**6 * 16**5))
    print(f"integral {integral} < {lower} < log(2)/2")


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "usage: independent_regular.py [regular.tsv]")
    audit(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("regular.tsv"))
