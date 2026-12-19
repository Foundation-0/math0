"""Exact finite identity and inequality checks for ANALYSIS.md and UPPER.md."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from pathlib import Path
import json


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def support_test():
    starts = ((1,), (1, 2), (1, 2, 4))
    for d in range(1, 20):
        bounds = [max((d//v)*((v+1)//3) for v in range(1, d+1) if d % v == 0),
                  d//3, d//3 - int(d >= 7 and d % 3 == 1)]
        best = [0, 0, 0]
        # A forbidden subset stays forbidden in any superset.
        def grow(u, sums, begin):
            fits = [not any((x+a) % d in sums for x in u for a in old)
                    for old in starts]
            if not fits[0]:
                return
            for i in range(3):
                if fits[i]:
                    best[i] = max(best[i], len(u))
            for x in range(begin, d):
                v = u + (x,)
                grow(v, sums | {(x+y) % d for y in v}, x+1)
        grow((), set(), 0)
        require(best == bounds, ("support bound", d, best, bounds))
    print("SUPPORT_MAXIMA=57")


def blocked_prefix():
    marks = (1, 2, 4, 9, 31)
    diffs = sorted(y-x for x, y in combinations(marks, 2))
    require(diffs == [1, 2, 3, 5, 7, 8, 22, 27, 29, 30], "prefix")
    # T^3=bT+c, coefficients in Z[b,c] stored at monomials (i,j).
    coeff = [Counter(), Counter(), Counter({(0, 0): 1})]
    for n in range(3, 31):
        c = Counter({(i+1, j): v for (i, j), v in coeff[n-2].items()})
        c.update({(i, j+1): v for (i, j), v in coeff[n-3].items()})
        coeff.append(c)
    require(coeff[3] == Counter(), "cubic")
    require(coeff[8] == Counter({(3, 0): 1, (0, 2): 1}), "eighth")
    require(sum(v*(-1)**(i+j) for (i, j), v in coeff[30].items()) == 1, "30th")
    print("BLOCKED_PREFIX=1,2,4,9,31")


def audit_small():
    rows = json.loads(Path(__file__).with_name("results.json").read_text())["small"]
    for row in rows:
        m = row["M"]
        b = row["X"][len(row["A"]):]
        k = len(b)
        pairs = Counter(x+y for x in b for y in b)
        triples = Counter(x+y-z for x, y, z in product(b, repeat=3))
        require(sum(t*t for t in pairs.values()) == 2*k*k-k, "fourth moment")
        for a in range(1, m+1):
            require(triples[a] == sum(pairs[z+a] for z in b), "triple frequency")
            require(a not in row["A"] or triples[a] == 0, "prescribed exception")
            total = sum(1 <= x+y-a <= m for x, y in product(range(1, m+1), repeat=2))
            require(2*total == 2*m*m-a*(a-1)-(m-a)*(m-a+1), "interval triple model")
            h = a
            conv = Counter(x+i for x in b for i in range(1, h+1))
            energy = sum(v*v for v in conv.values())
            require((k*h)**2 <= (m+h)*energy and energy <= k*h+h*(h-1), "smoothing")
            d = a
            residues = {x % d for x in b}
            require((k*h)**2 <= len(residues)*((m+d-1)//d+h)*(k*h+h*(h-1)),
                    "periodic support")
    print("ENERGY_AND_TRIPLES_ROWS=" + str(len(rows)))


def forest():
    instances = 0
    # Enumerate every nonempty Sidon subset of [2,21].
    def grow(b, diffs):
        nonlocal instances
        for z in range(b[-1]+1 if b else 2, 22):
            new = {z-x for x in b}
            if new & diffs:
                continue
            v = b + (z,)
            grow(v, diffs | new)
            for a in range(1, min(v)):
                edges = [frozenset((x, y, x+y-a)) for x, y in combinations_with_replacement(v, 2)
                         if x+y-a in v]
                if not edges:
                    continue
                instances += 1
                # In a forest a leaf can be matched with its sole neighbor.
                live = set(range(len(edges)))
                pairs = 0
                while live:
                    for i in sorted(live):
                        adjacent = {j for j in live if i != j and edges[i] & edges[j]}
                        if len(adjacent) <= 1:
                            live.remove(i)
                            live -= adjacent
                            pairs += len(adjacent)
                            break
                    else:
                        raise ArithmeticError("cycle")
                cover = next(r for r in range(len(v)+1) if any(
                    all(e.intersection(u) for e in edges) for u in combinations(v, r)))
                require(cover == len(edges)-pairs, "forest formula")
    grow((), set())
    print("FOREST_NONEMPTY_CASES=" + str(instances))


def weight_bounds():
    # In units where x+y and T are unnormalized integers, verify both
    # marginal profiles by exact polynomial integration on a rational grid.
    for length in range(1, 40):
        for t in range(length):
            d = length-t
            for x in range(length+1):
                w = max(d-x, 0)
                p = 2*(x*w+Q(w*w, 2))
                z = max(x-t, 0)
                h = z*z
                require(p == max(d*d-x*x, 0) and p+h <= d*d, "profile")
            require(Q(2*d**3, 3) + Q(d**3, 3) == d**3, "role totals")
            require((Q(2*length+t, 3)+Q(d, 25))**2 <= Q(length*(length+t), 2),
                    "chord")
            for k in range(1, 33):
                require(4*Q(d, length*k) <= (Q(d, 25*length)+Q(25, k))**2,
                        "square completion")
    print("RATIONAL_PROFILE_WINDOWS=780")


if __name__ == "__main__":
    support_test()
    blocked_prefix()
    audit_small()
    forest()
    weight_bounds()
    print("STRUCTURE_CHECK=PASS")
