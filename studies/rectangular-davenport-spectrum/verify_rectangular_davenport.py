"""Exact oracle for the three-support Davenport spectrum of centred integer rectangles.

Part 1 (gcd criterion). For every rectangle 2 <= m <= 7, m <= n <= 8 it enumerates all
triples of distinct points of the box, keeps rank-two triples with all cross determinants
of one strict sign, takes the length |a+b+c| / gcd(a,b,c) and collects every length
> 4mn - 2m. This uses the gcd reduction (the same reduction the Lean file proves as
`minimal3_bezout`), so it tests the corner-area / coprimality part of the theorem only.
Collinear triples are skipped here; they are covered by part 2 and by Lean.

Part 2 (direct definition, no gcd shortcut). For (m, n) in DIRECT_CASES it enumerates every
triple of distinct points (collinear triples and triples containing the origin included),
finds all non-negative integer solutions of a1 v1 + a2 v2 + a3 v3 = 0 with every entry
<= 2mn, keeps the componentwise-minimal ones (no smaller non-zero solution below them)
that have all three multiplicities positive, and compares max length with 4mn - delta(m,n).
The cap 2mn is not a restriction: a minimal rank-two solution is (D1,D2,D3)/g with
|D_i| <= 2mn, and a minimal collinear one has entries below 2n.

Part 3 (negative controls). Each mutation of the criterion (drop one gcd condition, change
the bound i*j <= 2m-1 down by one, swap m and n in two gcds, shift the length by one) is compared with
the part 1 data; the oracle must reject every mutation on at least one rectangle.

This is a finite check on the stated range. It does not prove the theorem for larger boxes;
that is the Lean file's job.
"""
from itertools import combinations, product
from math import gcd

DIRECT_CASES = [(2, 2), (2, 3), (3, 3), (2, 4), (3, 4), (2, 5)]


def check(actual, claim):
    if claim != actual:
        raise RuntimeError((actual, claim))


def predicted_spectrum(m, n, drop=None, bound_shift=0, length_shift=0, swap=False):
    top = 4 * m * n
    out = set()
    for i in range(1, 2 * m + 2):
        for j in range(1, 2 * m + 2):
            if i * j > 2 * m - 1 + bound_shift:
                continue
            conds = [gcd(i, m) == 1, gcd(j, n) == 1, gcd(2 * m - i, 2 * n - j) == 1]
            if swap:
                conds[:2] = [gcd(i, n) == 1, gcd(j, m) == 1]
            if drop is not None:
                conds[drop] = True
            if all(conds):
                out.add(top - i * j + length_shift)
    return out


def delta(m, n):
    best = None
    for i in range(1, 4 * m * n):
        for j in range(1, 4 * m * n):
            if gcd(i, m) == gcd(j, n) == gcd(2 * m - i, 2 * n - j) == 1:
                if best is None or i * j < best:
                    best = i * j
    return best


def direct_max_length(m, n):
    """Maximum length of a minimal zero-sum triple on three distinct points, from the definition."""
    cap = 2 * m * n
    pts = list(product(range(-m, m + 1), range(-n, n + 1)))
    best = 0
    for tri in combinations(pts, 3):
        tri = sorted(tri, key=lambda p: p != (0, 0))  # put a non-zero vector last
        (x1, y1), (x2, y2), (x3, y3) = tri
        k = 0 if x3 != 0 else 1
        c1, c2, c3 = (x1, x2, x3) if k == 0 else (y1, y2, y3)
        sols = []
        for a1 in range(cap + 1):
            for a2 in range(cap + 1):
                num = -(a1 * c1 + a2 * c2)
                if num % c3:
                    continue
                a3 = num // c3
                if not 0 <= a3 <= cap:
                    continue
                if a1 * x1 + a2 * x2 + a3 * x3 == 0 and a1 * y1 + a2 * y2 + a3 * y3 == 0 \
                        and (a1, a2, a3) != (0, 0, 0):
                    sols.append((a1, a2, a3))
        for s in sols:
            if min(s) <= 0:
                continue
            if any(t != s and all(t[q] <= s[q] for q in range(3)) for t in sols):
                continue
            best = max(best, sum(s))
    return best


cases = triples = 0
data = {}
for m in range(2, 8):
    for n in range(m, 9):
        top = 4 * m * n
        seen = set()
        for (x, u), (y, v), (z, w) in combinations(product(range(-m, m + 1), range(-n, n + 1)), 3):
            triples += 1
            a, b, c = y * w - z * v, z * u - x * w, x * v - y * u
            if min(a, b, c) > 0 or max(a, b, c) < 0:
                length = abs(a + b + c) // gcd(a, b, c)
                if length > top - 2 * m:
                    seen.add(length)
        check(seen, {k for k in predicted_spectrum(m, n) if k > top - 2 * m})
        check(top - 2 * m + 1 in seen, True)
        data[(m, n)] = seen
        cases += 1

direct = 0
for m, n in DIRECT_CASES:
    got = direct_max_length(m, n)
    check(got, 4 * m * n - delta(m, n))
    direct += 1

MUTATIONS = {
    "drop gcd(i,m)": dict(drop=0),
    "drop gcd(j,n)": dict(drop=1),
    "drop gcd(2m-i,2n-j)": dict(drop=2),
    "bound ij<=2m-2": dict(bound_shift=-1),
    "swap m,n in the first two gcds": dict(swap=True),
    "length shifted by +1": dict(length_shift=1),
}
rejected = 0
for name, kw in MUTATIONS.items():
    hit = 0
    for (m, n), seen in data.items():
        top = 4 * m * n
        mutated = {k for k in predicted_spectrum(m, n, **kw) if k > top - 2 * m}
        if mutated != seen:
            hit += 1
    if hit == 0:
        raise RuntimeError("mutation not detected: " + name)
    rejected += 1

print(cases, triples, direct, rejected)
