#!/usr/bin/env python3
"""Union-closed family exact checks. Integers and Fractions only. Every failure raises."""
from fractions import Fraction
from itertools import combinations
from math import comb


def need(ok, msg):
    if not ok:
        raise RuntimeError("FAIL " + msg)


def mask(s):
    return sum(1 << (int(c) - 1) for c in s if c != "0")


def closed(fam):
    st = set(fam)
    return all((a | b) in st for a in fam for b in fam)


def freqs(fam, n):
    return [sum(a >> i & 1 for a in fam) for i in range(n)]


def partitions(n, lo):
    if n == 0:
        yield ()
    for p in range(lo, n + 1):
        for r in partitions(n - p, p):
            yield (p,) + r


def block_family(parts):
    fam, off = [0], 0
    for p in parts:
        b = ((1 << p) - 1) << off
        off += p
        fam += [a | b for a in fam]
    return fam


def block_type(fam, n):
    """Sorted atom sizes if fam is the family of all unions of blocks partitioning [n], else None."""
    atoms = [a for a in fam if a and not any(b and b != a and b & a == b for b in fam)]
    if sum(a.bit_count() for a in atoms) != n or any(a & b for a, b in combinations(atoms, 2)):
        return None
    span = {0}
    for a in atoms:
        span |= {x | a for x in span}
    return tuple(sorted(a.bit_count() for a in atoms)) if span == set(fam) else None


def brute(n, k, with_empty):
    """All union-closed families on [n] containing [n], nonempty sizes >= k. Yields families."""
    pool = [a for a in range(1, (1 << n) - 1) if a.bit_count() >= k]
    pool.sort(key=lambda a: -a.bit_count())
    base = [(1 << n) - 1] + ([0] if with_empty else [])

    def go(i, fam, st):
        if i == len(pool):
            yield fam
            return
        yield from go(i + 1, fam, st)
        a = pool[i]
        # decreasing size: every proper union a | b was decided earlier
        if all((a | b) in st or (a | b) == a for b in fam):
            yield from go(i + 1, fam + [a], st | {a})
    yield from go(0, base, frozenset(base))


# 1. Upper layers {S : |S| >= k}: closure, counts and closed forms
for n in range(3, 10):
    for k in range(1, n + 1):
        fam = [a for a in range(1 << n) if a.bit_count() >= k]
        need(len(fam) == sum(comb(n, j) for j in range(k, n + 1)), "layer card")
        need(set(freqs(fam, n)) == {sum(comb(n - 1, j) for j in range(k - 1, n))}, "layer freq")
        if n <= 7:
            need(closed(fam), "layer closure")
want = {5: Fraction(11, 16), 6: Fraction(13, 21), 7: Fraction(19, 33), 8: Fraction(40, 73)}
for n in range(3, 200):
    g = Fraction(2 ** (n - 1) - n, 2 ** n - 1 - n - comb(n, 2))
    need(g > Fraction(1, 2) and (n not in want or g == want[n]), "closed form")
print("PASS upper layer k=3: g(n) = (2^(n-1)-n)/(2^n-1-n-C(n,2)); g(5..8) = 11/16 13/21 19/33 40/73")

# 2. Independent brute-force minima, empty set absent
for n, k in ((3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 3), (5, 4)):
    best, tot = None, 0
    for fam in brute(n, k, False):
        tot += 1
        r = Fraction(max(freqs(fam, n)), len(fam))
        best = r if best is None or r < best else best
    top = Fraction(sum(comb(n - 1, j) for j in range(k - 1, n)), sum(comb(n, j) for j in range(k, n + 1)))
    need(best == top, "minimum %d %d" % (n, k))
    print("PASS brute f_min(%d,%d) = %s over %d families" % (n, k, best, tot))

# 3. Independent brute-force half-tight classification, empty set allowed
for n, k in ((3, 1), (4, 1), (5, 3)):
    types, tot = set(), 0
    for fam in brute(n, k, True):
        tot += 1
        if 2 * max(freqs(fam, n)) == len(fam):
            t = block_type(fam, n)
            need(t is not None, "tight family is not a block algebra")
            types.add(t)
        need(2 * max(freqs(fam, n)) >= len(fam), "Frankl")
    need(types == set(partitions(n, k)), "tight types")
    print("PASS brute tight n=%d min>=%d: %d block types, %d families" % (n, k, len(types), tot))

# 4. Engine output (transcribed) for n=8, min nonempty size >= 2: seven classes
T8 = """0 12345678
0 234567 18 12345678
0 34567 128 12345678
0 4567 1238 12345678
0 3456 27 234567 18 134568 1278 12345678
0 456 237 234567 18 14568 12378 12345678
0 45 36 3456 27 2457 2367 234567 18 1458 1368 134568 1278 124578 123678 12345678"""
got = set()
for line in T8.split("\n"):
    fam = [mask(s) for s in line.split()]
    need(closed(fam) and set(freqs(fam, 8)) == {len(fam) // 2}, "T8 tight")
    got.add(block_type(fam, 8))
need(got == set(partitions(8, 2)) and len(got) == 7, "T8 types")
for n in range(1, 9):
    for p in partitions(n, 1):
        fam = block_family(p)
        need(closed(fam) and set(freqs(fam, n)) == {len(fam) // 2}, "block family")
print("PASS n=8 engine list equals partitions of 8 into parts >= 2:", sorted(got))
print("PASS partition counts p(6),p(7),p(8) =", *[len(list(partitions(n, 1))) for n in (6, 7, 8)])
print("ALL PASS")
