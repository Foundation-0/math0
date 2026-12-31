#!/usr/bin/env python3
"""verify_extensions.py -- exact certification of the findings beyond the 2 <= d <= 8
classification of generically d-rigid complete multipartite graphs K_{n_1,...,n_k}
(solved-conjectures #3657).

Stdlib only.  Integer arithmetic only (Gaussian elimination over Q on integer rows with
content removal, confirmed modulo two primes).  No floats, no bare asserts: every check
goes through require(), and any failure ends with exit status 1.

Usage:  python3 verify_extensions.py

What is machine-checked here, at explicit deterministic integer frameworks:
  [E1] The four reduced d = 9 exceptions K_{12,6,5}, K_{13,6,5}, K_{14,7,4}, K_{15,7,4}.
       Each satisfies Maxwell and every pair condition, yet its exact rational rigidity
       rank falls short of the generic target dN - C(d+1,2) by exactly F - s, where
       F = (A-d-1)(B-d-1) is the split-stress count of a whole-part split with both sides
       at least d+2 and s = |E| - (dN - C(d+1,2)) is the edge surplus.  The largest
       three-part overlap (Lemma O) excess equals the same deficit.
  [E2] The inherited singleton example K_{10,6,4,1} at d = 9 (exact rank 143 against the
       target 144), which cones the d = 8 exception K_{10,6,4} (exact rank 123 against
       the target 124); both are certified here.
  [E3] K_{17,7,4,4} at d = 13.  Every pair condition holds, every overlap excess over
       subsets of at most three parts is nonpositive, and the tight-split hypothesis of
       Lemma Q fails (the graph is not Maxwell-tight).  The whole-part split 17 + 15
       still forces F = 3 independent stresses against a surplus s = 2, and the exact
       rational rank is 324 against the target 325.  Pairwise + overlap + tight-split
       conditions are therefore jointly insufficient.

Rank logic: the split stresses give generic rank <= target - (F - s) at every affinely
spanning placement, and the explicit framework attains that value over Q (and modulo both
primes), so the generic rank equals the certified value exactly.
"""
import sys
from hashlib import shake_256
from itertools import combinations
from math import comb, gcd, isqrt

PRIMES = (1000003, 1000033)
FAILS = []
NCHECK = [0]


def require(cond, msg):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- exact arithmetic
def prime_by_trial(n):
    if n < 2:
        return False
    f = 2
    while f <= isqrt(n):
        if n % f == 0:
            return False
        f += 1 if f == 2 else 2
    return True


def integer_rank(rows):
    """Rank over Q by Gaussian elimination on integer rows.

    A leading coefficient is cancelled by a nonzero multiple of the incoming row minus a
    multiple of the pivot row, then the tail is divided by its content.  These are
    invertible changes over Q on the retained span, so the pivot count is the exact
    rational rank.  No modular shortcuts and no floating point.
    """
    leaders = {}
    for input_row in rows:
        v = list(input_row)
        j = 0
        while j < len(v):
            if not v[j]:
                j += 1
                continue
            if j not in leaders:
                leaders[j] = v[j:]
                break
            w = leaders[j]
            factor = gcd(w[0], v[j])
            a, b = w[0] // factor, v[j] // factor
            tail = [a * x - b * y for x, y in zip(v[j + 1:], w[1:])]
            content = 0
            for x in tail:
                content = gcd(content, x)
            if content > 1:
                tail = [x // content for x in tail]
            j += 1
            v[j:] = tail
    return len(leaders)


def field_rank(rows, prime):
    """Independent column-pivot rank modulo a prime."""
    A = [[x % prime for x in row] for row in rows]
    rank = 0
    for j in range(len(A[0])):
        pick = None
        for i in range(rank, len(A)):
            if A[i][j]:
                pick = i
                break
        if pick is None:
            continue
        A[rank], A[pick] = A[pick], A[rank]
        inv = pow(A[rank][j], prime - 2, prime)
        unit = [(x * inv) % prime for x in A[rank][j + 1:]]
        rank += 1
        for r in A[rank:]:
            val = r[j]
            if val:
                r[j + 1:] = [(x - val * y) % prime for x, y in zip(r[j + 1:], unit)]
    return rank


# ---------------------------------------------------------------- frameworks
def locations(d, parts, sample):
    """Deterministic integer coordinates in [-128, 127] from a SHAKE-256 stream."""
    payload = repr(("jung-lew-3657-extensions", d, tuple(parts), sample)).encode("ascii")
    raw = shake_256(payload).digest(sum(parts) * d)
    return [tuple(x - 128 for x in raw[j:j + d]) for j in range(0, len(raw), d)]


def cross_edges(parts):
    offset = 0
    for block in parts:
        for v in range(offset, offset + block):
            for u in range(offset):
                yield u, v
        offset += block


def primal_rows(points, edges):
    d = len(points[0])
    rows = []
    for u, v in edges:
        row = [0] * (d * len(points))
        for a in range(d):
            dist = points[u][a] - points[v][a]
            row[u * d + a] = dist
            row[v * d + a] = -dist
        rows.append(row)
    return rows


def exact_rank(d, parts, sample):
    """Exact rational rank of the rigidity matrix, confirmed modulo both primes."""
    points = locations(d, parts, sample)
    edges = list(cross_edges(parts))
    rows = primal_rows(points, edges)
    span = integer_rank([list(p) + [1] for p in points])
    require(span == d + 1, "affine span d=%d %s sample=%d" % (d, parts, sample))
    r = integer_rank(rows)
    for p in PRIMES:
        require(field_rank(rows, p) == r, "field rank d=%d %s p=%d" % (d, parts, p))
    return r, len(edges)


# ---------------------------------------------------------------- structural counts
def cost(parts):
    return sum(comb(a, 2) for a in parts)


def target(d, n):
    return d * n - comb(d + 1, 2)


def pair_tests(d, parts):
    """(a, b, delta, ok) for every pair with effective dimension delta >= 2."""
    n = sum(parts)
    out = []
    for a, b in combinations(parts, 2):
        delta = d - (n - a - b)
        if delta >= 2:
            ok = min(a, b) >= delta + 1 and a + b >= comb(delta + 2, 2)
            out.append((a, b, delta, ok))
    return out


def split_stresses(d, parts):
    """Max of (A-d-1)(B-d-1) over whole-part splits with both sides >= d+2."""
    n = sum(parts)
    bits = 1
    for a in parts:
        bits |= bits << a
    best = 0
    for i in range(d + 2, n - d - 1):
        if bits & (1 << i):
            best = max(best, (i - d - 1) * (n - i - d - 1))
    return best


def overlap_excess(m, sub):
    """cost(sub) minus the Lemma O upper bound, for subsets of at most 3 parts."""
    sizes = [min(m, x) for x in sub]
    upper = sum(comb(a + 1, 2) for a in sizes)
    for a, b in combinations(sizes, 2):
        upper -= comb(1 + max(0, a + b - m), 2)
    if len(sub) == 3:
        upper += comb(1 + max(0, sum(sizes) - 2 * m), 2)
    return cost(sub) - min(upper, comb(m + 1, 2))


def max_excess(m, parts, k):
    return max(overlap_excess(m, sub) for sub in combinations(parts, k))


# ---------------------------------------------------------------- the certificates
# (d, parts, sample, expected exact rank, expected split F, expected max 3-part excess)
E1 = [
    (9, (12, 6, 5), 0, 160, 2, 2),
    (9, (13, 6, 5), 0, 170, 3, 1),
    (9, (14, 7, 4), 0, 178, 4, 2),
    (9, (15, 7, 4), 0, 188, 5, 1),
]


def check_e1():
    for d, parts, sample, expected_rank, expected_f, expected_excess in E1:
        n = sum(parts)
        m = n - d - 1
        b = target(d, n)
        rank, edges = exact_rank(d, parts, sample)
        surplus = edges - b
        f = split_stresses(d, parts)
        tests = pair_tests(d, parts)
        require(cost(parts) <= comb(m + 1, 2), "Maxwell d=%d %s" % (d, parts))
        require(all(t[3] for t in tests), "pair conditions d=%d %s" % (d, parts))
        require(f == expected_f, "split F d=%d %s: %d" % (d, parts, f))
        require(max_excess(m, parts, 2) <= 0, "two-part excess d=%d %s" % (d, parts))
        require(max_excess(m, parts, 3) == expected_excess,
                "three-part excess d=%d %s" % (d, parts))
        require(rank == expected_rank, "exact rank d=%d %s: %d" % (d, parts, rank))
        require(rank == b - (f - surplus),
                "rank equals target - (F - s) d=%d %s" % (d, parts))
        require(expected_excess == f - surplus,
                "O excess equals deficit d=%d %s" % (d, parts))
        print("  [E1] d=%d K%s: edges=%d target=%d surplus=%d F=%d exact rank=%d"
              " (deficit %d), max O excess (2,3 parts)=(%d,%d)"
              % (d, parts, edges, b, surplus, f, rank, b - rank,
                 max_excess(m, parts, 2), max_excess(m, parts, 3)))


def check_e2():
    # K_{10,6,4,1} at d = 9 cones K_{10,6,4} at d = 8; certify both exact ranks.
    for d, parts, sample, expected_rank in [(8, (10, 6, 4), 0, 123),
                                            (9, (10, 6, 4, 1), 0, 143)]:
        n = sum(parts)
        b = target(d, n)
        rank, edges = exact_rank(d, parts, sample)
        tests = pair_tests(d, parts)
        require(cost(parts) <= comb(n - d, 2), "Maxwell d=%d %s" % (d, parts))
        require(all(t[3] for t in tests), "pair conditions d=%d %s" % (d, parts))
        require(rank == expected_rank, "exact rank d=%d %s: %d" % (d, parts, rank))
        require(rank == b - 1, "deficit one d=%d %s" % (d, parts))
        print("  [E2] d=%d K%s: edges=%d target=%d exact rank=%d (deficit 1)"
              % (d, parts, edges, b, rank))


def check_e3():
    d, parts, sample = 13, (17, 7, 4, 4), 0
    n = sum(parts)
    m = n - d - 1
    b = target(d, n)
    rank, edges = exact_rank(d, parts, sample)
    surplus = edges - b
    f = split_stresses(d, parts)
    tests = pair_tests(d, parts)
    require(cost(parts) <= comb(m + 1, 2), "Maxwell d=13 %s" % (parts,))
    require(cost(parts) < comb(m + 1, 2), "not Maxwell-tight d=13 %s" % (parts,))
    require(all(t[3] for t in tests), "pair conditions d=13 %s" % (parts,))
    for k in (1, 2, 3):
        require(max_excess(m, parts, k) <= 0, "overlap excess k=%d d=13" % k)
    require(f == 3, "split F d=13: %d" % f)
    require(surplus == 2, "surplus d=13: %d" % surplus)
    require(f > surplus, "F exceeds surplus d=13")
    require(rank == 324, "exact rank d=13: %d" % rank)
    require(rank == b - (f - surplus), "rank equals target - (F - s) d=13")
    print("  [E3] d=13 K%s: edges=%d target=%d surplus=%d F=%d exact rank=%d"
          " (deficit %d), max O excess (1,2,3 parts)=(%d,%d,%d)"
          % (parts, edges, b, surplus, f, rank, b - rank,
             max_excess(m, parts, 1), max_excess(m, parts, 2), max_excess(m, parts, 3)))


def main():
    print("verify_extensions: exact higher-dimensional certificates (d=9 exceptions,")
    print("  inherited K_{10,6,4,1}, and K_{17,7,4,4} at d=13)")
    for p in PRIMES:
        require(prime_by_trial(p), "prime %d" % p)
    check_e1()
    check_e2()
    check_e3()
    print("checks:", NCHECK[0], "failures:", len(FAILS))
    if FAILS:
        print("RESULT: FAIL")
        raise SystemExit(1)
    print("RESULT: PASS")


if __name__ == "__main__":
    main()
