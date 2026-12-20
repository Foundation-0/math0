#!/usr/bin/env python3
"""Bridge B1: interval-weighted Davenport constants and q-ary lattices.

Source statement (interval_weighted_davenport_peak, math0 pull request 251):
D_q(G) is the least length that forces a nonempty zero sum with weights in
{+-1, ..., +-(q-1)}.  For R, m >= 2 and q = (m-1) m^(R-1):
    D_q(C_n^R) = R+1 for q <= n < mq,   D_q(C_n^R) = R+2 at n = mq if m^R < q^2.

Map.  A sequence g_1..g_k in (Z/n)^R is the k columns of an R x k matrix A
over Z/n.  Its kernel lattice is L(A) = {a in Z^k : A a = 0 mod n}.  The
sequence has no nonempty weighted zero sum exactly when L(A) has no nonzero
vector of sup norm < q, that is lambda(A) >= q, where lambda is the length of
a shortest nonzero vector of L(A) in the sup norm.  So

    D_q(C_n^R) <= k   <=>   mu(n, R, k) < q,
    mu(n, R, k) := max over A of lambda(A).

In lattice cryptography L(A) is the lattice of the Short Integer Solution
problem with modulus n, and mu(n, R, k) < q says every instance with R
equations and k unknowns has a solution of sup norm below q.

This file shares no code with the study's own verifier.  It computes mu by
exhaustive search (one column is put in a normal form under GL_R(Z/n), the
other columns run over all multisets) and compares with
  (a) the Davenport statement, and
  (b) the Minkowski / Siegel-lemma bound mu <= floor(n^(R/k)).
Exact integer arithmetic only.
"""
import sys
from itertools import product


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def has_free(n, R, k, q):
    """True iff some k vectors in (Z/n)^R admit no nonzero kernel vector of
    sup norm < q.  Depth-first search.  State: the set of all sums
    sum a_i g_i with |a_i| < q over the vectors chosen so far."""
    size = n ** R
    vecs = list(product(range(n), repeat=R))
    index = {v: i for i, v in enumerate(vecs)}

    def add(i, j):
        return index[tuple((x + y) % n for x, y in zip(vecs[i], vecs[j]))]

    def mul(c, i):
        return index[tuple((c * x) % n for x in vecs[i])]

    multiples = [[mul(c, i) for c in range(-(q - 1), q)] for i in range(size)]
    pos = [[multiples[i][q - 1 + c] for c in range(1, q)] for i in range(size)]

    def extend(span, g):
        """Return the new span, or None if g creates a short kernel vector."""
        for m in pos[g]:
            if m in span:
                # c*g = -(element of span) up to sign symmetry of span
                return None
        new = set()
        for m in multiples[g]:
            for s in span:
                new.add(add(s, m))
        return new

    def dfs(span, start, left):
        if left == 0:
            return True
        for g in range(start, size):
            nxt = extend(span, g)
            if nxt is not None and dfs(nxt, g, left - 1):
                return True
        return False

    zero = index[tuple([0] * R)]
    # one column in normal form d*e1 for a divisor d of n (orbits of GL_R(Z/n))
    for d in divisors(n):
        g1 = index[tuple([d % n] + [0] * (R - 1))]
        span = extend({zero}, g1)
        if span is None:
            continue
        if dfs(span, 0, k - 1):
            return True
    return False


def mu(n, R, k):
    """Largest q such that a free sequence exists (0 if none for q = 1)."""
    best = 1  # q = 1 allows no nonzero weight, every sequence is free
    q = 2
    while has_free(n, R, k, q):
        best = q
        q += 1
    return best


def iroot_floor(x, k):
    r = int(round(x ** (1.0 / k)))
    while r ** k > x:
        r -= 1
    while (r + 1) ** k <= x:
        r += 1
    return r


def shortest_sup(n, cols):
    """Sup-norm length of a shortest nonzero kernel vector, by brute force."""
    k = len(cols)
    R = len(cols[0])
    t = 1
    while True:
        for a in product(range(-t, t + 1), repeat=k):
            if max(abs(x) for x in a) != t:
                continue
            if all(sum(a[i] * cols[i][r] for i in range(k)) % n == 0 for r in range(R)):
                return t
        t += 1


def main():
    checks = 0
    # 1. Rank 2: mu(n, 2, 3) for 2 <= n <= 20, against the Davenport statement
    #    and against Minkowski.
    table = {}
    for n in range(2, 21):
        table[n] = mu(n, 2, 3)
        if table[n] > iroot_floor(n * n, 3):
            fail("Minkowski bound violated at n=%d" % n)
        checks += 1
    # Davenport statement, m = 2 (q = 2) and m = 3 (q = 6), R = 2:
    #   D_q = 3 for q <= n < mq  <=> mu(n,2,3) < q
    #   D_q = 4 at n = mq        <=> mu(mq,2,3) >= q
    for m in (2, 3):
        q = (m - 1) * m
        for n in range(q, m * q):
            if not table[n] < q:
                fail("below-peak statement fails at m=%d n=%d" % (m, n))
            checks += 1
        if m * m < q * q:
            if not table[m * q] >= q:
                fail("peak statement fails at m=%d" % m)
            checks += 1
    # 2. Rank 3, m = 2, q = 4: the isolated peak (4, 5, 4) at n = 7, 8, 9.
    peak = {n: has_free(n, 3, 4, 4) for n in (7, 8, 9)}
    if peak != {7: False, 8: True, 9: False}:
        fail("rank-3 peak pattern %r" % peak)
    checks += 3
    # 2b. A rank-2 peak outside the source family (q = 4 is not of the form
    #     (m-1)m): D_4(C_n^2) = 3, 4, 3 at n = 7, 8, 9.
    if not (table[7] < 4 <= table[8] and table[9] < 4):
        fail("rank-2 peak at q=4")
    if has_free(8, 2, 4, 4):
        fail("a free sequence of length 4 at n=8, q=4")
    if shortest_sup(8, [(1, 0), (0, 1), (2, 4)]) != 4:
        fail("rank-2 witness at n=8")
    checks += 3
    # 3. The witness lattice at the peak meets Minkowski's bound exactly.
    w8 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 4)]
    if shortest_sup(8, w8) != 4 or iroot_floor(8 ** 3, 4) != 4:
        fail("witness lattice at n=8")
    w18 = [(1, 0), (0, 1), (2, 6)]
    if shortest_sup(18, w18) != 6 or iroot_floor(18 ** 2, 3) != 6:
        fail("witness lattice at n=18")
    checks += 2
    # 4. Negative controls: damaged witnesses must have a shorter vector.
    if shortest_sup(8, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3)]) >= 4:
        fail("control 1 not rejected")
    if shortest_sup(18, [(1, 0), (0, 1), (2, 5)]) >= 6:
        fail("control 2 not rejected")
    if has_free(9, 3, 4, 4):
        fail("control 3 not rejected")
    checks += 3
    print("mu(n,2,3) for n=2..20:", " ".join("%d:%d" % (n, table[n]) for n in sorted(table)))
    print("Minkowski floor(n^(2/3)):", " ".join("%d:%d" % (n, iroot_floor(n * n, 3)) for n in sorted(table)))
    gap = [n for n in sorted(table) if table[n] < iroot_floor(n * n, 3)]
    print("moduli where the exact value is below Minkowski:", gap)
    print("rank-3 pattern at n=7,8,9 (free length-4 sequence exists):", [peak[n] for n in (7, 8, 9)])
    print("rank-2, q=4: D_4(C_n^2) at n=7,8,9 = 3, 4, 3 (witness at n=8: (1,0),(0,1),(2,4))")
    print("PASS checks=%d" % checks)


if __name__ == "__main__":
    main()
