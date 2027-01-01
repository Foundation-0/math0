#!/usr/bin/env python3
"""Bridge B4: maximum frustration of clique books and Ising ground states.

Source statements (math0 pull requests 219, 244, 256).  For a signed graph,
l(sigma) is the least number of negative edges over all vertex switchings and
F(G) is the maximum of l over all signings.
    F(K3 v (n K1 + m K2)) = floor((6 + 3n + 10m)/4)
    F(K4 v (m K1 + n K2)) = floor((24 + 10m + 25n)/8) - [(m,n) in E]
    F(K5 v m K1)          = floor((80 + 25m)/16) - [m mod 16 in {0,11} or m in {4,9}]
with E = {(4t,0)} u {(0,8t), t>=1} u {(1,8t+7)} u {(0,2),(1,6),(2,5),(3,2),(4,8)}.

Map.  Put a spin s_v = +-1 on each vertex and a coupling J_e = +-1 on each
edge (J_e = -1 exactly on the negative edges).  The Ising energy is
H(s) = - sum_e J_e s_u s_v.  Switching a vertex is the gauge change
s_v -> -s_v, and the number of unsatisfied bonds at s is the number of
negative edges after switching.  So the ground-state energy is
    E0(J) = -|E| + 2 l(J)
and F(G) gives the highest ground-state energy any +-1 bond disorder on G can
force: max_J E0(J) = -|E| + 2 F(G).  For the all-negative signing this is
|E| minus the maximum cut.  A clique book is a small cluster of central spins
(the spine) coupled to many separate groups of bath spins (the pages).

This file recomputes F in two ways that share no code with the studies:
  (1) raw enumeration of every coupling pattern up to gauge and every spin
      state, for the small graphs;
  (2) conditioning on the spine spins, where the pages decouple, for more
      pages.  (1) and (2) are compared wherever both run.
Integers only.
"""
import sys
from itertools import product


def fail(msg):
    print("FAIL " + msg)
    sys.exit(1)


def book_edges(r, singles, pairs):
    edges = [(i, j) for i in range(r) for j in range(i + 1, r)]
    v = r
    for _ in range(singles):
        edges += [(i, v) for i in range(r)]
        v += 1
    for _ in range(pairs):
        edges += [(i, v) for i in range(r)] + [(i, v + 1) for i in range(r)] + [(v, v + 1)]
        v += 2
    return v, edges


def raw_max_frustration(nv, edges):
    """max over couplings of min over spin states of the number of
    unsatisfied bonds.  Couplings on the star at vertex 0 are gauged to +1."""
    star = [k for k, (i, j) in enumerate(edges) if i == 0]
    free = [k for k, (i, j) in enumerate(edges) if i != 0]
    if len(star) != nv - 1:
        fail("vertex 0 is not adjacent to all")
    cuts = []
    for s in range(1 << (nv - 1)):
        spins = [0] + [(s >> b) & 1 for b in range(nv - 1)]
        mask = 0
        for k, (i, j) in enumerate(edges):
            if spins[i] != spins[j]:
                mask |= 1 << k
        cuts.append(mask)
    best = -1
    for f in range(1 << len(free)):
        neg = 0
        for b, k in enumerate(free):
            if (f >> b) & 1:
                neg |= 1 << k
        low = min((neg ^ c).bit_count() for c in cuts)
        if low > best:
            best = low
    return best


def spine_states(r):
    return [(0,) + t for t in product((0, 1), repeat=r - 1)]


def _translations(r, states):
    """Index permutations of the spine states under x -> x xor y."""
    pos = {x: i for i, x in enumerate(states)}
    perms = []
    for y in states:
        perms.append([pos[tuple(a ^ b for a, b in zip(x, y))] for x in states])
        # y has first entry 0, so the image again has first entry 0
    return perms


def _prune(vs):
    """Drop vectors that are entrywise at most some other vector: they can
    never give a larger minimum after adding a common vector."""
    vs = sorted(set(vs), key=lambda v: (-sum(v), v))
    kept = []
    for v in vs:
        dominated = False
        for u in kept:
            ok = True
            for a, b in zip(u, v):
                if a < b:
                    ok = False
                    break
            if ok:
                dominated = True
                break
        if not dominated:
            kept.append(v)
    return kept


def _sums(base, count, size):
    out = [tuple([0] * size)]
    for _ in range(count):
        out = _prune([tuple(a + b for a, b in zip(f, v)) for f in out for v in base])
    return out


def conditioned_max_frustration(r, singles, pairs):
    """Condition on the spine spins.  Each page then contributes its own
    minimum, a vector indexed by the spine state.  Maximise the minimum entry
    of core + sum of page vectors over all choices of couplings."""
    states = spine_states(r)
    size = len(states)
    perms = _translations(r, states)
    sp_edges = [(i, j) for i in range(r) for j in range(i + 1, r)]
    cores = set()
    for sg in product((0, 1), repeat=len(sp_edges)):
        vec = tuple(sum(sg[k] ^ x[i] ^ x[j] for k, (i, j) in enumerate(sp_edges)) for x in states)
        # one representative per gauge class: the page sets below are closed
        # under the same relabelling of spine states
        cores.add(max(tuple(vec[q] for q in perm) for perm in perms))
    single_vecs = set()
    for tau in product((0, 1), repeat=r):
        vec = []
        for x in states:
            w = sum(a ^ b for a, b in zip(tau, x))
            vec.append(min(w, r - w))
        single_vecs.add(tuple(vec))
    pair_vecs = set()
    if pairs:
        for tau1 in product((0, 1), repeat=r):
            for tau2 in product((0, 1), repeat=r):
                for eps in (0, 1):
                    vec = []
                    for x in states:
                        w1 = sum(a ^ b for a, b in zip(tau1, x))
                        w2 = sum(a ^ b for a, b in zip(tau2, x))
                        vec.append(min((w1 if t1 == 0 else r - w1) + (w2 if t2 == 0 else r - w2) + (eps ^ t1 ^ t2)
                                       for t1 in (0, 1) for t2 in (0, 1)))
                    pair_vecs.add(tuple(vec))
    a_sums = _sums(_prune(single_vecs), singles, size)
    b_sums = _sums(_prune(pair_vecs), pairs, size) if pairs else [tuple([0] * size)]
    best = -1
    for c in cores:
        for a in a_sums:
            ca = tuple(x + y for x, y in zip(c, a))
            if min(ca) + max(max(b) for b in b_sums) <= best:
                continue
            for b in b_sums:
                low = min(x + y for x, y in zip(ca, b))
                if low > best:
                    best = low
    return best


def formula_k3(n, m):
    return (6 + 3 * n + 10 * m) // 4


EXC = {(0, 2), (1, 6), (2, 5), (3, 2), (4, 8)}


def formula_k4(m, n):
    exc = (n == 0 and m % 4 == 0) or (m == 0 and n >= 8 and n % 8 == 0) or (m == 1 and n % 8 == 7) or (m, n) in EXC
    return (24 + 10 * m + 25 * n) // 8 - (1 if exc else 0)


def formula_k5(m):
    exc = (m % 16 in (0, 11)) or m in (4, 9)
    return (80 + 25 * m) // 16 - (1 if exc else 0)


def main():
    checks = 0
    # (1) raw enumeration against (2) conditioning and against the formulas
    raw_cases = [(3, 0, 0), (3, 2, 0), (3, 0, 1), (3, 1, 1), (3, 3, 1), (3, 0, 2), (3, 5, 0),
                 (4, 0, 0), (4, 1, 0), (4, 2, 0), (4, 3, 0), (4, 0, 1), (4, 1, 1),
                 (5, 0, 0), (5, 1, 0), (5, 2, 0)]
    for r, a, b in raw_cases:
        nv, edges = book_edges(r, a, b)
        raw = raw_max_frustration(nv, edges)
        cond = conditioned_max_frustration(r, a, b)
        if r == 3:
            want = formula_k3(a, b)
        elif r == 4:
            want = formula_k4(a, b)
        else:
            want = formula_k5(a)
        if not (raw == cond == want):
            fail("r=%d pages=(%d,%d): raw %d, conditioned %d, formula %d" % (r, a, b, raw, cond, want))
        checks += 1
    # (2) conditioning alone, further out, including the exceptional points
    rows = []
    for n in range(0, 9):
        for m in range(0, 5):
            got = conditioned_max_frustration(3, n, m)
            if got != formula_k3(n, m):
                fail("K3 book n=%d m=%d: %d vs %d" % (n, m, got, formula_k3(n, m)))
            checks += 1
    for m in range(0, 9):
        for n in range(0, 3):
            if n > 0 and m > 6:
                continue
            got = conditioned_max_frustration(4, m, n)
            if got != formula_k4(m, n):
                fail("K4 book m=%d n=%d: %d vs %d" % (m, n, got, formula_k4(m, n)))
            nv, edges = book_edges(4, m, n)
            rows.append((m, n, len(edges), got, -len(edges) + 2 * got))
            checks += 1
    for m in range(0, 6):
        got = conditioned_max_frustration(5, m, 0)
        if got != formula_k5(m):
            fail("K5 book m=%d: %d vs %d" % (m, got, formula_k5(m)))
        checks += 1
    # negative controls: the plain floor without the exceptions must fail
    if conditioned_max_frustration(4, 4, 0) == (24 + 40) // 8:
        fail("control: (4,0) should be an exception")
    if conditioned_max_frustration(5, 4, 0) == (80 + 100) // 16:
        fail("control: K5 with 4 pages should be an exception")
    if conditioned_max_frustration(4, 0, 2) == (24 + 50) // 8:
        fail("control: (0,2) should be an exception")
    if conditioned_max_frustration(4, 3, 2) == (24 + 30 + 50) // 8:
        fail("control: (3,2) should be an exception")
    if conditioned_max_frustration(4, 8, 0) == (24 + 80) // 8:
        fail("control: (8,0) should be an exception")
    checks += 5
    print("K4 spine, m single pages, n pair pages: bonds, F, highest ground-state energy")
    for r in rows:
        print("m=%d n=%d  bonds=%d  F=%d  maxE0=%d" % r)
    print("PASS checks=%d" % checks)


if __name__ == "__main__":
    main()
