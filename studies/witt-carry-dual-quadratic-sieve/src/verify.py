#!/usr/bin/env python3
"""Independent verifier.  Shares no code with dual_sieve.py or exotic.py.

Exact integer arithmetic only, standard library only, deterministic output.

Part A (dual side, direct carry).  For every dual tensor L of a small shape, find the
singular locus by testing the three contraction conditions on every tuple of nonzero
vectors (no projective normalisation: all p^n - 1 nonzero vectors per mode), compute
a basis of the relation space K(L), and for each basis vector evaluate the carry
pairing straight from its definition, <L, (sum_a x_a t~_a) / p> mod p, using integer
lifts in {p, ..., 2p - 1} (the sieve uses 0..p-1).  Because the pairing is additive on
K(L) (Lean: carry_pairing_linear, phi_congr), zero on a basis means zero on K(L).
The verdict count and two structural counts are compared with the sieve receipt.

Part B (primal side, no dual tensors).  Enumerate every cancelling multiset of
distinct nonzero rank-one tensors exactly once and test kappa(U) in T(U) by a
rank computation over F_p.  Canonical representatives: modes 0..d-2 contribute
one projective vector (first nonzero coordinate 1) per nonzero scalar class and
the last mode contributes all p^n - 1 nonzero vectors, which is a bijection
with the nonzero rank-one tensors over F_p.  For each delta the first delta - 1
indices are chosen with replacement in non-decreasing order and the final
tensor is forced to be the negative of their sum, found by dictionary lookup
and kept only when its index continues the non-decreasing order, so every
cancelling multiset is enumerated exactly once with no sampling.

Part C (order-2 and Delta <= 3 theorems).  Random cancelling tuples built to cancel
(matrices for every Delta; order 3 with Delta = 2, 3) over p = 2, 3, 5, 7, tested by
the same primal rank test.
"""

import itertools
import random
import sys


class VerifyError(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise VerifyError(msg)


def nonzero_vectors(n, p):
    return [v for v in itertools.product(range(p), repeat=n) if any(v)]


def flat_index(idx, shape):
    r = 0
    for i, n in zip(idx, shape):
        r = r * n + i
    return r


def tensor_of(vecs, shape):
    """Flat rank-one tensor x_1 o ... o x_d (exact integers)."""
    out = []
    for idx in itertools.product(*[range(n) for n in shape]):
        v = 1
        for m, i in enumerate(idx):
            v *= vecs[m][i]
        out.append(v)
    return out


def contraction_vanishes(L, shape, vecs, keep, p):
    """Does L contracted with vecs on every mode except `keep` vanish mod p?"""
    for e in range(shape[keep]):
        s = 0
        for idx in itertools.product(*[range(n) for n in shape]):
            if idx[keep] != e:
                continue
            v = L[flat_index(idx, shape)]
            if v:
                for m, i in enumerate(idx):
                    if m != keep:
                        v *= vecs[m][i]
                s += v
        if s % p:
            return False
    return True


def rank_mod(rows, p):
    A = [list(r) for r in rows]
    rank = 0
    ncols = len(A[0]) if A else 0
    for col in range(ncols):
        piv = next((k for k in range(rank, len(A)) if A[k][col] % p), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], p - 2, p)
        A[rank] = [(x * inv) % p for x in A[rank]]
        for k in range(len(A)):
            if k != rank and A[k][col] % p:
                f = A[k][col]
                A[k] = [(x - f * y) % p for x, y in zip(A[k], A[rank])]
        rank += 1
    return rank


def null_space(cols, p):
    """Basis of {x : sum_a x_a cols[a] = 0} over F_p (cols are vectors)."""
    m = len(cols)
    if m == 0:
        return []
    N = len(cols[0])
    # augment: row-reduce the m x (N + m) matrix [cols | I]
    A = [list(c) + [1 if b == a else 0 for b in range(m)] for a, c in enumerate(cols)]
    rank = 0
    for col in range(N):
        piv = next((k for k in range(rank, m) if A[k][col] % p), None)
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], p - 2, p)
        A[rank] = [(x * inv) % p for x in A[rank]]
        for k in range(m):
            if k != rank and A[k][col] % p:
                f = A[k][col]
                A[k] = [(x - f * y) % p for x, y in zip(A[k], A[rank])]
        rank += 1
    return [row[N:] for row in A[rank:]]


def part_a(shape, p, limit_duals=None):
    d = len(shape)
    N = 1
    for n in shape:
        N *= n
    vecs = [nonzero_vectors(n, p) for n in shape]
    hits = 0
    nonzero_k = 0
    max_sigma_proj = 0
    count = 0
    for L in itertools.product(range(p), repeat=N):
        L = list(L)
        count += 1
        sig = []
        for tup in itertools.product(*vecs):
            if all(contraction_vanishes(L, shape, tup, m, p) for m in range(d)):
                sig.append(tup)
        # projective count: each projective point appears (p-1)^d times
        proj = len(sig) // ((p - 1) ** d)
        need(proj * (p - 1) ** d == len(sig), "singular locus not a union of scalings")
        max_sigma_proj = max(max_sigma_proj, proj)
        # keep one representative per projective point (lex-smallest scaling)
        reps = {}
        for tup in sig:
            key = tuple(tuple(sorted((tuple((c * x) % p for x in v)) for c in range(1, p))[0])
                        for v in tup)
            reps.setdefault(key, tup)
        pts = [reps[k] for k in sorted(reps)]
        cols = [[x % p for x in tensor_of(t, shape)] for t in pts]
        basis = null_space(cols, p)
        if basis:
            nonzero_k += 1
        for x in basis:
            S = [0] * N
            for a, xa in enumerate(x):
                if xa:
                    lifted = [[c + p for c in v] for v in pts[a]]
                    t = tensor_of(lifted, shape)
                    for r in range(N):
                        S[r] += xa * t[r]
            need(all(s % p == 0 for s in S), "basis vector is not cancelling")
            pairing = sum(L[r] * (S[r] // p) for r in range(N)) % p
            if pairing:
                hits += 1
                break
        if limit_duals is not None and count >= limit_duals:
            break
    return count, max_sigma_proj, nonzero_k, hits


def carry_in_tangent(terms, shape, p, lift_shift):
    """terms: list of tuples of vectors over F_p (entries 0..p-1).  Returns True iff
    kappa(U) lies in T(U), where kappa uses integer lifts entry + lift_shift."""
    d = len(shape)
    N = 1
    for n in shape:
        N *= n
    S = [0] * N
    for t in terms:
        lifted = [[c + lift_shift for c in v] for v in t]
        tt = tensor_of(lifted, shape)
        for r in range(N):
            S[r] += tt[r]
    need(all(s % p == 0 for s in S), "tuple does not cancel")
    kappa = [(s // p) % p for s in S]
    gens = []
    for t in terms:
        for m in range(d):
            for e in range(shape[m]):
                unit = [1 if i == e else 0 for i in range(shape[m])]
                g = tensor_of(list(t[:m]) + [unit] + list(t[m + 1:]), shape)
                gens.append([x % p for x in g])
    if not gens:
        return not any(kappa)
    return rank_mod(gens, p) == rank_mod(gens + [kappa], p)


def proj_reps(n, p):
    """One representative per nonzero scalar class of F_p^n: the unique
    vector whose first nonzero coordinate equals 1."""
    out = []
    for v in itertools.product(range(p), repeat=n):
        first = next((x for x in v if x), 0)
        if first == 1:
            out.append(v)
    return out


def part_b(shape, p, max_delta):
    d = len(shape)
    mode_vecs = [proj_reps(n, p) for n in shape[:-1]]
    mode_vecs.append(nonzero_vectors(shape[-1], p))
    pts = [tup for tup in itertools.product(*mode_vecs)]
    N = 1
    for n in shape:
        N *= n
    flat = [tuple(x % p for x in tensor_of(t, shape)) for t in pts]
    # exact bijection with the distinct nonzero rank-one tensors over F_p
    need(len(set(flat)) == len(pts), "rank-one representatives are not distinct")
    by_vec = {}
    for idx, f in enumerate(flat):
        by_vec[f] = idx
    tested = 0
    bad = 0
    for delta in range(2, max_delta + 1):
        for combo in itertools.combinations_with_replacement(range(len(pts)), delta - 1):
            need_vec = tuple((-sum(flat[a][r] for a in combo)) % p for r in range(N))
            last = by_vec.get(need_vec)
            if last is None or last < combo[-1]:
                continue
            tested += 1
            terms = [pts[a] for a in combo] + [pts[last]]
            if not carry_in_tangent(terms, shape, p, p):
                bad += 1
    return tested, bad


def part_c(rng):
    lines = []
    for p in (2, 3, 5, 7):
        bad = 0
        tested = 0
        # matrices: build U V^T = 0 mod p by taking V's columns in the left kernel
        for _ in range(60):
            n1 = 1 + rng.randrange(4)
            n2 = 1 + rng.randrange(4)
            delta = 1 + rng.randrange(6)
            r = rng.randrange(min(n1, delta) + 1)
            # U = A B with A (n1 x r), B (r x delta); V^T rows orthogonal to B's rows
            A = [[rng.randrange(p) for _ in range(r)] for _ in range(n1)]
            B = [[rng.randrange(p) for _ in range(delta)] for _ in range(r)]
            kerB = null_space([[B[i][s] for i in range(r)] for s in range(delta)], p) \
                if r else [[1 if s == t else 0 for s in range(delta)] for t in range(delta)]
            # columns of U: u_s = sum_i A[.][i] B[i][s]
            U = [[sum(A[a][i] * B[i][s] for i in range(r)) % p for a in range(n1)]
                 for s in range(delta)]
            V = [[0] * n2 for _ in range(delta)]
            for j in range(n2):
                for kv in kerB:
                    c = rng.randrange(p)
                    for s in range(delta):
                        V[s][j] = (V[s][j] + c * kv[s]) % p
            terms = [(U[s], V[s]) for s in range(delta)]
            tested += 1
            if not carry_in_tangent(terms, (n1, n2), p, rng.randrange(1, 3) * p):
                bad += 1
        lines.append("C matrices p=%d tuples=%d nonzero-classes=%d" % (p, tested, bad))
        # order 3, Delta = 2 and 3, built to cancel
        tested3 = 0
        bad3 = 0
        for _ in range(60):
            shape = tuple(1 + rng.randrange(3) for _ in range(3))

            def rv(n):
                return [rng.randrange(p) for _ in range(n)]
            a, b, c = rv(shape[0]), rv(shape[1]), rv(shape[2])
            lam = rng.randrange(1, p) if p > 2 else 1
            mu = rng.randrange(1, p) if p > 2 else 1
            nu = (-pow(lam * mu, p - 2, p)) % p
            two = [(a, b, c), ([lam * x % p for x in a], [mu * x % p for x in b],
                               [nu * x % p for x in c])]
            a2 = rv(shape[0])
            three = [(a, b, c), (a2, b, c), ([(-x - y) % p for x, y in zip(a, a2)], b, c)]
            for terms in (two, three):
                tested3 += 1
                if not carry_in_tangent(terms, shape, p, rng.randrange(1, 3) * p):
                    bad3 += 1
        lines.append("C order3 Delta<=3 p=%d tuples=%d nonzero-classes=%d" % (p, tested3, bad3))
    return lines


# Values from data/sieve_receipt.txt (projective |S| maxima and counts of duals with
# dim K > 0), which the independent Part A must reproduce.
EXPECTED_A = {
    ((2, 2, 2), 2): (256, 27, 28),
    ((2, 2, 3), 2): (4096, 63, 736),
    ((2, 2, 2), 3): (6561, 64, 705),
}


def main():
    total_bad = 0
    print("Part A: dual side, direct carry on a kernel basis, lifts in {p..2p-1}")
    for (shape, p), exp in sorted(EXPECTED_A.items()):
        count, msig, nzk, hits = part_a(shape, p)
        name = "x".join(map(str, shape))
        print("A %s p=%d duals=%d max|S|=%d dimK>0=%d hits=%d" % (name, p, count, msig, nzk, hits))
        need((count, msig, nzk) == exp, "Part A disagrees with the sieve receipt for " + name)
        total_bad += hits
    print("Part B: primal side, every cancelling multiset of distinct nonzero rank-one tensors")
    for shape, p, md in [((2, 2, 2), 2, 5), ((2, 2, 3), 2, 4), ((2, 2, 2), 3, 3),
                         ((2, 2, 2, 2), 2, 3), ((2, 2), 5, 4), ((3, 3), 2, 4)]:
        tested, bad = part_b(shape, p, md)
        print("B %s p=%d Delta<=%d cancelling=%d nonzero-classes=%d" % (
            "x".join(map(str, shape)), p, md, tested, bad))
        total_bad += bad
    print("Part C: random cancelling tuples covered by the Lean theorems")
    for line in part_c(random.Random(20261227)):
        print(line)
        total_bad += int(line.rsplit("=", 1)[1])
    print("RESULT %s" % ("PASS" if total_bad == 0 else "FAIL"))
    return 0 if total_bad == 0 else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerifyError as e:
        print("VERIFY ERROR: %s" % e)
        sys.exit(2)
