#!/usr/bin/env python3
"""verify_strike06.py — standalone zero-float exact verifier for the Witt/Golay
rank-23 symmetric 3-tensor certificates and the F4 Hermitian rank trichotomy
Farkas certificates for [98,16]_4 d=61 (and [116,7]_4 d=83, tagged N0).

Stdlib only. Zero floats (int / fractions.Fraction only). Zero bare asserts:
every check is an explicit require() raising RuntimeError. Deterministic output
(byte-identical under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

================================================================================
CASE-COMPLETENESS PROOF for the F4 Hermitian trichotomy (Law-3 / Law-4 audit)
================================================================================
Let C ⊆ F4^n be an F4-LINEAR code, M = |C| = 4^k, and let
    B(x,y) = Σ_i x_i · conj(y_i),   conj = Frobenius (x ↦ x^2) on F4,
be the Hermitian form of the ambient space.  Facts (exhaustively verified on F4
in Part B1 below):
  (F1) B(c,c) = Σ_i c_i^3 = wt(c) mod 2 ∈ F2, because x^3 = 1 for all x ∈ F4×
       and 0^3 = 0 (F4× is cyclic of order 3).
  (F2) B is Hermitian: B(y,x) = conj(B(x,y)).
Let m = rank of the sesquilinear form B|_C (rank of its Gram matrix with respect
to any F4-basis of C; basis-independent).  Exactly one of the following holds:

  m = 0:  B|_C ≡ 0, so by (F1) EVERY codeword has even weight.
          → branch R0: S = even x in [d..n], p = q = 0; then Σ_{x∈S} A_x = M-1
            (all nonzero words are even and have weight in [d..n]).

  m = 1:  elementary classification of rank-1 Hermitian forms (proved in the
          header notes; finite cores verified exhaustively in Parts B2/B4):
          B|_C(c,c') = f(c)·conj(f(c')) for a surjective F4-linear f: C → F4,
          hence wt(c) is odd ⟺ f(c) ≠ 0, giving the EXACT counts
          #odd = 3M/4 and #nonzero-even = M/4 - 1.
          → branch R1: equalities B0 = M/4 - 1, B1 = 3M/4, p,q free.

  m ≥ 2:  C contains a 2-dimensional F4-subspace U with B|_U nondegenerate
          (lift a 2-dim nondegenerate subspace of C/Rad(B|_C); elementary:
          pick u with B(u,u) ≠ 0 — exists, else B ≡ 0 by the char-2
          polarization argument — then pick v ∈ u^⊥ with B(v,v) ≠ 0).
          C splits into M/16 cosets of U.  On each coset c+U the weight parity
          is u ↦ q_U(u) + ℓ(u) + γ with q_U(u) = B(u,u), ℓ(u) = Tr(B(c,u))
          F2-linear, γ = wt(c) mod 2 (using B(c,u)+B(u,c) = Tr(B(c,u))).
          Exhaustive enumeration over ALL nondegenerate Hermitian 2×2 Gram
          matrices, ALL F2-linear functionals and both γ (Part B3) shows every
          coset contains at most 10 odd-weight and at most 10 even-weight words,
          so #odd ≤ (M/16)·10 = 5M/8 and #nonzero-even ≤ 5M/8 - 1.
          → branch R2: inequalities B0 = 5M/8 - 1, B1 = 5M/8, p,q ≥ 0.

The three branches are exhaustive and mutually exclusive, and each branch's
parity-count hypothesis is a THEOREM about F4-linear codes — the finite cores
are verified exhaustively below (Part B2: every subspace of F4^n for n ≤ 4;
Part B3: all coset parity splits for m = 1,2; Part B4: all rank-1 forms in
dimension ≤ 3), and the general-dimension steps are the elementary arguments
stated above.  NO table cell and NO extension license is assumed anywhere: the
case split is intrinsic to the code C.  This eliminates the extension-license
dependency that the earlier single-2D-cut bound relied on.

Each branch is then closed by an exact integer Farkas certificate (Part C)
against the classical Delsarte–MacWilliams nonnegativity
Σ_x A_x K_j(x) ≥ 0 (j = 1..n) for the weight distribution A of a linear code
(classical theorem, cited, not re-proved here).  Derivation per branch:
sum the column inequality y - Σ_j z_j K_j(x) + p[x even] + q[x odd] ≥ 0
weighted by A_x over x ∈ S; use Σ_{x∈S} A_x = M-1 (R0) resp. the branch counts
N_0, N_1 (R1 exact, R2 bounded with p,q ≥ 0) and Delsarte
Σ_{x∈S} A_x K_j(x) ≥ -K_j(0) with z_j ≥ 0 to obtain
    y(M-1) + Σ_j z_j K_j(0) + p·B0 + q·B1 ≥ 0,
contradicting the certified strict negativity of the left-hand side.

VERDICT: d_UB(98,16)_4 ≤ 60 is UNCONDITIONAL (no table cell, no extension
license).  [116,7]_4 d=83 is already known (Sambale lp_dual changes) and is
tagged N0; its certificates are re-verified here for completeness only.
================================================================================
"""

import json
import os
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


# ----------------------------------------------------------------------------
# Part A: Witt/Golay rank-23 symmetric binary 3-tensor finite witnesses
# (mirrors the kernel-evaluated `decide +kernel` facts of WittGolay/Rank23.lean)
# ----------------------------------------------------------------------------

V = [87, 175, 229, 351, 383, 450, 511, 559, 626, 703, 767, 787,
     825, 909, 920, 972, 998, 1015, 1017, 1019, 1020, 1022, 1023]
LAYER1 = [998, 703, 972, 1015, 450, 767, 1022, 909]
LAYER2 = [1023, 87, 1017, 920, 626, 1020, 351, 1019]
LAYER3 = [229, 175, 511, 383, 825, 787, 559]


def bit(w, b):
    return (w >> b) & 1


def dotb10(x, w):
    """F2 inner product of the low 10 bits (parity of popcount(x & w))."""
    return bin(x & w).count("1") % 2


def par_list(l, p):
    """XOR (Bool parity) of p(a) over a in l."""
    r = 0
    for a in l:
        r ^= p(a)
    return r


def xor_all(l):
    r = 0
    for a in l:
        r ^= a
    return r


def span_list(qs):
    """All 2^|qs| subset-xors, as a list (with repetition if dependent)."""
    if not qs:
        return [0]
    rest = span_list(qs[1:])
    q = qs[0]
    return rest + [s ^ q for s in rest]


def nodup_b(l, seen=0):
    """Bitmask duplicate checker (values must be < 1024)."""
    for a in l:
        if (seen >> a) & 1:
            return False
        seen |= (1 << a)
    return True


def col_of(L, x, b):
    """Column b of S_x(L) = Σ_{w∈L, x·w=1} w wᵀ (mod 2), as a bitmask."""
    return xor_all([w for w in L if dotb10(x, w) and bit(w, b)])


def cols_v(x):
    return [col_of(V, x, b) for b in range(10)]


def grow(cap, acc, cs):
    """Greedy extraction of up to `cap` independent columns (mirrors Lean `grow`)."""
    acc = list(acc)
    for c in cs:
        if cap <= len(acc):
            return acc
        if c in span_list(acc):
            continue
        acc = acc + [c]
    return acc


def basis_v(x):
    return grow(6, [], cols_v(x))


def cert_rank(s, x):
    b = basis_v(x)
    if not (s <= len(b)):
        return False
    return nodup_b(span_list(b[:s]), 0)


def quart(c2, c0, y):
    return -((y * y) * (y * y)) + c2 * (y * y) + c0


def pt_r4(c2, c0, m4, r):
    for k in range(23):
        if k % 2 == 0 and 6 <= k and k + 6 <= r:
            if not (m4 <= quart(c2, c0, r - 2 * k)):
                return False
    return True


def pt_gen(c2, c0, r):
    for k in range(23):
        if k % 2 == 0 and 8 <= k and k + 8 <= r:
            if not (0 <= quart(c2, c0, r - 2 * k)):
                return False
    return True


def gap(c2, c0, m4, r):
    if not (m4 <= 0):
        return False
    lhs = 1024 * (-(3 * r * r - 2 * r)) + c2 * (1024 * r) + 1024 * c0
    rhs = quart(c2, c0, r) + 15 * m4
    return lhs < rhs


def part_a():
    print("== Part A: Witt/Golay rank-23 symmetric 3-tensor finite witnesses ==")
    require(len(V) == 23, "V must have 23 masks")
    require(all(0 <= w < 1024 for w in V), "V masks must be < 1024")
    require(len(set(V)) == 23, "V masks must be distinct")
    print("A1  V: 23 distinct masks < 1024  OK")

    # V_gram_zero: Σ_{w∈V} w_b w_c = 0 (mod 2) for all b,c < 10.
    for b in range(10):
        for c in range(10):
            require(par_list(V, lambda w, b=b, c=c: bit(w, b) & bit(w, c)) == 0,
                    "V_gram_zero failed at b=%d c=%d" % (b, c))
    print("A2  V_gram_zero: all 100 Gram entries vanish mod 2  OK")

    # W_count_even on V itself: Σ_{w∈V} (x·w) = 0 (mod 2) for all x < 1024.
    for x in range(1024):
        require(par_list(V, lambda w, x=x: dotb10(x, w)) == 0,
                "V count-even failed at x=%d" % x)
    print("A3  V count-even: par_V(x·w) = 0 for all 1024 directions  OK")

    # cert4_all / R4 / one_not_R4 (kernel-decided in Lean; recomputed here).
    for x in range(1024):
        require(x == 0 or cert_rank(4, x), "certRank 4 failed at x=%d" % x)
    print("A4  cert4_all: certRank(4,x) for all x != 0  OK")
    r4 = [x for x in range(1024) if x != 0 and not cert_rank(6, x)]
    require(len(r4) == 15, "R4 must have 15 elements, got %d" % len(r4))
    print("A5  R4 (nonzero x without rank-6 certificate): |R4| = 15  OK")
    require(cert_rank(6, 1), "certRank(6,1) must hold")
    print("A6  one_not_R4: certRank(6,1) = true  OK")

    # Contraction column ranks on V: k_x = #{w∈V : x·w=1} satisfies the
    # size bounds powering srank_lower (k_x even, >= 6; >= 8 off R4).
    for x in range(1, 1024):
        kx = sum(1 for w in V if dotb10(x, w))
        require(kx % 2 == 0, "k_x odd at x=%d" % x)
        require(kx >= 6, "k_x < 6 at x=%d" % x)
        if x not in r4:
            require(kx >= 8, "k_x < 8 off R4 at x=%d" % x)
    print("A7  contraction sizes on V: k_x even, >=6 everywhere, >=8 off R4  OK")

    # Layering: 8+8+7 independent layers partitioning V.
    for name, lay, sz in (("layer1", LAYER1, 8), ("layer2", LAYER2, 8),
                          ("layer3", LAYER3, 7)):
        require(len(lay) == sz, "%s length" % name)
        require(nodup_b(span_list(lay), 0), "%s not F2-independent" % name)
    all_layers = LAYER1 + LAYER2 + LAYER3
    require(nodup_b(all_layers, 0), "layers overlap")
    require(set(all_layers) == set(V), "layers must partition V")
    print("A8  layering: 8+8+7 F2-independent layers partitioning V  OK")

    # Character moments on V (moment2 identity and moment4 bound).
    def sgn(x):
        return sum(1 if dotb10(x, w) == 0 else -1 for w in V)
    for x in range(1024):
        kx = sum(1 for w in V if dotb10(x, w))
        require(sgn(x) == 23 - 2 * kx, "sgn_eq failed at x=%d" % x)
    m2 = sum(sgn(x) * sgn(x) for x in range(1024))
    require(m2 == 1024 * 23, "moment2 identity failed: %d" % m2)
    m4 = sum(sgn(x) ** 4 for x in range(1024))
    require(1024 * (3 * 23 * 23 - 2 * 23) <= m4, "moment4 bound failed on V")
    print("A9  moments on V: Σ sgn^2 = 1024*23; Σ sgn^4 >= 1024*(3*23^2-2*23)  OK")

    # Quartic certificates cert16/18/20/22 (kernel-decided in Lean).
    for (c2, c0, m4v, r) in ((0, 0, -256, 16), (4, 0, -1152, 18),
                             (16, 0, -3072, 20), (40, -144, -6144, 22)):
        require(pt_r4(c2, c0, m4v, r), "PtR4 failed for r=%d" % r)
        require(pt_gen(c2, c0, r), "PtGen failed for r=%d" % r)
        require(gap(c2, c0, m4v, r), "Gap failed for r=%d" % r)
    print("A10 quartic certificates cert16/cert18/cert20/cert22 (PtR4+PtGen+Gap)  OK")
    print("Part A: ALL CHECKS PASSED")
    print("")


# ----------------------------------------------------------------------------
# Part B: F4 Hermitian trichotomy — exhaustive finite verification
# ----------------------------------------------------------------------------

# F4 = {0, 1, ω, ω²} with ω² = ω + 1.  Element a + bω (a,b ∈ F2) is encoded
# as the integer a + 2b.
def f4_add(x, y):
    return ((x & 1) ^ (y & 1)) + 2 * ((x >> 1) ^ (y >> 1))


def f4_mul(x, y):
    a1, b1 = x & 1, x >> 1
    a2, b2 = y & 1, y >> 1
    real = (a1 & a2) ^ (b1 & b2)
    omega = (a1 & b2) ^ (b1 & a2) ^ (b1 & b2)
    return real + 2 * omega


def f4_conj(x):
    # x^2 = (a + bω)^2 = a + bω² = (a+b) + bω
    return ((x & 1) ^ (x >> 1)) + 2 * (x >> 1)


F4 = range(4)
F4_ADD = [[f4_add(x, y) for y in F4] for x in F4]
F4_MUL = [[f4_mul(x, y) for y in F4] for x in F4]
F4_CONJ = [f4_conj(x) for x in F4]
F4_INV = [0, 1, 3, 2]  # 1/1=1, 1/ω=ω², 1/ω²=ω  (checked below)


def f4_pow3(x):
    return F4_MUL[F4_MUL[x][x]][x]


def hermitian_b(x, y):
    """B(x,y) = Σ_i x_i · conj(y_i) on F4^n (x,y tuples of F4 elements)."""
    acc = 0
    for xi, yi in zip(x, y):
        acc = F4_ADD[acc][F4_MUL[xi][F4_CONJ[yi]]]
    return acc


def wt_parity(x):
    return sum(1 for xi in x if xi != 0) % 2


def rank_f4(mat):
    """Rank over F4 by Gaussian elimination (char 2: subtraction = addition)."""
    a = [row[:] for row in mat]
    rows = len(a)
    cols = len(a[0]) if rows else 0
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if a[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = F4_INV[a[r][c]]
        a[r] = [F4_MUL[inv][v] for v in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                f = a[i][c]
                a[i] = [F4_ADD[x][F4_MUL[f][y]] for x, y in zip(a[i], a[r])]
        r += 1
        if r == rows:
            break
    return r


def all_vectors(n):
    return list(product(F4, repeat=n))


def rref_forms(n, k):
    """All k×n reduced row-echelon matrices over F4 (each yields one subspace)."""
    if k == 0:
        yield []
        return
    for pivots in combinations(range(n), k):
        pset = set(pivots)
        free = []
        for i in range(k):
            for c in range(pivots[i] + 1, n):
                if c not in pset:
                    free.append((i, c))
        for vals in product(F4, repeat=len(free)):
            m = [[0] * n for _ in range(k)]
            for i in range(k):
                m[i][pivots[i]] = 1
            for (i, c), v in zip(free, vals):
                m[i][c] = v
            yield m


def row_space(rows, n):
    """All F4-linear combinations of the given rows."""
    k = len(rows)
    out = set()
    for coeffs in product(F4, repeat=k):
        v = [0] * n
        for ci, row in zip(coeffs, rows):
            if ci:
                for j in range(n):
                    v[j] = F4_ADD[v[j]][F4_MUL[ci][row[j]]]
        out.add(tuple(v))
    return out


def hermitian_mats(m):
    """All Hermitian m×m matrices over F4 (diag ∈ F2, H[j][i] = conj(H[i][j]))."""
    offdiag = [(i, j) for i in range(m) for j in range(i + 1, m)]
    for dvals in product(range(2), repeat=m):
        for ovals in product(F4, repeat=len(offdiag)):
            h = [[0] * m for _ in range(m)]
            for i in range(m):
                h[i][i] = dvals[i]
            for (i, j), v in zip(offdiag, ovals):
                h[i][j] = v
                h[j][i] = F4_CONJ[v]
            yield h


def q_of(h, u):
    """q_H(u) = uᵀ H conj(u) = Σ_{i,j} u_i H_ij conj(u_j)."""
    m = len(u)
    acc = 0
    for i in range(m):
        for j in range(m):
            acc = F4_ADD[acc][F4_MUL[u[i]][F4_MUL[h[i][j]][F4_CONJ[u[j]]]]]
    return acc


def bits_of(u):
    """F4^m ≅ F2^{2m}: element a+2b contributes bits a (even) and b (odd)."""
    v = 0
    for i, e in enumerate(u):
        v |= (e & 1) << (2 * i)
        v |= (e >> 1) << (2 * i + 1)
    return v


def ell_of(v, u):
    """F2-linear functional ℓ_v(u) = popcount(v & bits(u)) mod 2."""
    return bin(v & bits_of(u)).count("1") % 2


def part_b1_field():
    print("== Part B1: F4 field arithmetic and Hermitian form identities ==")
    # Field axioms, exhaustively.
    for a in F4:
        for b in F4:
            require(F4_ADD[a][b] == F4_ADD[b][a], "add comm")
            require(F4_MUL[a][b] == F4_MUL[b][a], "mul comm")
            for c in F4:
                require(F4_ADD[F4_ADD[a][b]][c] == F4_ADD[a][F4_ADD[b][c]], "add assoc")
                require(F4_MUL[F4_MUL[a][b]][c] == F4_MUL[a][F4_MUL[b][c]], "mul assoc")
                require(F4_MUL[a][F4_ADD[b][c]] ==
                        F4_ADD[F4_MUL[a][b]][F4_MUL[a][c]], "distrib")
    for a in F4:
        require(F4_ADD[a][0] == a and F4_MUL[a][1] == a, "identities")
        if a != 0:
            require(F4_MUL[a][F4_INV[a]] == 1, "inverse of %d" % a)
    # (F1): x^3 = 1 for x != 0, 0^3 = 0.
    for x in F4:
        require(f4_pow3(x) == (0 if x == 0 else 1), "cube law at %d" % x)
    # (F1) in context and (F2): on F4^n for n <= 4.
    for n in range(1, 5):
        vecs = all_vectors(n)
        for x in vecs:
            require(hermitian_b(x, x) == wt_parity(x),
                    "B(c,c) != wt(c) mod 2 at n=%d" % n)
        for x in vecs:
            for y in vecs:
                require(hermitian_b(y, x) == F4_CONJ[hermitian_b(x, y)],
                        "Hermitian symmetry failed at n=%d" % n)
    print("B1  F4 field axioms, cube law, B(c,c)=wt(c) mod 2, Hermitian symmetry (n<=4)  OK")
    print("")


def part_b2_subspaces():
    print("== Part B2: trichotomy on EVERY F4-linear subspace of F4^n, n = 1..4 ==")
    total = 0
    counts = {0: 0, 1: 0, 2: 0}
    for n in range(1, 5):
        for k in range(0, n + 1):
            for rows in rref_forms(n, k):
                C = row_space(rows, n)
                M = len(C)
                require(M == 4 ** k, "subspace size mismatch")
                total += 1
                # Gram matrix of B|_C w.r.t. the RREF basis.
                gram = [[hermitian_b(rows[i], rows[j]) for j in range(k)]
                        for i in range(k)]
                m = rank_f4(gram) if k else 0
                # q(c) = B(c,c) must equal weight parity on every codeword.
                odd = 0
                for c in C:
                    require(hermitian_b(c, c) == wt_parity(c),
                            "q != wt parity inside subspace")
                    odd += wt_parity(c)
                even = M - odd
                if m == 0:
                    counts[0] += 1
                    require(odd == 0, "rank 0 but odd words exist (n=%d,k=%d)" % (n, k))
                elif m == 1:
                    counts[1] += 1
                    require(M % 4 == 0, "M not divisible by 4")
                    require(odd == 3 * M // 4,
                            "rank 1: #odd=%d != 3M/4=%d (n=%d,k=%d)" % (odd, 3 * M // 4, n, k))
                    require(even == M // 4, "rank 1: #even != M/4")
                else:
                    counts[2] += 1
                    require(k >= 2 and M % 16 == 0, "rank>=2 needs k>=2")
                    require(odd <= 5 * M // 8,
                            "rank>=2: #odd=%d > 5M/8=%d (n=%d,k=%d)" % (odd, 5 * M // 8, n, k))
                    require(even <= 5 * M // 8,
                            "rank>=2: #even=%d > 5M/8 (n=%d,k=%d)" % (even, n, k))
    print("B2  %d subspaces checked (rank 0: %d, rank 1: %d, rank>=2: %d); "
          "all three branch implications hold exactly" % (total, counts[0], counts[1], counts[2]))
    print("")


def part_b3_cosets():
    print("== Part B3: exhaustive coset parity splits for nondegenerate Hermitian slices ==")
    for m in (1, 2):
        dim = 2 * m
        max_ones = -1
        min_ones = 10 ** 9
        max_zeros = -1
        n_nondegen = 0
        vecs = all_vectors(m)
        for h in hermitian_mats(m):
            if rank_f4(h) < m:
                continue
            n_nondegen += 1
            for v in range(1 << dim):
                for gamma in (0, 1):
                    ones = 0
                    f2valued = True
                    for u in vecs:
                        val = F4_ADD[F4_ADD[q_of(h, u)][ell_of(v, u)]][gamma]
                        if val not in (0, 1):
                            f2valued = False
                        if val == 1:
                            ones += 1
                    if f2valued:
                        # actual coset parity functions are F2-valued
                        max_ones = max(max_ones, ones)
                        min_ones = min(min_ones, ones)
                        max_zeros = max(max_zeros, len(vecs) - ones)
        hi = 2 ** (2 * m - 1) + 2 ** (m - 1)
        lo = 2 ** (2 * m - 1) - 2 ** (m - 1)
        require(n_nondegen > 0, "no nondegenerate matrices found for m=%d" % m)
        require(max_ones == hi, "m=%d: max odd per coset %d != %d" % (m, max_ones, hi))
        require(min_ones == lo, "m=%d: min odd per coset %d != %d" % (m, min_ones, lo))
        require(max_zeros == hi, "m=%d: max even per coset %d != %d" % (m, max_zeros, hi))
        # Derived cardinality bound N_r <= (1/2 + 2^{-m-1}) M, exact rational check.
        for k in range(m, 7):
            M = 4 ** k
            bound = Fraction(M, 4 ** m) * hi
            require(bound == Fraction(1, 2) * M + Fraction(M, 2 ** (m + 1)),
                    "bound identity failed m=%d k=%d" % (m, k))
            require(bound.denominator == 1, "bound not integral m=%d k=%d" % (m, k))
        print("B3  m=%d: %d nondegenerate Gram matrices x %d functionals x 2 shifts; "
              "per-coset odd counts in [%d,%d], even <= %d; N_r <= (1/2+2^-%d)M exact"
              % (m, n_nondegen, 1 << dim, lo, hi, max_zeros, m + 1))
    print("")


def part_b4_rank1():
    print("== Part B4: rank-1 Hermitian forms give the exact 3M/4 split ==")
    checked = 0
    for k in (1, 2, 3):
        vecs = all_vectors(k)
        for h in hermitian_mats(k):
            if rank_f4(h) != 1:
                continue
            vals = [q_of(h, u) for u in vecs]
            if any(v not in (0, 1) for v in vals):
                continue  # only F2-valued q arise from weight parity
            ones = sum(1 for v in vals if v == 1)
            M = 4 ** k
            require(ones == 3 * M // 4,
                    "rank-1 form in dim %d: #odd=%d != 3M/4=%d" % (k, ones, 3 * M // 4))
            checked += 1
    require(checked > 0, "no rank-1 F2-valued forms found")
    print("B4  %d rank-1 F2-valued Hermitian forms (dim <= 3): #odd = 3M/4 exactly  OK"
          % checked)
    print("")


# ----------------------------------------------------------------------------
# Part C: exact Farkas certificates from trichotomy_certs.json
# ----------------------------------------------------------------------------

def kraw_binom(q, n):
    """K_j(x) = Σ_i (-1)^i (q-1)^{j-i} C(x,i) C(n-x,j-i)."""
    K = [[0] * (n + 1) for _ in range(n + 1)]
    for j in range(n + 1):
        for x in range(n + 1):
            s = 0
            for i in range(j + 1):
                if i <= x and j - i <= n - x:
                    s += ((-1) ** i) * (q - 1) ** (j - i) * comb(x, i) * comb(n - x, j - i)
            K[j][x] = s
    return K


def kraw_poly(q, n):
    """Independent method: Σ_j K_j(x) t^j = (1+(q-1)t)^{n-x} (1-t)^x."""
    K = [[0] * (n + 1) for _ in range(n + 1)]
    for x in range(n + 1):
        # polynomial (1 + (q-1)t)^{n-x}
        a = [comb(n - x, i) * (q - 1) ** i for i in range(n - x + 1)]
        # polynomial (1 - t)^x
        b = [comb(x, i) * ((-1) ** i) for i in range(x + 1)]
        conv = [0] * (n + 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                conv[i + j] += ai * bj
        for j in range(n + 1):
            K[j][x] = conv[j]
    return K


def load_certs():
    here = os.path.dirname(os.path.abspath(__file__))
    cands = [os.path.join(here, "trichotomy_certs.json"),
             os.path.join(here, "scratch", "trichotomy_certs.json")]
    for p in cands:
        if os.path.exists(p):
            with open(p) as f:
                return json.load(f), p
    raise RuntimeError("trichotomy_certs.json not found next to script or in scratch/")


def part_c():
    print("== Part C: exact Farkas dual certificates (integer arithmetic) ==")
    certs, path = load_certs()
    print("C0  loaded %d entries from %s" % (len(certs), os.path.basename(path)))
    cache = {}

    def get_kraw(n):
        if n not in cache:
            k1 = kraw_binom(4, n)
            k2 = kraw_poly(4, n)
            require(k1 == k2, "Krawtchouk methods disagree at n=%d" % n)
            cache[n] = k1
        return cache[n]

    n_cert = 0
    n_null = 0
    for e in certs:
        n, k, d, branch = e["n"], e["k"], e["d"], e["branch"]
        require(branch in ("R0", "R1", "R2"), "bad branch %s" % branch)
        if e.get("cert") is None and "y" not in e:
            n_null += 1
            print("C   [%d,%d] d=%d %s: no certificate claimed (LP-feasible note only)"
                  % (n, k, d, branch))
            continue
        M = 4 ** k
        K = get_kraw(n)
        J = e["J"]
        y = e["y"]
        z = e["z"]
        p = e["p"]
        q = e["q"]
        B0 = e["B0"]
        B1 = e["B1"]
        require(len(z) == J, "z length != J")
        require(all(v >= 0 for v in z), "z_j must be >= 0")
        # Krawtchouk sanity: K_j(0) = C(n,j) (q-1)^j.
        for j in range(1, J + 1):
            require(K[j][0] == comb(n, j) * 3 ** j, "K_j(0) mismatch j=%d" % j)
        # Branch hypotheses (the theorems of Part B).
        if branch == "R0":
            require(p == 0 and q == 0, "R0 requires p=q=0")
            require(B0 == 0 and B1 == 0, "R0 B0/B1 unused")
            S = [x for x in range(d, n + 1) if x % 2 == 0]
        elif branch == "R1":
            require(B0 == M // 4 - 1, "R1 B0 must equal M/4-1")
            require(B1 == 3 * M // 4, "R1 B1 must equal 3M/4")
            require(M % 4 == 0, "R1 needs 4 | M")
            S = list(range(d, n + 1))
        else:  # R2
            require(M % 8 == 0, "R2 needs 8 | M")
            require(B0 == 5 * M // 8 - 1, "R2 B0 must equal 5M/8-1")
            require(B1 == 5 * M // 8, "R2 B1 must equal 5M/8")
            require(p >= 0 and q >= 0, "R2 requires p,q >= 0")
            S = list(range(d, n + 1))
        # Column inequalities: y - Σ z_j K_j(x) + p[x even] + q[x odd] >= 0 on S.
        for x in S:
            col = y - sum(z[j - 1] * K[j][x] for j in range(1, J + 1))
            if branch != "R0":
                col += p if x % 2 == 0 else q
            require(col >= 0, "column negative at x=%d (%s [%d,%d] d=%d)"
                    % (x, branch, n, k, d))
        # Strictly negative objective.
        objv = y * (M - 1) + sum(z[j - 1] * K[j][0] for j in range(1, J + 1))
        if branch != "R0":
            objv += p * B0 + q * B1
        require(objv < 0, "objective not negative (%s [%d,%d] d=%d)" % (branch, n, k, d))
        require(objv == e["obj"], "objective mismatch with JSON")
        n_cert += 1
        print("C   [%d,%d]_4 d=%d %s: J=%d, %d columns >= 0, objective = %d < 0  OK"
              % (n, k, d, branch, J, len(S), objv))
    require(n_cert == 6, "expected 6 certificates (3 branches x 2 cells), got %d" % n_cert)
    # Coverage: all three branches certified for both d=61 ([98,16]) and d=83 ([116,7]).
    have = {(e["n"], e["k"], e["d"], e["branch"]) for e in certs if "y" in e}
    for cell in ((98, 16, 61), (116, 7, 83)):
        for br in ("R0", "R1", "R2"):
            require(cell + (br,) in have, "missing certificate %s %s" % (cell, br))
    print("C1  coverage: R0+R1+R2 certified for [98,16]_4 d=61 and [116,7]_4 d=83  OK")
    print("C2  case completeness: rank(B|_C) in {0,1,>=2} is exhaustive and intrinsic;")
    print("    branch counts are theorems (Parts B2-B4); no table cell, no extension license.")
    print("VERDICT: d_UB(98,16)_4 <= 60 UNCONDITIONAL; [116,7]_4 d=83 tagged N0 (known).")
    print("")


def main():
    part_a()
    part_b1_field()
    part_b2_subspaces()
    part_b3_cosets()
    part_b4_rank1()
    part_c()
    print("ALL CHECKS PASSED")


main()
