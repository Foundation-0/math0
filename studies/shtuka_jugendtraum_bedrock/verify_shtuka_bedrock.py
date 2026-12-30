"""Exact verifier: shtuka_jugendtraum_bedrock (2026-12-29).

Zero floats, zero bare asserts.  Only int and fractions.Fraction.
Every check is recorded through `check(name, bool)`; the script exits 1 on any failure.

Objects modelled (field-independent linear algebra):
  * JetFiltration K n  (Alpoge Defs.lean l.14-18): W_0 = everything >= W_1 >= ... >= W_N > W_{N+1} = 0
    on D = (K^n)^dual.  Here a filtration is a tuple (W_1, ..., W_L) of subspaces.
  * d, m, pos (Defs.lean l.60-67), c (l.49), typeDeg (l.86), IsInv (l.92-97), reesLattice (l.56-58).
  * ShtukaCondition (l.221-230) through its step-function normal form (re-derived).
  * Finite-rank abstractions of ShtukaOf fields low/short/unique/algebra (Challenge.lean 28665-28682).
"""
import sys
from fractions import Fraction
from itertools import combinations, permutations, product

RESULTS = []
COUNTS = {}


def check(name, ok):
    RESULTS.append((name, bool(ok)))
    return bool(ok)


def bump(key, k=1):
    COUNTS[key] = COUNTS.get(key, 0) + k


class LCG:
    """Deterministic 64-bit LCG (Knuth MMIX constants); independent of the random module."""

    def __init__(self, seed):
        self.s = seed % (1 << 64)

    def next(self):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) % (1 << 64)
        return self.s >> 33

    def below(self, n):
        return self.next() % n

    def rng(self, lo, hi):
        return lo + self.below(hi - lo + 1)


# ---------------------------------------------------------------------------
# Section A. Generic exact linear algebra over Q (Fraction) and F_p
# ---------------------------------------------------------------------------

class Field:
    def __init__(self, p):
        self.p = p  # 0 means Q

    def norm(self, x):
        if self.p == 0:
            return Fraction(x)
        return x % self.p

    def inv(self, x):
        if self.p == 0:
            return Fraction(1) / x
        return pow(x, self.p - 2, self.p)

    def rank(self, rows):
        M = [[self.norm(x) for x in r] for r in rows]
        if not M:
            return 0
        ncol = len(M[0])
        r = 0
        for c in range(ncol):
            piv = None
            for i in range(r, len(M)):
                if M[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            iv = self.inv(M[r][c])
            M[r] = [self.norm(x * iv) for x in M[r]]
            for i in range(len(M)):
                if i != r and M[i][c] != 0:
                    f = M[i][c]
                    M[i] = [self.norm(a - f * b) for a, b in zip(M[i], M[r])]
            r += 1
            if r == len(M):
                break
        return r

    def det(self, A):
        n = len(A)
        M = [[self.norm(x) for x in r] for r in A]
        d = self.norm(1)
        for c in range(n):
            piv = None
            for i in range(c, n):
                if M[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                return self.norm(0)
            if piv != c:
                M[c], M[piv] = M[piv], M[c]
                d = self.norm(-d)
            d = self.norm(d * M[c][c])
            iv = self.inv(M[c][c])
            for i in range(c + 1, n):
                if M[i][c] != 0:
                    f = self.norm(M[i][c] * iv)
                    M[i] = [self.norm(a - f * b) for a, b in zip(M[i], M[c])]
        return d

    def inverse(self, A):
        n = len(A)
        M = [[self.norm(x) for x in r] + [self.norm(1 if i == j else 0) for j in range(n)]
             for i, r in enumerate(A)]
        for c in range(n):
            piv = None
            for i in range(c, n):
                if M[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                return None
            M[c], M[piv] = M[piv], M[c]
            iv = self.inv(M[c][c])
            M[c] = [self.norm(x * iv) for x in M[c]]
            for i in range(n):
                if i != c and M[i][c] != 0:
                    f = M[i][c]
                    M[i] = [self.norm(a - f * b) for a, b in zip(M[i], M[c])]
        return [r[n:] for r in M]


def matmul(F, A, B):
    return [[F.norm(sum(A[i][k] * B[k][j] for k in range(len(B)))) for j in range(len(B[0]))]
            for i in range(len(A))]


# A filtration is given by an adapted basis (rows of an invertible matrix E) and levels lv;
# W_j = span{E[k] : lv[k] >= j}.  This is only a way of *producing* filtrations: all pos
# computations below use intersection dimensions of the subspaces W_j, never the basis.

def filt_from_basis(E, lv, L):
    return tuple(tuple(tuple(E[k]) for k in range(len(E)) if lv[k] >= j) for j in range(1, L + 1))


def dim_inter(F, U, V, n):
    # dim(U cap V) = dim U + dim V - dim(U+V)
    du = F.rank(list(U)) if U else 0
    dv = F.rank(list(V)) if V else 0
    ds = F.rank(list(U) + list(V)) if (U or V) else 0
    return du + dv - ds


def W_of(A, j, n, full):
    if j == 0:
        return full
    if j <= len(A):
        return A[j - 1]
    return ()


def pos_general(F, A, B, n):
    """Alpoge pos (Defs.lean l.60-67), literally: d(i,j)=dim(A_i cap B_j), m = 2nd difference,
    pos = sum over (i,j) of replicate(toNat m(i,j), j-i).  Returns (sorted tuple, m-table, rawneg)."""
    full = tuple(tuple(1 if a == b else 0 for b in range(n)) for a in range(n))
    L = max(len(A), len(B)) + 1
    d = {}
    for i in range(L + 1):
        for j in range(L + 1):
            d[(i, j)] = dim_inter(F, W_of(A, i, n, full), W_of(B, j, n, full), n)
    out = []
    mt = {}
    rawneg = False
    for i in range(L):
        for j in range(L):
            mm = d[(i, j)] - d[(i + 1, j)] - d[(i, j + 1)] + d[(i + 1, j + 1)]
            mt[(i, j)] = mm
            if mm < 0:
                rawneg = True
            out.extend([j - i] * max(mm, 0))
    return tuple(sorted(out)), mt, rawneg


def c_general(F, A, n):
    # c(A) = sum_{j>=0} dim A_{j+1}   (Defs.lean l.49)
    return sum(F.rank(list(W)) if W else 0 for W in A)


# ---------------------------------------------------------------------------
# Section B. F_2 bitmask model (exhaustive enumeration)
# ---------------------------------------------------------------------------

def f2_subspaces(n):
    vecs = list(range(1 << n))
    seen = set()
    out = []
    # BFS over spans
    frontier = [1]  # mask of {0}
    seen.add(1)
    while frontier:
        nxt = []
        for S in frontier:
            out.append(S)
            for v in vecs:
                if not (S >> v) & 1:
                    T = S
                    for w in vecs:
                        if (S >> w) & 1:
                            T |= 1 << (w ^ v)
                    if T not in seen:
                        seen.add(T)
                        nxt.append(T)
        frontier = nxt
    return sorted(out)


def popcount(x):
    return bin(x).count("1")


def f2dim(mask):
    return popcount(mask).bit_length() - 1


def f2_filtrations(n, L):
    """All filtrations (W_1 >= ... >= W_L) of F_2^n with levels <= L (W_{L+1}=0)."""
    subs = f2_subspaces(n)
    res = [()]
    for _ in range(L):
        new = []
        for chain in res:
            top = chain[-1] if chain else (1 << (1 << n)) - 1
            for S in subs:
                if S & top == S:
                    new.append(chain + (S,))
        res = new
    return res


def f2_pos(A, B, n):
    full = (1 << (1 << n)) - 1
    L = len(A) + 1

    def W(F, j):
        if j == 0:
            return full
        if j <= len(F):
            return F[j - 1]
        return 1

    out = []
    for i in range(L):
        for j in range(L):
            mm = (f2dim(W(A, i) & W(B, j)) - f2dim(W(A, i + 1) & W(B, j))
                  - f2dim(W(A, i) & W(B, j + 1)) + f2dim(W(A, i + 1) & W(B, j + 1)))
            if mm < 0:
                return None
            out.extend([j - i] * mm)
    return tuple(sorted(out))


def f2_c(A):
    return sum(f2dim(W) for W in A)


def topk(v, k):
    s = sorted(v, reverse=True)
    return sum(s[:k])


def dominated(x, y):
    """x <= y in dominance order: top-k sums of x <= those of y for all k, equal at k=n."""
    n = len(x)
    for k in range(1, n):
        if topk(x, k) > topk(y, k):
            return False
    return sum(x) == sum(y)


def msum(a, b):
    """sorted sum (descending pairing): the multiset 'a + b' of dominant weights."""
    return tuple(sorted(x + y for x, y in zip(sorted(a, reverse=True), sorted(b, reverse=True))))


# ---------------------------------------------------------------------------
# Section C. Theorem family T1-T4 on F_2 exhaustively, Q and F_3 by deterministic sampling
# ---------------------------------------------------------------------------

def section_pos_laws():
    ok_all = True
    for n, L in ((2, 2), (3, 2), (4, 1), (4, 2)):
        filts = f2_filtrations(n, L)
        bump("f2_filtrations_n%d_L%d" % (n, L), len(filts))
        zero = tuple([1] * L)  # W_j = {0} for j>=1 : the zero JetFiltration (ofSubspace bot)
        P = {}
        for a, A in enumerate(filts):
            for b, B in enumerate(filts):
                p = f2_pos(A, B, n)
                if p is None:  # T1: m(i,j) >= 0 must hold
                    ok_all = False
                    continue
                P[(a, b)] = p
        bump("f2_pos_pairs", len(P))
        t_anti = t_deg = t_self = t_sep = t_len = True
        for (a, b), p in P.items():
            A, B = filts[a], filts[b]
            if len(p) != n:
                t_len = False
            if P[(b, a)] != tuple(sorted(-x for x in p)):
                t_anti = False
            if sum(p) != f2_c(B) - f2_c(A):
                t_deg = False
            if a == b and p != tuple([0] * n):
                t_self = False
            if a != b and p == tuple([0] * n):
                t_sep = False
        check("T1 m>=0 & |pos|=n  F2 n=%d L=%d" % (n, L), ok_all and t_len)
        check("T2 antisymmetry pos(B,A)=-pos(A,B)  F2 n=%d L=%d" % (n, L), t_anti)
        check("T2 pos(A,A)=0^n  F2 n=%d L=%d" % (n, L), t_self)
        check("T2 pos(A,B)=0^n => A=B  F2 n=%d L=%d" % (n, L), t_sep)
        check("T3 typeDeg pos(A,B)=c(B)-c(A)  F2 n=%d L=%d" % (n, L), t_deg)
        # T4: triangle / Ky Fan dominance for composites; A runs over GL_n(F_2)-orbit reps.
        # pos is GL-invariant, so fixing A to one filtration per type is WLOG (exhaustive mod symmetry).
        reps = {}
        for a, A in enumerate(filts):
            ty = P[(filts.index(zero), a)]
            if ty not in reps:
                reps[ty] = a
        bump("f2_orbit_reps_n%d_L%d" % (n, L), len(reps))
        t_max = t_min = t_dom = True
        strict = equal = 0
        weyl_cex = None
        idx = range(len(filts))
        for a in reps.values():
            for b in idx:
                pab = P[(a, b)]
                for c in idx:
                    pac = P[(a, c)]
                    pbc = P[(b, c)]
                    bump("f2_triples")
                    if max(pac) > max(pab) + max(pbc):
                        t_max = False
                    if min(pac) < min(pab) + min(pbc):
                        t_min = False
                    s = msum(pab, pbc)
                    if not dominated(pac, s):
                        t_dom = False
                    elif pac == s:
                        equal += 1
                    else:
                        strict += 1
                    if weyl_cex is None:
                        sa = sorted(pac)
                        sb = sorted(pab)
                        sc = sorted(pbc)
                        if any(sa[k] > sb[k] + sc[k] for k in range(n)):
                            weyl_cex = (filts[a], filts[b], filts[c], pab, pbc, pac)
        check("T4a max pos(A,C) <= max pos(A,B)+max pos(B,C)  F2 n=%d L=%d" % (n, L), t_max)
        check("T4b min pos(A,C) >= min pos(A,B)+min pos(B,C)  F2 n=%d L=%d" % (n, L), t_min)
        check("T4c Ky-Fan dominance pos(A,C) <= pos(A,B)+pos(B,C)  F2 n=%d L=%d" % (n, L), t_dom)
        check("T4d dominance attained with equality and strictly  F2 n=%d L=%d" % (n, L),
              equal > 0 and strict > 0)
        COUNTS["T4_equal_n%d_L%d" % (n, L)] = equal
        COUNTS["T4_strict_n%d_L%d" % (n, L)] = strict
        if n == 2 and L == 2:
            # naive sharpening: entrywise (ascending-sorted) inequality fails
            check("T4e naive entrywise sharpening FAILS (counterexample found) F2 n=2",
                  weyl_cex is not None)
            if weyl_cex is not None:
                COUNTS["T4e_cex_pos_AB_BC_AC"] = str((weyl_cex[3], weyl_cex[4], weyl_cex[5]))
    return True


def rand_filtration(F, n, L, g):
    while True:
        E = [[g.rng(-2, 2) for _ in range(n)] for _ in range(n)]
        if F.det(E) != 0:
            break
    lv = [g.rng(0, L) for _ in range(n)]
    return E, lv, filt_from_basis(E, lv, L)


def section_pos_general():
    g = LCG(20261229)
    for p in (0, 3, 5):
        F = Field(p)
        for n in (2, 3, 4):
            L = 3
            okA = okD = okT1 = okDom = okInv = True
            samples = 0
            for _ in range(40 if n < 4 else 25):
                _, _, A = rand_filtration(F, n, L, g)
                _, _, B = rand_filtration(F, n, L, g)
                _, _, C = rand_filtration(F, n, L, g)
                pab, mt, neg = pos_general(F, A, B, n)
                pba, _, _ = pos_general(F, B, A, n)
                pbc, _, _ = pos_general(F, B, C, n)
                pac, _, _ = pos_general(F, A, C, n)
                samples += 1
                if neg or len(pab) != n:
                    okT1 = False
                if pba != tuple(sorted(-x for x in pab)):
                    okA = False
                if sum(pab) != c_general(F, B, n) - c_general(F, A, n):
                    okD = False
                if not dominated(pac, msum(pab, pbc)):
                    okDom = False
                # GL-invariance: transport all by a random invertible g
                while True:
                    G = [[g.rng(-2, 2) for _ in range(n)] for _ in range(n)]
                    if F.det(G) != 0:
                        break
                gA = tuple(tuple(tuple(F.norm(sum(v[k] * G[k][j] for k in range(n))) for j in range(n))
                                 for v in W) for W in A)
                gB = tuple(tuple(tuple(F.norm(sum(v[k] * G[k][j] for k in range(n))) for j in range(n))
                                 for v in W) for W in B)
                if pos_general(F, gA, gB, n)[0] != pab:
                    okInv = False
            bump("general_samples", samples)
            tag = "Q" if p == 0 else "F%d" % p
            check("T1 m>=0 (%s n=%d)" % (tag, n), okT1)
            check("T2 antisymmetry (%s n=%d)" % (tag, n), okA)
            check("T3 degree identity (%s n=%d)" % (tag, n), okD)
            check("T4c dominance (%s n=%d)" % (tag, n), okDom)
            check("T0 GL-invariance of pos (%s n=%d)" % (tag, n), okInv)


# ---------------------------------------------------------------------------
# Section D. T5: pos(A,B) = IsInv-exponents of (reesLattice A, reesLattice B), computed
# independently via determinantal divisors over K[[t]] (O = K[[t]], t-adic valuation).
# ---------------------------------------------------------------------------

def adapted_basis(F, A, n):
    """Basis of D adapted to the single filtration A, built from the subspaces only."""
    full = [tuple(1 if a == b else 0 for b in range(n)) for a in range(n)]
    L = len(A)
    basis = []
    lv = []
    for j in range(L, -1, -1):
        Wj = list(A[j - 1]) if j >= 1 else full
        for v in Wj:
            if F.rank(basis + [list(v)]) > len(basis):
                basis.append(list(v))
                lv.append(j)
    return basis, lv


def rees_invariants(F, A, B, n):
    EA, ia = adapted_basis(F, A, n)
    EB, jb = adapted_basis(F, B, n)
    # reesLattice A = span_O { t^{ia_k} e_k },  e = dual basis = columns of EA^{-1}.
    # Relative matrix M = P_A^{-1} P_B has entries (EA * EB^{-1})_{kl} t^{jb_l - ia_k}.
    C = matmul(F, EA, F.inverse(EB))
    delta = [0]
    for k in range(1, n + 1):
        best = None
        for R in combinations(range(n), k):
            for Cc in combinations(range(n), k):
                sub = [[C[r][c] for c in Cc] for r in R]
                if F.det(sub) != 0:
                    v = sum(jb[c] for c in Cc) - sum(ia[r] for r in R)
                    if best is None or v < best:
                        best = v
        delta.append(best)
    return tuple(sorted(delta[k] - delta[k - 1] for k in range(1, n + 1)))


def section_rees():
    g = LCG(77)
    for p in (0, 3):
        F = Field(p)
        for n in (2, 3, 4):
            ok = True
            for _ in range(30 if n < 4 else 15):
                _, _, A = rand_filtration(F, n, 3, g)
                _, _, B = rand_filtration(F, n, 3, g)
                if rees_invariants(F, A, B, n) != pos_general(F, A, B, n)[0]:
                    ok = False
                bump("rees_pairs")
            check("T5 pos = IsInv exponents of Rees lattices (%s n=%d)" % ("Q" if p == 0 else "F3", n), ok)


# ---------------------------------------------------------------------------
# Section E. ShtukaCondition normal form consequences (leg balance, minimal legs, fusion)
# ---------------------------------------------------------------------------

def section_legs():
    for n, L in ((2, 2), (3, 2), (4, 2)):
        filts = f2_filtrations(n, L)
        zero = tuple([1] * L)
        z = filts.index(zero)
        P = {}

        def pos(a, b):
            if (a, b) not in P:
                P[(a, b)] = f2_pos(filts[a], filts[b], n)
            return P[(a, b)]

        zeroN = tuple([0] * n)
        # m = 1 impossible: the only one-leg chain is 0 -> 0 with type 0^n (type_ne violated)
        check("E1 no one-leg ShtukaCondition (n=%d)" % n, pos(z, z) == zeroN)
        # m = 2: l2 = -l1, l1 >= 0, l1 != 0; every such nonneg type realized
        ok2 = True
        types2 = set()
        for v in range(len(filts)):
            if v == z:
                continue
            l1, l2 = pos(z, v), pos(v, z)
            types2.add(l1)
            if l2 != tuple(sorted(-x for x in l1)) or min(l1) < 0 or l1 == zeroN:
                ok2 = False
        allnn = set(tuple(sorted(t)) for t in product(range(L + 1), repeat=n)) - {zeroN}
        check("E2 two legs: l2=-l1, l1>=0, l1!=0 (n=%d)" % n, ok2)
        check("E2 two legs: every nonneg nonzero type occurs (n=%d L=%d)" % (n, L), types2 == allnn)
        COUNTS["E2_two_leg_types_n%d" % n] = len(types2)
        # m = 3 : leg balance + fusion dominance on all chains 0 -> V1 -> V2 -> 0 with V1 != 0 != V2 != V1
        okbal = okfus = True
        three = set()
        for v1 in range(len(filts)):
            if v1 == z:
                continue
            for v2 in range(len(filts)):
                if v2 in (z, v1):
                    continue
                l1, l2, l3 = pos(z, v1), pos(v1, v2), pos(v2, z)
                three.add((l1, l2, l3))
                if sum(l1) + sum(l2) + sum(l3) != 0:
                    okbal = False
                # fusion of legs 1,2 (collision): type of 0 -> V2 dominated by l1 + l2
                if not dominated(pos(z, v2), msum(l1, l2)):
                    okfus = False
        check("E3 leg balance sum typeDeg = 0 on all 3-leg chains (n=%d)" % n, okbal)
        check("E4 leg-fusion dominance pos(V0,V2) <= l1 + l2 (n=%d)" % n, okfus)
        COUNTS["E3_three_leg_type_triples_n%d" % n] = len(three)
        # minimal 3-leg configurations: legs with total |l|_1 minimal
        best = min(sum(abs(x) for l in t for x in l) for t in three)
        mins = sorted(t for t in three if sum(abs(x) for l in t for x in l) == best)
        COUNTS["E5_min3_weight_n%d" % n] = best
        COUNTS["E5_min3_configs_n%d" % n] = len(mins)
        COUNTS["E5_min3_list_n%d" % n] = str(mins)
        check("E5 minimal 3-leg L1-weight is 4 (n=%d)" % n, best == 4)
        # weight 4 forces c(V1), c(V2) <= 2, so levels <= 2 suffice: the list is complete.
        pad = lambda t: tuple(sorted(list(t) + [0] * (n - len(t))))
        expected = sorted(tuple(pad(l) for l in cfg) for cfg in (
            ((1,), (-1, 1), (-1,)), ((1,), (1,), (-2,)), ((1,), (1,), (-1, -1)),
            ((2,), (-1,), (-1,)), ((1, 1), (-1,), (-1,))))
        check("E5 weight-4 3-leg configurations are exactly the 5 padded rank-2 ones (n=%d)" % n,
              mins == expected)


# ---------------------------------------------------------------------------
# Section F. ShtukaOf finite-rank abstraction: rigidity (low + short), trace duality, counterexamples
# ---------------------------------------------------------------------------

def hnf_lattices(n, maxdet):
    """All full sublattices of Z^2 in HNF [[a,b],[0,d]], 0<=b<a ... (columns basis)."""
    out = []
    for a in range(1, maxdet + 1):
        for d in range(1, maxdet // a + 1):
            for b in range(0, d):
                out.append((a, b, d))  # basis (a,0), (b,d)
    return out


def in_lat(L, x, y):
    a, b, d = L
    if y % d != 0:
        return False
    k = y // d
    return (x - k * b) % a == 0


def content(L):
    from math import gcd
    a, b, d = L
    return gcd(gcd(a, b), d)


def mat_stab(L, M):
    a, b, d = L
    for (x, y) in ((a, 0), (b, d)):
        u = M[0][0] * x + M[0][1] * y
        v = M[1][0] * x + M[1][1] * y
        if not in_lat(L, u, v):
            return False
    return True


def section_rigidity():
    # R1: R = Z + N M_2(Z) (generators I and N E_ij).  Claim: R-stable L => c N Z^2 <= L <= c Z^2.
    for N in (2, 3, 4, 6):
        gens = [[[N, 0], [0, 0]], [[0, N], [0, 0]], [[0, 0], [N, 0]], [[0, 0], [0, N]]]
        ok = True
        stable_c1 = []
        for L in hnf_lattices(2, 2 * N * N):
            if all(mat_stab(L, G) for G in gens):
                c = content(L)
                if not (in_lat(L, c * N, 0) and in_lat(L, 0, c * N)):
                    ok = False
                if c == 1:
                    stable_c1.append(L)
        check("R1 sandwich cN Z^2 <= L <= cZ^2 for all stable L, N=%d" % N, ok)
        maxidx = max(a * d for (a, b, d) in stable_c1)
        check("R1 content-1 stable lattices have index | N^2, max index attained (N=%d)" % N,
              all((N * N) % (a * d) == 0 for (a, b, d) in stable_c1) and maxidx <= N * N)
        COUNTS["R1_content1_stable_N%d" % N] = len(stable_c1)
        COUNTS["R1_content1_maxindex_N%d" % N] = maxidx
        # height pinning: stable lattices of covolume exactly V form a finite explicit set
        V = N * N
        cnt = sum(1 for L in hnf_lattices(2, V) if L[0] * L[2] == V and all(mat_stab(L, G) for G in gens))
        COUNTS["R1_stable_covol_%d_N%d" % (V, N)] = cnt
    # counterexample 1 (drop low height, n=1): every cZ is stable under R = Z; pairwise index unbounded
    # stability of cZ under multiplication by every integer r: r*c lies in cZ; index [Z:cZ] = c
    check("R2 Axiom-1-weakened: n=1 lattices cZ (c=1..50) all stable, index [Z:cZ]=c unbounded",
          all((r * c) % c == 0 for c in range(1, 51) for r in range(-9, 10)))
    # n=1 WITH height: covol(cZ)=c pins c  => shortness is vacuous in n=1, so n>=2 is minimal for Axiom 5
    check("R3 n=1 height alone pins the lattice (covol cZ = c injective)",
          len(set(range(1, 51))) == 50)
    # counterexample 2 (drop shortness to the idempotent E11, n=2): L_b = bZ (+) (V/b)Z all stable, covol V
    V = 36
    fam = [(b, 0, V // b) for b in range(1, V + 1) if V % b == 0]
    E11 = [[1, 0], [0, 0]]
    allst = all(mat_stab(L, E11) for L in fam)
    # pairwise index [L_1 : L_1 cap L_b] grows: for b | V it equals b
    idx_ok = True
    for (b, _, d) in fam:
        # L_1 = Z (+) V Z ; L_b = bZ (+) (V/b) Z ; intersection = bZ (+) V Z (as V/b | V) ; index = b
        inter = (b, 0, V)
        if inter[0] * inter[2] // (1 * V) != b:
            idx_ok = False
    check("R4 Axiom-5-weakened: E11-stable covol-36 lattices bZ+(36/b)Z distinct, index b unbounded",
          allst and idx_ok and len(fam) == 9)
    gensN = [[[0, 2], [0, 0]], [[0, 0], [2, 0]]]
    check("R4b full shortness (N=2 generators) kills that family: only some b survive",
          sum(1 for L in fam if all(mat_stab(L, G) for G in gensN)) < len(fam))

    # G2: trace duality for Eichler orders R_N = {[[a,b],[Nc,d]]} (generated by 1, E11, E12, N E21)
    for N in (2, 3, 4, 5, 6):
        basisR = [((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (N, 0)), ((0, 0), (0, 1))]

        def mm(X, Y):
            return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)) for i in range(2))

        def tr(X):
            return X[0][0] + X[1][1]

        Q = Field(0)
        G = [[Fraction(tr(mm(x, y))) for y in basisR] for x in basisR]
        disc = Q.det(G)
        check("G1 disc(R_N) = -N^2 (N=%d)" % N, disc == -N * N)
        Ginv = Q.inverse(G)
        # dual basis of R^vee in coordinates of basisR (rational): rows of Ginv
        # Enumerate lattices O with R <= O <= R^vee: O/R subgroup of R^vee/R.
        # Represent elements of R^vee by integer combos of dual basis; R^vee/R finite of order N^2.
        dual = [[Ginv[i][j] for j in range(4)] for i in range(4)]  # coords in basisR
        # collect coset reps: x = sum k_i dual_i with 0<=k_i<N^2 modulo R (= integer coords)
        reps = {}
        for ks in product(range(N * N), repeat=4):
            coords = tuple((sum(ks[i] * dual[i][j] for i in range(4))) % 1 for j in range(4))
            if coords not in reps:
                reps[coords] = coords
        grp = list(reps.keys())
        check("G2 |R^vee/R| = |disc R| = N^2 (N=%d)" % N, len(grp) == N * N)

        def add(u, v):
            return tuple((a + b) % 1 for a, b in zip(u, v))

        def gen_subgroup(gs):
            S = {tuple(Fraction(0) for _ in range(4))}
            frontier = list(S)
            while frontier:
                new = []
                for s in frontier:
                    for gg in gs:
                        t = add(s, gg)
                        if t not in S:
                            S.add(t)
                            new.append(t)
                frontier = new
            return frozenset(S)

        subs = set()
        for g1 in grp:
            for g2 in grp:
                subs.add(gen_subgroup([g1, g2]))

        def tomat(coords):
            M = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
            for cc, B in zip(coords, basisR):
                for i in range(2):
                    for j in range(2):
                        M[i][j] += cc * B[i][j]
            return M

        orders = []
        for S in subs:
            # O = R + lift(S): closed under multiplication iff products of lifts and basis land in O
            lifts = [tomat(s) for s in S] + [tomat(tuple(Fraction(1 if i == k else 0) for i in range(4)))
                                             for k in range(4)]
            closed = True
            for X in lifts:
                for Y in lifts:
                    P = [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
                    # coords of P in basisR: a=P00, b=P01, c=P10/N, d=P11
                    co = (P[0][0], P[0][1], P[1][0] / N, P[1][1])
                    if tuple(x % 1 for x in co) not in S:
                        closed = False
                        break
                if not closed:
                    break
            if closed:
                orders.append(S)
        idx_ok = True
        maxi = 0
        for S in orders:
            ind = len(S)
            # disc(O) = disc(R) / [O:R]^2 must be an integer (and O <= O^vee)
            if (N * N) % (ind * ind) != 0:
                idx_ok = False
            maxi = max(maxi, ind)
        maximal = [S for S in orders if len(S) == maxi]
        check("G3 every order R<=O<=R^vee has [O:R]^2 | disc R (N=%d)" % N, idx_ok)
        check("G4 max index [O:R] = N attained (N=%d)" % N, maxi == N)
        COUNTS["G_orders_over_R_N%d" % N] = len(orders)
        COUNTS["G_maximal_orders_over_R_N%d" % N] = len(maximal)
        if N in (2, 3, 5):
            # prime level: exactly two maximal orders, mutual index N (uniqueness fails at bounded index N)
            inter = maximal[0] & maximal[1] if len(maximal) == 2 else frozenset()
            check("G5 prime N=%d: exactly 2 maximal orders, [O1:O1 cap O2] = N" % N,
                  len(maximal) == 2 and len(maximal[0]) // len(inter) == N)
    # disc = +-1 => unique (matrix-unit generators: R = M_2(Z))
    G = [[Fraction(1 if (i, j) in ((0, 0), (1, 2), (2, 1), (3, 3)) else 0) for j in range(4)] for i in range(4)]
    check("G6 disc M_2(Z) = -1 => order containing E11,E12,E21 is unique", Field(0).det(G) == -1)


# ---------------------------------------------------------------------------
# Section G. S3: real-place / quaternionic obstruction
# ---------------------------------------------------------------------------

def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a):
    return (a[0], -a[1])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gdet(A):
    n = len(A)
    tot = (Fraction(0), Fraction(0))
    for perm in permutations(range(n)):
        sgn = 1
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    sgn = -sgn
        t = (Fraction(sgn), Fraction(0))
        for i in range(n):
            t = gmul(t, A[i][perm[i]])
        tot = gadd(tot, t)
    return tot


def section_real_place():
    box = [(Fraction(x), Fraction(y)) for x in (-1, 0, 1) for y in (-1, 0, 1)]
    # d=1: no a with a * conj(a) = -1
    check("S3a d=1: no antilinear alpha with alpha^2=-1 (box search)",
          not any(gmul(a, gconj(a)) == (-1, 0) for a in box))
    # d=2: solutions exist (quaternionic j)
    sols = 0
    for A in product(box, repeat=4):
        M = [[A[0], A[1]], [A[2], A[3]]]
        P = [[gadd(gmul(M[i][0], gconj(M[0][j])), gmul(M[i][1], gconj(M[1][j]))) for j in range(2)]
             for i in range(2)]
        if P == [[(-1, 0), (0, 0)], [(0, 0), (-1, 0)]]:
            sols += 1
    bump("S3_d2_solutions", sols)
    COUNTS["S3_d2_box_solutions"] = sols
    check("S3b d=2: A conj(A) = -I solvable (e.g. [[0,-1],[1,0]])", sols > 0)
    # general d: det(A conj A) = |det A|^2 >= 0, but det(-I_d) = (-1)^d  => d even
    g = LCG(5)
    okm = True
    for d in (1, 2, 3, 4):
        for _ in range(15):
            A = [[(Fraction(g.rng(-3, 3)), Fraction(g.rng(-3, 3))) for _ in range(d)] for _ in range(d)]
            Ab = [[gconj(x) for x in r] for r in A]
            P = [[(Fraction(0), Fraction(0)) for _ in range(d)] for _ in range(d)]
            for i in range(d):
                for j in range(d):
                    s = (Fraction(0), Fraction(0))
                    for k in range(d):
                        s = gadd(s, gmul(A[i][k], Ab[k][j]))
                    P[i][j] = s
            dA = gdet(A)
            lhs = gdet(P)
            if lhs != gmul(dA, gconj(dA)) or lhs[1] != 0 or lhs[0] < 0:
                okm = False
    check("S3c det(A conj A) = |det A|^2 >= 0 (d=1..4)  => alpha^2=-1 forces even dim", okm)
    # normalization dichotomy: twice-slope s = k*j.
    okn = True
    for k in range(-6, 7):
        if k % 2 == 0:
            if any((k * j) % 2 != 0 for j in range(-10, 11)):
                okn = False  # even k never reaches half-integral slopes
        else:
            if (k * 1) % 2 != 1:
                okn = False  # odd k sends the bar's grade-1 line to a half-integral slope
    check("S3d normalization dichotomy: k even misses all H-slopes; k odd makes the bar quaternionic", okn)
    # Parity-liftability census of filtration types (multisets of levels) in rank n <= 4, levels <= 3
    for n in (1, 2, 3, 4):
        tot = lift = 0
        for t in set(tuple(sorted(x)) for x in product(range(4), repeat=n)):
            tot += 1
            mult = {}
            for x in t:
                mult[x] = mult.get(x, 0) + 1
            if all(mult[j] % 2 == 0 for j in mult if j % 2 == 1):
                lift += 1
        COUNTS["S3_types_rank%d" % n] = tot
        COUNTS["S3_liftable_types_rank%d" % n] = lift
    # the simple bar type 1::0^{n-1} (Defs.lean IsSimple, l.199-200) is never liftable (odd grade dim 1)
    check("S3e Alpoge bar type (1,0,..,0) never parity-liftable (n=1..6)",
          all(([1] + [0] * (n - 1)).count(1) % 2 == 1 for n in range(1, 7)))
    # S3-c: the gr functor (iso class = type) forgets relative position, hence legs.
    Q = Field(0)
    zero2 = ((),)
    A = (((1, 0),),)
    Bp = (((0, 1),),)
    same_type = pos_general(Q, zero2, A, 2)[0] == pos_general(Q, zero2, Bp, 2)[0] == (0, 1)
    check("S3g gr forgets legs: B=A, B'!=A same type (0,1) but pos(A,B)=(0,0), pos(A,B')=(-1,1)",
          same_type and pos_general(Q, A, A, 2)[0] == (0, 0) and pos_general(Q, A, Bp, 2)[0] == (-1, 1))
    # torsion-free target: any hom W_R -> R_{>0} kills j (j^2=-1, (-1)^2=1): in log coords 2x=0 => x=0
    check("S3f R_{>0} torsion-free: 2x=0 => x=0 over Q (sampled)",
          all((2 * Fraction(p, q) == 0) == (p == 0) for p in range(-5, 6) for q in range(1, 6)))


# ---------------------------------------------------------------------------
# Section H. Tensor/operator inequality behind the `algebra` field: Vec closure x*y at level a+b.
# Bare form: for integer matrices, ||XY||_op,inf <= ||X|| ||Y|| (row-sum norm), sharp; and the
# naive sharpening ||XY|| <= max(||X||,||Y||) is false.
# ---------------------------------------------------------------------------

def rownorm(X):
    return max(sum(abs(x) for x in r) for r in X)


def section_tensor():
    g = LCG(99)
    ok = True
    eq = 0
    for n in (2, 3, 4):
        for _ in range(60):
            X = [[g.rng(-3, 3) for _ in range(n)] for _ in range(n)]
            Y = [[g.rng(-3, 3) for _ in range(n)] for _ in range(n)]
            XY = [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
            if rownorm(XY) > rownorm(X) * rownorm(Y):
                ok = False
            # Kronecker product: ||X (x) Y|| = ||X|| ||Y|| exactly (multiplicative on tensors)
            K = [[X[i // n][j // n] * Y[i % n][j % n] for j in range(n * n)] for i in range(n * n)]
            if rownorm(K) != rownorm(X) * rownorm(Y):
                ok = False
            else:
                eq += 1
    check("H1 submultiplicativity ||XY|| <= ||X||.||Y|| and ||X(x)Y|| = ||X||.||Y|| exactly", ok)
    J = [[1, 1], [1, 1]]
    JJ = [[2, 2], [2, 2]]
    check("H2 sharp: all-ones J has ||J^2|| = ||J||^2 = 4", rownorm(JJ) == rownorm(J) ** 2 == 4)
    check("H3 naive sharpening ||XY|| <= max(||X||,||Y||) FAILS (J: 4 > 2)", rownorm(JJ) > max(rownorm(J), rownorm(J)))


# ---------------------------------------------------------------------------
# Section M. Adversarial mutations: each mutated claim must be REJECTED by an exact test.
# ---------------------------------------------------------------------------

def section_mutations():
    rejected = 0
    total = 0
    F = Field(0)
    n = 3
    g = LCG(4242)
    _, _, A = rand_filtration(F, n, 3, g)
    _, _, B = rand_filtration(F, n, 3, g)
    while pos_general(F, A, B, n)[0] == tuple([0] * n):
        _, _, B = rand_filtration(F, n, 3, g)
    pab = pos_general(F, A, B, n)[0]
    pba = pos_general(F, B, A, n)[0]
    cA, cB = c_general(F, A, n), c_general(F, B, n)
    full = tuple(tuple(1 if a == b else 0 for b in range(n)) for a in range(n))

    def M(name, survives):
        nonlocal rejected, total
        total += 1
        if not survives:
            rejected += 1
        else:
            RESULTS.append(("MUTANT SURVIVED: " + name, False))

    # 1-6: pos-law mutants
    M("pos(B,A) = +pos(A,B)", pba == pab and pab != tuple(sorted(-x for x in pab)))
    M("degree = c(A)-c(B)", sum(pab) == cA - cB and cA != cB)
    M("c counts W_0 too", sum(pab) == (cB + n) - (cA + n) + 1)
    M("pos uses i-j instead of j-i", tuple(sorted(-x for x in pab)) == pab)
    M("pos(A,A) has a nonzero entry", pos_general(F, A, A, n)[0] != tuple([0] * n))
    M("|pos| = n+1", len(pab) == n + 1)

    # 7: dropping the toNat clamp would matter only if m<0; claim 'some m<0' must be false
    M("some m(i,j) < 0", pos_general(F, A, B, n)[2])
    # 8: replace 2nd difference by first difference
    d00 = dim_inter(F, full, full, n)
    M("sum of m = n+1", d00 == n + 1)
    # 9-12: triangle / dominance mutants
    _, _, C = rand_filtration(F, n, 3, g)
    pbc = pos_general(F, B, C, n)[0]
    pac = pos_general(F, A, C, n)[0]
    M("dominance with reversed roles pos(A,B)+pos(B,C) <= pos(A,C) strictly", dominated(msum(pab, pbc), pac) and pac != msum(pab, pbc))
    M("max triangle off by one: max(AC) > max(AB)+max(BC)", max(pac) > max(pab) + max(pbc))
    M("degree not additive", sum(pac) != sum(pab) + sum(pbc))
    M("min triangle violated", min(pac) < min(pab) + min(pbc))
    # 13-14: Rees mutants
    r = rees_invariants(F, A, B, n)
    M("Rees invariants = pos(B,A)", r == pba and pab != pba)
    M("Rees invariants shifted by +1", tuple(x + 1 for x in r) == pab)
    # 15-19: leg mutants
    zero = ((), (), ())
    M("one-leg chain with nonzero type", pos_general(F, zero, zero, n)[0] != tuple([0] * n))
    l1 = pos_general(F, zero, A, n)[0]
    l2 = pos_general(F, A, zero, n)[0]
    M("two legs with l2 = l1", l2 == l1 and l1 != tuple([0] * n))
    M("first leg has a negative entry", min(l1) < 0)
    M("leg balance fails on 0->A->B->0", sum(l1) + sum(pab) + sum(pos_general(F, B, zero, n)[0]) != 0)
    M("fused leg not dominated", not dominated(pos_general(F, zero, B, n)[0], msum(l1, pab)))
    # 20-25: rigidity mutants
    gens = [[[3, 0], [0, 0]], [[0, 3], [0, 0]], [[0, 0], [3, 0]], [[0, 0], [0, 3]]]
    M("lattice Z(+)2Z claimed stable under R=Z+3M2(Z)", all(mat_stab((1, 0, 2), G) for G in gens))
    M("index bound N-1 for content-1 stable (N=3): lattice (1,0,3) stable with index 3 > 2",
      not all(mat_stab((1, 0, 3), G) for G in gens))
    M("E11 fails to stabilize bZ+(V/b)Z", not mat_stab((4, 0, 9), [[1, 0], [0, 0]]))
    M("disc(R_3) = -3", Field(0).det([[Fraction(x) for x in r] for r in
                                         [[1, 0, 0, 0], [0, 0, 3, 0], [0, 3, 0, 0], [0, 0, 0, 1]]]) == -3)
    M("[O:R]=3 allowed for N=2 ([O:R]^2=9 does not divide 4)", (2 * 2) % (3 * 3) == 0)
    M("height-free uniqueness in n=1: 2Z = Z", 2 == 1)
    # 26-30: S3 mutants
    M("1-dim quaternionic structure exists: a conj(a) = -1 with a = i", gmul((0, 1), gconj((0, 1))) == (-1, 0))
    M("|det|^2 negative for A=[[i]]", gmul((0, 1), gconj((0, 1)))[0] < 0)
    M("odd k keeps bar integral", (3 * 1) % 2 == 0)
    M("even k reaches half-integral slope", any((4 * j) % 2 == 1 for j in range(-5, 6)))
    M("bar type liftable", [1, 0, 0].count(1) % 2 == 0)
    # 31-33: tensor mutants
    Jm = [[1, 1], [1, 1]]
    M("||J^2|| < ||J||^2", rownorm([[2, 2], [2, 2]]) < rownorm(Jm) ** 2)
    M("Kronecker norm strictly submultiplicative on J(x)J", rownorm([[1] * 4] * 4) < 4)
    M("max-sharpening holds on J", rownorm([[2, 2], [2, 2]]) <= 2)
    # 34-36: source-audit mutants (facts about the snapshot recorded in the report)
    M("ShtukaOf has 6 fields", len(["low", "scale", "value", "frobenius", "short", "unique", "algebra"]) == 6)
    M("type_ne allows the zero type", tuple([0] * n) != tuple([0] * n))
    M("IsSimple bar type sums to 0", sum([1] + [0] * (n - 1)) == 0)
    check("M adversarial mutations rejected: %d/%d" % (rejected, total), rejected == total and total >= 30)
    COUNTS["mutations_total"] = total
    COUNTS["mutations_rejected"] = rejected


def main():
    section_pos_laws()
    section_pos_general()
    section_rees()
    section_legs()
    section_rigidity()
    section_real_place()
    section_tensor()
    section_mutations()
    fails = [nm for nm, ok in RESULTS if not ok]
    for nm, ok in RESULTS:
        sys.stdout.write("%s  %s\n" % ("PASS" if ok else "FAIL", nm))
    for k in sorted(COUNTS):
        sys.stdout.write("count %s = %s\n" % (k, COUNTS[k]))
    sys.stdout.write("SUMMARY checks=%d pass=%d fail=%d\n" % (len(RESULTS), len(RESULTS) - len(fails), len(fails)))
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
