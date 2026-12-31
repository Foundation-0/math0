#!/usr/bin/env python3
"""verify_bh12_abelian_cores.py -- independent zero-float exact verifier for the
bordered abelian-group-developed core search for Butson Hadamard matrices BH(n,12).

Scope (honest): this verifier certifies facts about BORDERED matrices
[[1, 1...1], [1...1, C]] whose (n-1)x(n-1) core C is developed over an abelian
group G of order n-1 (C_{x,y} = c(x-y)), plus one exact CMS-LP witness check.
It does NOT prove unconditional nonexistence of BH(15,12) or BH(17,12).

Certified parts:
  A. Exact Z[zeta_12] ring arithmetic (4-tuple integer basis, reduction
     zeta^4 = zeta^2 - 1, zero floats) and the explicit bordered Z6-core
     BH(7,12) witness: full 7x7 Hermitian orthogonality checked entry-exactly,
     plus an independent re-derivation of the whole n=7 search
     (pool=78, sumpairs=72, solutions=12) with every solution re-verified as a
     complete BH(7,12) matrix.  Positive control: the search primitives do not
     false-exclude genuine solutions.
  B. Exact sum-pair obstruction certificate for BH(15,12) over Z14 (and Z7xZ2,
     same subgroup K=Z7): an independent meet-in-the-middle over all 282,240
     pool assignments in exact Z[zeta_12] arithmetic finds ZERO pairs satisfying
     the necessary sum + character-norm conditions (sumpairs = 0), so no
     bordered Z14- or Z7xZ2-developed core exists.  The reduction from
     character norms to autocorrelation vectors is machine-checked on the n=7
     positive control (both directions, 72 real pairs) and on exact Z[zeta_84]
     sample cross-checks; the character-sum identity behind Fourier inversion
     is verified exactly in Z[zeta_84].
  C. Exact CMS (Czifra-Matolcsi-Szolosi) LP feasibility witness check for
     (n,q) = (17,12): the 4-class weight witness (23/2, 2/3, 17/6, 1) is
     verified exactly (sum = 16 = n-1, positivity, vanishing classes, all 43
     final constraint rows 1 + sum w_X phi_X(z) >= lb(z) with phi recomputed
     independently in exact rational arithmetic and cross-checked against an
     independent exact int128 table), the vanishing-class enumeration
     (214 classes), the 2-value z-family (41 classes) and the full z-class
     count (459,927 Galois classes of count vectors, via an exact Burnside
     count) are all re-derived independently.
     LIMITATION (documented, not hidden): the claim "no violated constraint
     among all 459,927 z-classes" produced by the exploration column-generation
     loop rests on a floating-point separation oracle; this verifier exactly
     certifies the final 43-row constraint set, the witness arithmetic and all
     enumerations, but does not re-run an exact all-z separation.

Runs under: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.
Zero floating point anywhere: all arithmetic is on Python ints and Fractions.
No bare assert statements (they would be stripped under -O); every check goes
through check() which raises VerifierError.
"""

import sys
import itertools
from fractions import Fraction
from math import gcd, comb, factorial


class VerifierError(Exception):
    pass


_CHECKS = [0]


def check(cond, msg):
    """The only verification primitive. Raises on failure (works under -O)."""
    _CHECKS[0] += 1
    if not cond:
        raise VerifierError("CHECK FAILED: " + msg)


# ---------------------------------------------------------------------------
# Exact Z[zeta_12]: elements are 4-tuples (c0,c1,c2,c3) meaning
# c0 + c1*z + c2*z^2 + c3*z^3 with z = zeta_12, z^4 = z^2 - 1 (Phi_12 =
# x^4 - x^2 + 1).  All coefficients are Python ints; no floats anywhere.
# ---------------------------------------------------------------------------

Z12_POW = [
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    (-1, 0, 1, 0), (0, -1, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0),
    (0, 0, -1, 0), (0, 0, 0, -1), (1, 0, -1, 0), (0, 1, 0, -1),
]
# sanity of the power table itself is checked in part A against z^4 = z^2 - 1.
_Z12_RED = [Z12_POW[k % 12] for k in range(13)]  # z^k for k <= 12 (products i+j <= 6)

Z12_ZERO = (0, 0, 0, 0)
Z12_ONE = (1, 0, 0, 0)


def z12_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def z12_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def z12_neg(a):
    return (-a[0], -a[1], -a[2], -a[3])


def z12_mul(a, b):
    r0 = r1 = r2 = r3 = 0
    for i in range(4):
        ai = a[i]
        if ai:
            for j in range(4):
                bj = b[j]
                if bj:
                    t = ai * bj
                    v = _Z12_RED[i + j]
                    r0 += t * v[0]
                    r1 += t * v[1]
                    r2 += t * v[2]
                    r3 += t * v[3]
    return (r0, r1, r2, r3)


def z12_conj(a):
    """Complex conjugation zeta -> zeta^-1 (exact, coefficient-wise)."""
    r0 = r1 = r2 = r3 = 0
    for i in range(4):
        ai = a[i]
        if ai:
            v = Z12_POW[(12 - i) % 12]
            r0 += ai * v[0]
            r1 += ai * v[1]
            r2 += ai * v[2]
            r3 += ai * v[3]
    return (r0, r1, r2, r3)


def z12_norm2(a):
    """|a|^2 = a * conj(a), exact in Z[zeta_12]."""
    return z12_mul(a, z12_conj(a))


def z12_pow_small(a, k):
    r = Z12_ONE
    for _ in range(k):
        r = z12_mul(r, a)
    return r


def z12_sum_root(exps):
    """Sum of zeta_12^e over a list of exponents, exact."""
    s0 = s1 = s2 = s3 = 0
    for e in exps:
        v = Z12_POW[e % 12]
        s0 += v[0]
        s1 += v[1]
        s2 += v[2]
        s3 += v[3]
    return (s0, s1, s2, s3)


# ---------------------------------------------------------------------------
# Generic exact cyclotomic integer ring Z[zeta_M] (power basis, integer
# reduction modulo Phi_M).  Used for Z[zeta_84] cross-checks in part B.
# Elements are tuples of PH ints (PH = phi(M)).
# ---------------------------------------------------------------------------

def cyclo_coeffs(m):
    """Integer coefficients of Phi_m, low degree first (exact polynomial
    division over Z)."""
    def polydiv(a, b):
        a = list(a)
        out = [0] * (len(a) - len(b) + 1)
        for k in range(len(a) - len(b), -1, -1):
            f = a[k + len(b) - 1] // b[-1]
            out[k] = f
            for j in range(len(b)):
                a[k + j] -= f * b[j]
        check(all(v == 0 for v in a[:len(b) - 1]), "polydiv exact for Phi_%d" % m)
        return out
    p = [-1] + [0] * (m - 1) + [1]
    for d in range(1, m):
        if m % d == 0:
            p = polydiv(p, cyclo_coeffs(d))
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


class Cyclo:
    """Exact Z[zeta_M] in the power basis 1, z, ..., z^(PH-1)."""

    def __init__(self, m):
        self.m = m
        self.phi = cyclo_coeffs(m)
        self.ph = len(self.phi) - 1
        # RED[k] = power-basis vector of z^k for k = 0 .. m-1
        self.red = []
        cur = [0] * self.ph
        cur[0] = 1
        for k in range(m):
            self.red.append(tuple(cur))
            nx = [0] * (self.ph + 1)
            for j in range(self.ph):
                nx[j + 1] = cur[j]
            f = nx[self.ph]
            for j in range(self.ph + 1):
                nx[j] -= f * self.phi[j]
            cur = nx[:self.ph]

    def root(self, k):
        return self.red[k % self.m]

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def mul(self, a, b):
        m, ph = self.m, self.ph
        t = [0] * (2 * ph - 1)
        for i in range(ph):
            ai = a[i]
            if ai:
                for j in range(ph):
                    bj = b[j]
                    if bj:
                        t[i + j] += ai * bj
        r = [0] * ph
        for k in range(2 * ph - 1):
            tk = t[k]
            if tk:
                v = self.red[k % m]
                for j in range(ph):
                    r[j] += tk * v[j]
        return tuple(r)

    def conj(self, a):
        m, ph = self.m, self.ph
        r = [0] * ph
        for i in range(ph):
            ai = a[i]
            if ai:
                v = self.red[(m - i) % m]
                for j in range(ph):
                    r[j] += ai * v[j]
        return tuple(r)

    def mul_root(self, a, j):
        """Multiply by zeta^j (exact shift-and-reduce)."""
        m, ph = self.m, self.ph
        r = [0] * ph
        for i in range(ph):
            ai = a[i]
            if ai:
                v = self.red[(i + j) % m]
                for k in range(ph):
                    r[k] += ai * v[k]
        return tuple(r)

    def norm2(self, a):
        return self.mul(a, self.conj(a))

    def embed_z12(self, a):
        """Ring hom Z[zeta_12] -> Z[zeta_M] for M a multiple of 12:
        zeta_12 |-> zeta_M^(M/12)."""
        check(self.m % 12 == 0, "embed_z12 requires 12 | M")
        step = self.m // 12
        r = [0] * self.ph
        for i in range(4):
            ai = a[i]
            if ai:
                v = self.red[(i * step) % self.m]
                for j in range(self.ph):
                    r[j] += ai * v[j]
        return tuple(r)


# ---------------------------------------------------------------------------
# Part A: Z[zeta_12] arithmetic self-tests + bordered Z6-core BH(7,12)
# ---------------------------------------------------------------------------

def part_a_z12_selftests():
    z = (0, 1, 0, 0)
    # Phi_12(z) = z^4 - z^2 + 1 = 0
    check(z12_add(z12_sub(z12_pow_small(z, 4), z12_pow_small(z, 2)), Z12_ONE) == Z12_ZERO,
          "zeta^4 - zeta^2 + 1 = 0")
    check(z12_pow_small(z, 12) == Z12_ONE, "zeta^12 = 1")
    check(z12_pow_small(z, 6) == z12_neg(Z12_ONE), "zeta^6 = -1")
    check(z12_conj(z) == Z12_POW[11], "conj(zeta) = zeta^11")
    # power table consistency: Z12_POW[k] really is z^k
    for k in range(12):
        check(z12_pow_small(z, k) == Z12_POW[k], "power table entry %d" % k)
    # ring identities on a deterministic pseudo-random sample (fixed seed,
    # integer-only LCG so no float and no platform dependence)
    seed = 88172645463325252
    def rnd():
        nonlocal seed
        seed = (seed * 2862933555777941757 + 3037000493) % (1 << 64)
        return (seed >> 33) % 11 - 5
    for _ in range(300):
        a = tuple(rnd() for _ in range(4))
        b = tuple(rnd() for _ in range(4))
        c = tuple(rnd() for _ in range(4))
        check(z12_mul(a, b) == z12_mul(b, a), "Z12 commutativity")
        check(z12_mul(z12_mul(a, b), c) == z12_mul(a, z12_mul(b, c)), "Z12 associativity")
        check(z12_mul(a, z12_add(b, c)) == z12_add(z12_mul(a, b), z12_mul(a, c)),
              "Z12 distributivity")
        check(z12_conj(z12_conj(a)) == a, "Z12 conjugation involutive")
        check(z12_conj(z12_mul(a, b)) == z12_mul(z12_conj(a), z12_conj(b)),
              "Z12 conjugation multiplicative")
        check(z12_norm2(a) == z12_mul(a, z12_conj(a)), "Z12 norm definition")
    # |zeta^k|^2 = 1 for all k
    for k in range(12):
        check(z12_norm2(Z12_POW[k]) == Z12_ONE, "|zeta^%d|^2 = 1" % k)
    print("PASS A1: exact Z[zeta_12] ring arithmetic self-tests (%d checks)" % _CHECKS[0])


# Bordered Z6-core BH(7,12) witnesses as printed by the audited core_search
# (fresh re-run, kappa=1): c(2k) = zeta^e[k] on K = {0,2,4}, c(2k+1) = zeta^o[k].
BH7_WITNESSES = [
    ((8, 2, 2), (6, 10, 6)),
    ((6, 6, 2), (4, 10, 10)),
    ((2, 8, 2), (6, 6, 10)),
    ((10, 10, 4), (2, 6, 6)),
    ((6, 2, 6), (10, 10, 4)),
]


def bh7_core_from_eo(e, o):
    """Core c: Z6 -> Z/12 from the (e, o) split with K = {0,2,4}, g = 1."""
    c = [0] * 6
    for k in range(3):
        c[2 * k] = e[k] % 12
        c[2 * k + 1] = o[k] % 12
    return c


def verify_bh7_matrix(c):
    """Full exact 7x7 Hermitian orthogonality of the bordered matrix
    M[0][j] = 1, M[i][0] = 1, M[i][j] = zeta^c[(i-1)-(j-1) mod 6]."""
    n = 7
    M = [[0] * n for _ in range(n)]
    for j in range(n):
        M[0][j] = 0
    for i in range(1, n):
        M[i][0] = 0
        for j in range(1, n):
            M[i][j] = c[(i - 1 - (j - 1)) % 6]
    for i in range(n):
        for j in range(n):
            check(0 <= M[i][j] < 12, "entry is a 12th root of unity")
        # self inner product: sum_j |M[i][j]|^2 = 7 exactly
        s = Z12_ZERO
        for j in range(n):
            s = z12_add(s, z12_norm2(Z12_POW[M[i][j]]))
        check(s == (7, 0, 0, 0), "row %d self inner product = 7" % i)
        for l in range(i + 1, n):
            t = Z12_ZERO
            for j in range(n):
                t = z12_add(t, Z12_POW[(M[i][j] - M[l][j]) % 12])
            check(t == Z12_ZERO, "rows %d and %d orthogonal" % (i, l))


def part_a_witness():
    for (e, o) in BH7_WITNESSES:
        c = bh7_core_from_eo(e, o)
        # bordered core condition: sum c = -1 exactly
        check(z12_sum_root(c) == (-1, 0, 0, 0), "sum c = -1 for witness %s" % ((e, o),))
        # character conditions of Z6 directly: |chi_j(c)|^2 = 7, j = 1..5
        # chi_j(c) = sum_g zeta12^(c[g] + 2*j*g)   (zeta_6 = zeta_12^2)
        for j in range(1, 6):
            t = z12_sum_root([(c[g] + 2 * j * g) % 12 for g in range(6)])
            check(z12_norm2(t) == (7, 0, 0, 0), "witness %s: |chi_%d(c)|^2 = 7" % ((e, o), j))
        verify_bh7_matrix(c)
    print("PASS A2: bordered Z6-core BH(7,12) witness verified entry-exactly "
          "(5 witnesses x full 7x7 orthogonality + character norms)")


def part_a_n7_rederivation():
    """Independent re-derivation of the entire n=7 bordered Z6-core search.

    G = Z6, K = {0,2,4} ~ Z3, g = 1, kappa = 1.  c(2k) = zeta^e[k],
    c(2k+1) = zeta^o[k].  Characters chi_j (j in Z6) restrict to psi_{j mod 3}
    on K with chi_j(g) = zeta_6^j; chi_{j+3} = psi_j - zeta_6^j * (odd part).
    Conditions: sum c = E_0 + O_0 = -1; |chi_j(c)|^2 = 7 for j = 1..5, which
    (pairing j and j+3) splits into |E_j|^2 + |O_j|^2 = 7 and
    Re(conj(E_j) zeta_6^j O_j) = 0 for j = 1, 2, plus |E_0 - O_0|^2 = 7.
    All arithmetic exact in Z[zeta_12] (zeta_3 = zeta_12^4, zeta_6 = zeta_12^2).
    """
    n, m = 7, 3

    def charK(exps, j):
        # psi_j(exps) = sum_k zeta12^(exps[k] + 4*j*k)  (character of K = Z3)
        return z12_sum_root([(exps[k] + 4 * j * k) % 12 for k in range(m)])

    def in_pool(E0):
        w = (2 * E0[0] + 1, 2 * E0[1], 2 * E0[2], 2 * E0[3])
        return z12_norm2(w) == (n, 0, 0, 0)

    pool = []
    for e in itertools.product(range(12), repeat=3):
        E0 = charK(e, 0)
        if in_pool(E0):
            pool.append((e, E0, charK(e, 1), charK(e, 2)))
    check(len(pool) == 78, "n=7 pool size = 78 (got %d)" % len(pool))

    # --- direct character-norm pairing (no reduction lemma used) ---
    by_o = {}
    for o in itertools.product(range(12), repeat=3):
        O0 = charK(o, 0)
        if in_pool(O0):
            key = (O0, z12_norm2(charK(o, 1)), z12_norm2(charK(o, 2)))
            by_o.setdefault(key, []).append(o)
    direct_pairs = set()
    for (e, E0, E1, E2) in pool:
        need_O0 = (-1 - E0[0], -E0[1], -E0[2], -E0[3])
        need1 = z12_sub((n, 0, 0, 0), z12_norm2(E1))
        need2 = z12_sub((n, 0, 0, 0), z12_norm2(E2))
        for o in by_o.get((need_O0, need1, need2), []):
            direct_pairs.add((e, o))
    check(len(direct_pairs) == 72, "n=7 sumpairs = 72 direct (got %d)" % len(direct_pairs))

    # --- autocorrelation (r-vector) pairing: the reduction used in part B ---
    def rvec(exps):
        # r(d) = sum_k zeta^(exps[k] - exps[k-d]) for d = 1, 2 (K = Z3)
        out = []
        for d in range(1, m):
            out.append(z12_sum_root([(exps[k] - exps[(k - d) % m]) % 12 for k in range(m)]))
        return out

    rkeys = {}
    for (e, E0, E1, E2) in pool:
        key = tuple(E0) + tuple(x for r in rvec(e) for x in r)
        rkeys.setdefault(key, []).append(e)

    def comp_key(key):
        # pair conditions: sum(o) = -1 - sum(e) and r_o(d) = -1 - r_e(d),
        # where -1 is the Z[zeta_12] element (-1,0,0,0): only the constant
        # coordinate of each 4-tuple block is decremented.
        out = []
        for i in range(0, len(key), 4):
            b = key[i:i + 4]
            out.extend((-1 - b[0], -b[1], -b[2], -b[3]))
        return tuple(out)

    r_pairs = set()
    for (e, E0, E1, E2) in pool:
        rv = rvec(e)
        key = tuple(E0) + tuple(x for r in rv for x in r)
        for o in rkeys.get(comp_key(key), []):
            r_pairs.add((e, o))
    check(len(r_pairs) == 72, "n=7 sumpairs = 72 via r-vectors (got %d)" % len(r_pairs))
    # end-to-end validation of the reduction lemma on real data (both
    # directions exercised: 12 positive pairs, 60 negative pairs):
    check(direct_pairs == r_pairs,
          "n=7: character-norm pairs and autocorrelation pairs coincide (lemma)")

    # --- cross-term filter -> solutions, each verified as a full BH(7,12) ---
    sols = []
    for (e, o) in sorted(direct_pairs):
        E1, E2 = charK(e, 1), charK(e, 2)
        O1, O2 = charK(o, 1), charK(o, 2)
        ok = True
        for j, (Ej, Oj) in ((1, (E1, O1)), (2, (E2, O2))):
            x = z12_mul(z12_mul(z12_conj(Ej), Z12_POW[(2 * j) % 12]), Oj)
            if z12_add(x, z12_conj(x)) != Z12_ZERO:
                ok = False
                break
        if ok:
            sols.append((e, o))
    check(len(sols) == 12, "n=7 solutions = 12 (got %d)" % len(sols))
    for (e, o) in sols:
        verify_bh7_matrix(bh7_core_from_eo(e, o))
    # the 5 witnesses printed by the C++ search must each satisfy the full
    # solution conditions directly (pool + sum + norms + cross terms)
    for (e, o) in BH7_WITNESSES:
        e, o = tuple(e), tuple(o)
        E0, E1, E2 = charK(e, 0), charK(e, 1), charK(e, 2)
        O0, O1, O2 = charK(o, 0), charK(o, 1), charK(o, 2)
        check(in_pool(E0) and in_pool(O0), "C++ witness in pool")
        check(z12_add(E0, O0) == (-1, 0, 0, 0), "C++ witness sum condition")
        for j, (Ej, Oj) in ((1, (E1, O1)), (2, (E2, O2))):
            check(z12_add(z12_norm2(Ej), z12_norm2(Oj)) == (7, 0, 0, 0),
                  "C++ witness norm condition j=%d" % j)
            x = z12_mul(z12_mul(z12_conj(Ej), Z12_POW[(2 * j) % 12]), Oj)
            check(z12_add(x, z12_conj(x)) == Z12_ZERO, "C++ witness cross term j=%d" % j)
    print("PASS A3: independent n=7 re-derivation reproduces pool=78, sumpairs=72, "
          "solutions=12; all 12 solutions verified as complete BH(7,12) matrices; "
          "reduction lemma validated end-to-end on 72 real pairs")


CMS_CLASSES = [
    (3, 2, 0, 1, 2, 1, 2, 2, 1, 1, 1, 1),
    (3, 2, 1, 1, 1, 1, 3, 1, 1, 2, 1, 0),
    (5, 0, 0, 2, 3, 0, 2, 0, 3, 2, 0, 0),
    (6, 0, 0, 1, 3, 0, 3, 0, 3, 1, 0, 0),
]
CMS_WEIGHTS = [
    '23/2',
    '2/3',
    '17/6',
    '1',
]
CMS_ZS = [
    (17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (5, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (5, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (11, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (1, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0),
    (5, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0),
    (9, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0),
    (13, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0),
    (2, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0),
    (5, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0),
    (8, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0),
    (11, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0),
    (14, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0),
    (1, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0),
    (3, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0),
    (5, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0),
    (7, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0),
    (9, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0),
    (11, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0),
    (13, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0),
    (15, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0),
    (0, 10, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 6, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0),
    (0, 4, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0),
    (0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0),
    (0, 0, 3, 14, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 15, 2, 0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 4, 0, 13, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 10, 0, 7, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 16, 0, 1, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 2, 0, 0, 15, 0, 0, 0, 0, 0),
    (0, 0, 0, 6, 0, 0, 11, 0, 0, 0, 0, 0),
    (0, 0, 0, 10, 0, 0, 7, 0, 0, 0, 0, 0),
    (0, 0, 0, 14, 0, 0, 3, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 3, 0, 14, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 9, 0, 8, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 15, 0, 2, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 16, 0, 0, 0, 1, 0, 0, 0),
    (0, 0, 0, 0, 13, 0, 0, 0, 4, 0, 0, 0),
    (0, 0, 0, 0, 10, 0, 0, 0, 7, 0, 0, 0),
    (0, 0, 1, 0, 1, 0, 15, 0, 0, 0, 0, 0),
    (0, 0, 1, 0, 15, 0, 0, 0, 0, 0, 1, 0),
]
CMS_PHI = [
    ['14820309504000/14820309504000', '9880206336000/9880206336000', '41167526400/41167526400', '9148339200/9148339200'],
    ['-2395008000/14820309504000', '-2395008000/9880206336000', '0/41167526400', '8870400/9148339200'],
    ['23950080000/14820309504000', '3991680000/9880206336000', '-79833600/41167526400', '11827200/9148339200'],
    ['-13172544000/14820309504000', '-2794176000/9880206336000', '-3326400/41167526400', '-3696000/9148339200'],
    ['-2615348736000/14820309504000', '1743565824000/9880206336000', '21794572800/41167526400', '-4843238400/9148339200'],
    ['19160064000/14820309504000', '9580032000/9880206336000', '718502400/41167526400', '62092800/9148339200'],
    ['-3657830400/14820309504000', '-8128512000/9880206336000', '-409812480/41167526400', '-33116160/9148339200'],
    ['0/14820309504000', '41513472000/9880206336000', '2144862720/41167526400', '207567360/9148339200'],
    ['1089728640000/14820309504000', '-908107200000/9880206336000', '8475667200/41167526400', '1883481600/9148339200'],
    ['33530112000/14820309504000', '-56681856000/9880206336000', '931392000/41167526400', '206976000/9148339200'],
    ['-10363852800/14820309504000', '-12395980800/9880206336000', '428440320/41167526400', '95208960/9148339200'],
    ['-41912640000/14820309504000', '-2794176000/9880206336000', '661953600/41167526400', '147100800/9148339200'],
    ['-283329446400/14820309504000', '72648576000/9880206336000', '3571888320/41167526400', '793752960/9148339200'],
    ['871782912000/14820309504000', '-1743565824000/9880206336000', '21794572800/41167526400', '6995788800/9148339200'],
    ['-174356582400/14820309504000', '290594304000/9880206336000', '2905943040/41167526400', '3497894400/9148339200'],
    ['67060224000/14820309504000', '-89413632000/9880206336000', '-1037836800/41167526400', '1076275200/9148339200'],
    ['-42674688000/14820309504000', '42674688000/9880206336000', '0/41167526400', '-269068800/9148339200'],
    ['42674688000/14820309504000', '-28449792000/9880206336000', '484323840/41167526400', '-538137600/9148339200'],
    ['-67060224000/14820309504000', '22353408000/9880206336000', '-691891200/41167526400', '269068800/9148339200'],
    ['174356582400/14820309504000', '0/9880206336000', '-207567360/41167526400', '2152550400/9148339200'],
    ['-871782912000/14820309504000', '-290594304000/9880206336000', '9686476800/41167526400', '5112307200/9148339200'],
    ['0/14820309504000', '508032000/9880206336000', '-12700800/41167526400', '0/9148339200'],
    ['0/14820309504000', '-399168000/9880206336000', '9979200/41167526400', '3696000/9148339200'],
    ['0/14820309504000', '4151347200/9880206336000', '-34594560/41167526400', '0/9148339200'],
    ['0/14820309504000', '0/9880206336000', '0/41167526400', '0/9148339200'],
    ['-21794572800/14820309504000', '14529715200/9880206336000', '181621440/41167526400', '-40360320/9148339200'],
    ['108972864000/14820309504000', '-108972864000/9880206336000', '0/41167526400', '-134534400/9148339200'],
    ['-68497228800/14820309504000', '24908083200/9880206336000', '103783680/41167526400', '7687680/9148339200'],
    ['9906624000/14820309504000', '-4572288000/9880206336000', '38102400/41167526400', '-6585600/9148339200'],
    ['-1743565824000/14820309504000', '1743565824000/9880206336000', '0/41167526400', '2152550400/9148339200'],
    ['0/14820309504000', '-203212800/9880206336000', '1693440/41167526400', '-2634240/9148339200'],
    ['435891456000/14820309504000', '435891456000/9880206336000', '10897286400/41167526400', '2287084800/9148339200'],
    ['-14370048000/14820309504000', '-1596672000/9880206336000', '39916800/41167526400', '-122707200/9148339200'],
    ['9144576000/14820309504000', '-7112448000/9880206336000', '-279417600/41167526400', '93139200/9148339200'],
    ['-87178291200/14820309504000', '145297152000/9880206336000', '5085400320/41167526400', '-887927040/9148339200'],
    ['152562009600/14820309504000', '72648576000/9880206336000', '181621440/41167526400', '-13453440/9148339200'],
    ['-3048192000/14820309504000', '-3454617600/9880206336000', '-18627840/41167526400', '376320/9148339200'],
    ['-217945728000/14820309504000', '254270016000/9880206336000', '-1210809600/41167526400', '269068800/9148339200'],
    ['-3487131648000/14820309504000', '-581188608000/9880206336000', '19372953600/41167526400', '4305100800/9148339200'],
    ['43589145600/14820309504000', '91329638400/9880206336000', '1625944320/41167526400', '361320960/9148339200'],
    ['31243968000/14820309504000', '36070272000/9880206336000', '512265600/41167526400', '113836800/9148339200'],
    ['381405024000/14820309504000', '-326918592000/9880206336000', '-1362160800/41167526400', '639038400/9148339200'],
    ['108972864000/14820309504000', '-290594304000/9880206336000', '-1210809600/41167526400', '1479878400/9148339200'],
]

# ---------------------------------------------------------------------------
# Part B: exact sum-pair obstruction certificate for BH(15,12) over Z14
# (and Z7xZ2 -- same K = Z7, kappa only enters cross terms which are never
# reached because sumpairs = 0 already).
#
# Math (documented; machine-checked components noted):
#   Bordered core c: G -> mu_12, |G| = n-1 = 2m, G = K u gK, |K| = m = 7.
#   c = e + g*o with e, o: K -> mu_12.  Necessary conditions:
#     (i)   sum c = -1  (trivial character of G)
#     (ii)  |chi(c)|^2 = n for every nontrivial character chi of G.
#   For psi in K^\{1}, chi extends psi in exactly two ways (chi(g) = +-s,
#   s^2 = psi(kappa)); requiring (ii) for both gives
#     |psi(e)|^2 + |psi(o)|^2 = n   and   Re(conj(psi(e)) s psi(o)) = 0.
#   For psi = 1: sum condition + |e(K) - o(K)|^2 = n, i.e. |2 e(K) + 1|^2 = n
#   (the "pool" filter) and o(K) = -1 - e(K).
#   Reduction lemma (Fourier inversion on K): with r_x(d) = sum_k x(k) x(k-d)^*
#   (autocorrelation, values in Z[zeta_12]) and f = r_e + r_o,
#     |psi_p(e)|^2 + |psi_p(o)|^2 = sum_d f(d) psi_p(d),
#   so the norm conditions for all nontrivial psi hold IFF f(d) = -1 for all
#   d != 0 (f(0) = 2m is automatic).  Proof: inversion gives
#   f(d) = (T + n*(m*delta_{d,0} - 1))/m with T = |sum e|^2 + |sum o|^2;
#   f(0) = 2m forces T = m+1 and then f(d) = -1 for d != 0; conversely
#   f = (2m, -1, ..., -1) gives sum_d f(d) psi_p(d) = n for p != 0.
#   Machine-checked: the character-sum identity sum_p psi_p(d) = m*delta_{d,0}
#   exactly in Z[zeta_84]; the identity |psi_p(x)|^2 = sum_d r_x(d) psi_p(d)
#   exactly in Z[zeta_84] on a deterministic sample of pool assignments; and
#   the full equivalence end-to-end on the n=7 positive control (part A3,
#   where both sides are directly computable in Z[zeta_12] and 12 positive
#   instances exist).
# ---------------------------------------------------------------------------

def part_b_z14():
    n, m, q = 15, 7, 12

    # --- pool filter at multiset level (depends only on the exponent multiset)
    pool_ms = []

    def rec(a, left, cur):
        if a == q - 1:
            cur.append(left)
            s = Z12_ZERO
            for idx, cnt in enumerate(cur):
                if cnt:
                    v = Z12_POW[idx]
                    s = (s[0] + cnt * v[0], s[1] + cnt * v[1],
                         s[2] + cnt * v[2], s[3] + cnt * v[3])
            w = (2 * s[0] + 1, 2 * s[1], 2 * s[2], 2 * s[3])
            if z12_norm2(w) == (n, 0, 0, 0):
                pool_ms.append(tuple(cur))
            cur.pop()
            return
        for v in range(left + 1):
            cur.append(v)
            rec(a + 1, left - v, cur)
            cur.pop()
    rec(0, m, [])

    total_assign = 0
    for ms in pool_ms:
        denom = 1
        for c in ms:
            denom *= factorial(c)
        total_assign += factorial(m) // denom
    check(total_assign == 282240,
          "Z14 pool assignment count = 282240 (got %d)" % total_assign)

    # --- meet-in-the-middle over all pool assignments in exact Z[zeta_12] ---
    # key(A) = (sum A, r_A(1), ..., r_A(m-1)) as 4-tuple blocks; a valid pair
    # (A, B) needs key(B) = (-1) - key(A) blockwise, where -1 is the Z[zeta_12]
    # element (-1,0,0,0) (sum and every r(d) condition).
    keys = {}
    sample = []  # deterministic sample for the Z[zeta_84] cross-check
    n_assign = 0
    for ms in pool_ms:
        items = []
        for a, c in enumerate(ms):
            items.extend([a] * c)
        seen = set()
        for p in itertools.permutations(items):
            if p in seen:
                continue
            seen.add(p)
            n_assign += 1
            e = p
            s0 = s1 = s2 = s3 = 0
            for k in range(m):
                v = Z12_POW[e[k]]
                s0 += v[0]; s1 += v[1]; s2 += v[2]; s3 += v[3]
            key = [s0, s1, s2, s3]
            for d in range(1, m):
                r0 = r1 = r2 = r3 = 0
                for k in range(m):
                    v = Z12_POW[(e[k] - e[(k - d) % m]) % 12]
                    r0 += v[0]; r1 += v[1]; r2 += v[2]; r3 += v[3]
                key.extend((r0, r1, r2, r3))
            key = tuple(key)
            keys[key] = keys.get(key, 0) + 1
            if n_assign % 1103 == 1:
                sample.append((e, key))
    check(n_assign == 282240, "Z14 enumerated assignments = 282240 (got %d)" % n_assign)

    def comp_key(key):
        # pair conditions: sum(B) = -1 - sum(A) and r_B(d) = -1 - r_A(d),
        # where -1 is the Z[zeta_12] element (-1,0,0,0): only the constant
        # coordinate of each 4-tuple block is decremented.
        out = []
        for i in range(0, len(key), 4):
            b = key[i:i + 4]
            out.extend((-1 - b[0], -b[1], -b[2], -b[3]))
        return tuple(out)

    matches = 0
    for key, cnt in keys.items():
        comp = comp_key(key)
        if comp in keys:
            matches += cnt * keys[comp]
    check(matches == 0,
          "Z14 sumpairs = 0: no pool pair satisfies sum + character-norm "
          "conditions (got %d ordered pairs)" % matches)
    print("PASS B1: BH(15,12) Z14/Z7xZ2 sum-pair obstruction certified exactly: "
          "pool = 282240 assignments (%d multisets, %d distinct keys), "
          "sumpairs = 0 in exact Z[zeta_12] arithmetic" % (len(pool_ms), len(keys)))

    # --- machine-checked components of the reduction lemma ---
    z84 = Cyclo(84)
    check(z84.ph == 24, "phi(84) = 24")
    # (1) character-sum identity for K = Z7: sum_{p=0}^{6} zeta_7^{p d} =
    # 7*delta_{d,0}; zeta_7 = zeta_84^12.
    for d in range(7):
        s = [0] * z84.ph
        for p in range(7):
            v = z84.root(12 * p * d)
            for j in range(z84.ph):
                s[j] += v[j]
        expect = [0] * z84.ph
        if d == 0:
            expect[0] = 7
        check(tuple(s) == tuple(expect), "Z7 character-sum identity d=%d" % d)
    # (2) |psi_p(A)|^2 = sum_d r_A(d) zeta_7^{p d} exactly in Z[zeta_84] on a
    # deterministic sample of pool assignments (zeta_12 = zeta_84^7).
    checked = 0
    for (e, key) in sample:
        # r_A(d) from the key: key = (sum(4), r_1(4), ..., r_6(4))
        rvals = [key[4 + 4 * (d - 1): 4 + 4 * d] for d in range(1, m)]
        r0 = (m, 0, 0, 0)  # r_A(0) = sum |A_k|^2 = m
        for p in range(1, m):
            # direct: psi_p(A) = sum_k zeta_84^(7 e_k + 12 p k)
            acc = [0] * z84.ph
            for k in range(m):
                v = z84.root(7 * e[k] + 12 * p * k)
                for j in range(z84.ph):
                    acc[j] += v[j]
            direct = z84.norm2(tuple(acc))
            # via r: sum_d r_A(d) * zeta_84^(12 p d), r_A(d) embedded from Z12
            acc2 = [0] * z84.ph
            allr = [r0] + rvals
            for d in range(m):
                emb = z84.embed_z12(allr[d])
                prod = z84.mul_root(emb, 12 * p * d)
                for j in range(z84.ph):
                    acc2[j] += prod[j]
            check(direct == tuple(acc2),
                  "Z84 cross-check: |psi_%d(A)|^2 = sum_d r_A(d) zeta_7^{pd}" % p)
            checked += 1
    check(checked >= 6 * 200, "Z84 sample cross-checks executed (%d)" % checked)
    print("PASS B2: reduction lemma machine-checked: Z7 character-sum identity "
          "exact in Z[zeta_84]; |psi_p(A)|^2 = sum_d r_A(d) zeta_7^(pd) verified "
          "exactly on %d character values over %d sampled pool assignments; "
          "full equivalence validated end-to-end on n=7 (part A3)" % (checked, len(sample)))
    print("PASS B3: conclusion (scoped): no bordered BH(15,12) core developed over "
          "Z14 or Z7xZ2 exists (sumpairs = 0 before cross terms). This says "
          "nothing about non-bordered or non-group-developed BH(15,12).")


# ---------------------------------------------------------------------------
# Part C: exact CMS LP feasibility witness check for (n, q) = (17, 12)
# ---------------------------------------------------------------------------

def mobius(m):
    r, p = 1, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r


def totient(m):
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


def ramanujan(q):
    """ram[s] = sum_{r in U(q)} zeta_q^{r s} (Ramanujan sum), exact integer."""
    ph = totient(q)
    out = []
    for s in range(q):
        g = gcd(s, q)
        mm = q // g
        out.append(mobius(mm) * ph // totient(mm))
    return out


def phi_x_z_dp(c, d, q, ram):
    """Exact phi_X(z) = (1/(|U|*narr)) * sum_{arrangements x of X} ram[x.z mod q]
    via an arrangement-counting DP over the support groups of z.
    c, d: count vectors (length q).  Returns a Fraction."""
    n = sum(c)
    groups = [(b, d[b]) for b in range(q) if d[b]]
    mg = len(groups)
    # state: (remaining capacities tuple, s mod q) -> number of arrangements
    states = {(tuple(g[1] for g in groups), 0): 1}
    for a in range(q):
        ca = c[a]
        if ca == 0:
            continue
        new = {}
        for (rem, s), w in states.items():
            # distribute ca identical items among the mg groups
            def rec(j, left, cur_rem, cur_s, cur_w):
                if j == mg:
                    if left == 0:
                        key = (tuple(cur_rem), cur_s % q)
                        new[key] = new.get(key, 0) + cur_w
                    return
                cap = cur_rem[j]
                b = groups[j][0]
                for y in range(min(left, cap) + 1):
                    nr = list(cur_rem)
                    nr[j] -= y
                    rec(j + 1, left - y, nr, cur_s + a * b * y,
                        cur_w * comb(cap, y))
            rec(0, ca, list(rem), s, w)
        states = new
    tot = 0
    cnt = 0
    for (rem, s), w in states.items():
        check(all(v == 0 for v in rem), "DP ends with all capacities used")
        tot += w * ram[s]
        cnt += w
    narr = factorial(n)
    for a in range(q):
        narr //= factorial(c[a])
    check(cnt == narr, "DP arrangement count equals multinomial")
    return Fraction(tot, ram[0] * narr)


def part_c_cms():
    n, q = 17, 12
    ram = ramanujan(q)
    units = [r for r in range(1, q) if gcd(r, q) == 1]
    check(len(units) == 4, "U(12) has 4 units")

    classes = [tuple(c) for c in CMS_CLASSES]
    weights = [Fraction(w) for w in CMS_WEIGHTS]
    zs = [tuple(z) for z in CMS_ZS]
    phi_tab = [[Fraction(tok) for tok in row] for row in CMS_PHI]
    check(len(classes) == 4 and len(weights) == 4, "CMS witness has 4 classes")
    check(len(zs) == 43 and len(phi_tab) == 43, "CMS final constraint set has 43 rows")

    # --- witness arithmetic ---
    check(sum(weights) == Fraction(n - 1), "CMS weights sum to n-1 = 16 exactly")
    for w in weights:
        check(w > 0, "CMS weights positive")
    for c in classes:
        check(sum(c) == n, "CMS class sums to n")
        check(z12_sum_root([a for a in range(q) for _ in range(c[a])]) == Z12_ZERO,
              "CMS class is a vanishing multiset (exact Z[zeta_12])")
    for z in zs:
        check(sum(z) == n, "CMS z sums to n")
        check(sum(b * z[b] for b in range(q)) % q == 0, "CMS z satisfies mod condition")

    # --- lower bound rule (exact) ---
    def lower_bound(d):
        m = q
        pp = []
        p = 2
        while p <= m:
            if m % p == 0:
                e = 1
                while m % p == 0:
                    m //= p
                    e *= p
                pp.append((p, e))
            p += 1
        for (p, pe) in pp:
            if n % p == 0:
                continue
            step = q // pe
            if all(b % step == 0 for b in range(q) if d[b]):
                return Fraction(1, n)
        return Fraction(0)

    # --- independent exact phi computation + cross-check vs embedded table ---
    for zi, z in enumerate(zs):
        for ci, c in enumerate(classes):
            mine = phi_x_z_dp(c, z, q, ram)
            check(mine == phi_tab[zi][ci],
                  "phi_X(z) matches independent exact table at z=%d class=%d" % (zi, ci))
    print("PASS C1: CMS witness phi_X(z) recomputed independently (exact rational "
          "DP) and matched against the independent exact int128 table for all "
          "4 classes x 43 z-constraints")

    # --- validate the DP itself against brute-force arrangement enumeration ---
    # small case: n = 5, q = 12; enumerate all distinct arrangements and all
    # Galois units, summing zeta^(r * x.z) exactly in Z[zeta_12].
    def phi_brute_small(c, d, q):
        ramq = ramanujan(q)
        X = []
        for a in range(q):
            X.extend([a] * c[a])
        Z = []
        for b in range(q):
            Z.extend([b] * d[b])
        unitsq = [r for r in range(1, q) if gcd(r, q) == 1]
        tot2 = 0
        cnt2 = 0
        seen2 = set()
        for p in itertools.permutations(X):
            if p in seen2:
                continue
            seen2.add(p)
            s = sum(x * z for x, z in zip(p, Z)) % q
            # exact unit sum in Z[zeta_12]; must equal the integer ramq[s]
            vsum = Z12_ZERO
            for r in unitsq:
                vsum = z12_add(vsum, Z12_POW[(r * s) % 12])
            check(vsum == (ramq[s], 0, 0, 0),
                  "unit sum equals Ramanujan value (exact Z[zeta_12])")
            tot2 += ramq[s]
            cnt2 += 1
        narr = factorial(sum(c))
        for a in range(q):
            narr //= factorial(c[a])
        check(cnt2 == narr, "brute force arrangement count")
        return Fraction(tot2, ramq[0] * narr)

    # vanishing size-4 classes over Z12 ({1,5,7,11} = units, {0,3,6,9}) x valid z's
    small_cases = [
        ((0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1), (4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
        ((0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1), (1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0)),
        ((1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0), (0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0)),
        ((1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0), (0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0)),
    ]
    for (c, d) in small_cases:
        c, d = tuple(c), tuple(d)
        check(sum(c) == 4 and sum(d) == 4, "small case sizes")
        check(z12_sum_root([a for a in range(q) for _ in range(c[a])]) == Z12_ZERO,
              "small case class vanishes")
        check(sum(b * d[b] for b in range(q)) % q == 0, "small case z mod condition")
        check(phi_x_z_dp(c, d, q, ram) == phi_brute_small(c, d, q),
              "DP phi agrees with brute-force arrangement enumeration")
    print("PASS C2: exact phi DP validated against brute-force arrangement + "
          "Galois enumeration on small cases")

    # --- the 43 constraints, exactly ---
    worst = None
    for zi, z in enumerate(zs):
        ghat = Fraction(1) + sum(weights[ci] * phi_tab[zi][ci] for ci in range(4))
        lb = lower_bound(z)
        check(ghat >= lb, "CMS constraint satisfied at z=%d: %s >= %s" % (zi, ghat, lb))
        margin = ghat - lb
        if worst is None or margin < worst[0]:
            worst = (margin, zi)
    print("PASS C3: all 43 final CMS constraints hold exactly "
          "(1 + sum w_X phi_X(z) >= lb(z)); tightest margin %s at row %d"
          % (worst[0], worst[1]))

    # --- independent re-derivation of the enumerations ---
    # (a) zfamily(17,12,2): support <= 2, sum 17, mod condition, Galois canon
    def zclass(d):
        best = None
        for r in units:
            e = [0] * q
            for b in range(q):
                e[(r * b) % q] += d[b]
            t = tuple(e)
            if best is None or t > best:
                best = t
        return best

    def compositions_pos(total, parts):
        if parts == 1:
            yield (total,)
            return
        for v in range(1, total - parts + 2):
            for rest in compositions_pos(total - v, parts - 1):
                yield (v,) + rest

    seen = set()
    zf = []
    for k in range(1, 3):
        for support in itertools.combinations(range(q), k):
            for mult in compositions_pos(n, k):
                d = [0] * q
                for b, mm in zip(support, mult):
                    d[b] = mm
                if sum(b * d[b] for b in range(q)) % q:
                    continue
                zc = zclass(d)
                if zc in seen:
                    continue
                seen.add(zc)
                zf.append(zc)
    check(len(zf) == 41, "zfamily(17,12,2) = 41 (got %d)" % len(zf))
    check(set(zf) == set(zs[:41]), "first 41 CMS z-rows equal zfamily(17,12,2)")
    # (b) vanishing classes via meet-in-the-middle (independent re-derivation)
    def residues(qq):
        phi = cyclo_coeffs(qq)
        deg = len(phi) - 1
        out = []
        for a in range(qq):
            p = [0] * qq
            p[a] = 1
            for k in range(qq - 1, deg - 1, -1):
                if p[k]:
                    f = p[k]
                    for j in range(deg + 1):
                        p[k - deg + j] -= f * phi[j]
            out.append(tuple(p[:deg]))
        return out

    def canon_class(c):
        best = None
        for r in units:
            for b in range(q):
                dd = [0] * q
                for a in range(q):
                    dd[(r * a + b) % q] += c[a]
                t = tuple(dd)
                if best is None or t > best:
                    best = t
        return best

    r12 = residues(q)
    deg = len(r12[0])
    h = q // 2

    def half(idx):
        tab = {}

        def rec2(i, left, cur, res):
            if i == len(idx):
                tab.setdefault((tuple(res), n - left), []).append(tuple(cur))
                return
            for v in range(left + 1):
                cur.append(v)
                rec2(i + 1, left - v, cur,
                     [res[k] + v * r12[idx[i]][k] for k in range(deg)])
                cur.pop()
        rec2(0, n, [], [0] * deg)
        return tab

    ta = half(list(range(h)))
    tb = half(list(range(h, q)))
    cls = set()
    raw = 0
    for (res, used), lst in ta.items():
        key = (tuple(-x for x in res), n - used)
        if key in tb:
            for x in lst:
                for y in tb[key]:
                    raw += 1
                    cls.add(canon_class(x + y))
    check(len(cls) == 214, "vanishing classes (17,12) = 214 (got %d)" % len(cls))
    for c in classes:
        check(c in cls, "CMS support class %s is in the re-derived class list" % (c,))
    # (c) full z-class count via exact Burnside over U(12)
    def count_fixed(r):
        seenb = [False] * q
        orbits = []
        for b in range(q):
            if not seenb[b]:
                orb = []
                x = b
                while not seenb[x]:
                    seenb[x] = True
                    orb.append(x)
                    x = (r * x) % q
                orbits.append(orb)
        dp = {(0, 0): 1}
        for orb in orbits:
            sz = len(orb)
            ssum = sum(orb) % q
            nd = {}
            for (sm, md), cnt in dp.items():
                for y in range(0, (n - sm) // sz + 1):
                    key = (sm + sz * y, (md + ssum * y) % q)
                    nd[key] = nd.get(key, 0) + cnt
            dp = nd
        return dp.get((n, 0), 0)

    tot = sum(count_fixed(r) for r in units)
    check(tot % len(units) == 0, "Burnside sum divisible by |U|")
    check(tot // len(units) == 459927,
          "z-class count = 459927 (got %d)" % (tot // len(units)))
    check(count_fixed(1) == 1789515, "raw z count = 1789515")
    print("PASS C4: enumerations re-derived independently: zfamily(17,12,2) = 41, "
          "vanishing classes = 214 (raw 4800), z-classes = 459927 (raw 1789515, "
          "exact Burnside over U(12))")
    print("PASS C5: scope note: the all-z separation claim of the exploration "
          "column-generation loop is floating-point evidence; this verifier "
          "exactly certifies the witness, the final 43 constraints and all "
          "enumerations, and documents the CMS LP feasibility as a negative "
          "finding for that proof strategy (it does not obstruct BH(17,12)).")


def main():
    part_a_z12_selftests()
    part_a_witness()
    part_a_n7_rederivation()
    part_b_z14()
    part_c_cms()
    print("ALL CHECKS PASSED (%d checks). Zero floats, zero bare asserts." % _CHECKS[0])
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerifierError as ex:
        print("VERIFIER FAILURE: %s" % ex)
        sys.exit(1)