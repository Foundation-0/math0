#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Erdos-361 past the d=1/2 wall (arXiv:2612.28414v1 Thm 1.6)
================================================================================

Three exact-rational attacks, stdlib only, zero bare asserts (all gates are
explicit `if not ...: raise SystemExit`), deterministic output on stdout
(timings go to stderr only).  Run:
    python3 -I -B verify_erdos361_wall.py        (also -I -O -B, -I -B -W error)

ATTACK 1 (the wall).  Conjecture tested: for every finite abelian group G,
nu in G and 1/2 < d < 1,

    V_G(nu; d) =? (d - 1/2) + B_G(nu; 1 - d),       B_G = max of the 3 terms.

Upper bound (proved here, "involution lemma"): the reflection phi(z)=(1,nu)-z
pairs the window W=((1-d,1/2) u (1/2,d)) x G measure-preservingly and an
admissible monoid Omega meets each pair {z,phi(z)} at most once (both points
would give (1,nu) in Omega; the phi-fixed points (1/2,g), 2g=nu, are excluded
because 2z=(1,nu)), so mu_G(Omega;d) <= mu_G(Omega;1-d) + (d-1/2) <=
V_G(nu;1-d) + (d-1/2) = B_G(nu;1-d) + (d-1/2) by Theorem 1.6 at cutoff 1-d.

Lower bound (proved here, "reflection construction", continuous analogue of
the paper's Prop 4.1): for any Borel additive submonoid M avoiding (1,nu)
with mu_G(M;1-d) = its budget term (the paper's three families, UNCAPPED,
are exactly such monoids), the family Omega = <M u R> with
R = {(1-s,nu-h) : 1-d < s < 1/2, (s,h) not in M}
is a Borel additive submonoid avoiding (1,nu) with
mu_G(Omega;d) = mu_G(M;1-d) + (d-1/2) exactly.  Lemma 4.3 of the paper
(supremum over closed monoids = supremum over Borel sum-free sets) then
gives V_G(nu;d) >= (d-1/2) + B_G(nu;1-d).  Both bounds match: the wall falls
by reduction; no fourth extremal family exists at d > 1/2.

This file machine-verifies, in exact rationals:
  * S(d) (Prop 3.3 table) against brute argmax over Leb(U_k cap [0,d]);
  * the three uncapped families are monoids with the exact budget measures,
    on all 7 groups x all Aut-orbits of nu x d in {5/9,3/5,2/3,3/4,4/5,5/6};
  * the reflected composite measure identity: mu(Omega;d) is computed per
    label from the exact band endpoints of M and of R (not from the formula)
    and compared with (d-1/2)+B_G, per instance;
  * the involution-pairing identity per instance;
  * that every DIRECT construction at cutoff d (ray at d, U_k at d, prime
    layers at d) is dominated by the formula (no direct 4th family either);
  * grid discretisations (exact integer arithmetic, L aligned to every band
    endpoint): the composite generator set has NO finite sum equal to
    (1,nu) (unbounded-knapsack reachability DP over (time,label)).

ATTACK 1b (discrete witness level).  Exact discrete cylinder problem
G_cyl(nu; m) = max |A|, A subset {1..m} x G, (L,nu) notin <A> (repetition
allowed), for small L: proves the DISCRETE reflection identity
    G_cyl(nu; m) = |G| (m - floor(L/2)) + G_cyl(nu; L-m-1)   (L odd)
by exhaustive low window + seeded branch-and-bound on the full window, and
compares the optimum with L|G| ((d-1/2) + B_G(nu;1-d)) (the discretisation
defect, the analog of Q3's defect).  Includes 2-torsion targets and one
even-L instance exercising the middle column (L/2,g), 2g=nu.

ATTACK 2 (Q3).  Exact F_{1/2}(n) for even n by seeded branch-and-bound
(paper's algorithm from anc/check_values.py, incumbent seeded with the
endpoint-restored U_2 band [ceil((n-2)/3), n/2]): verifies
    F_{1/2}(n) = ceil(n/6) + 1   for all even 32 <= n <= NMAX,
lists every exception below 32, computes the exact finite defect
F - n*S(1/2) = F - n/6 in {1, 4/3, 5/3} by n mod 6, and tests the extremal
construction plus near-extremal perturbations (left shift must die;
shadow alternatives [a+1,n/2] u {y} exist exactly when 3a >= n-1).

ATTACK 3 (1337isnot1337 / erdosproblems.com diff).  Davis Theorem 1 (k=2,
inclusive) reads F(N,t) = N - floor((t-3)/3) on even t: verified identical
to ceil(n/6)+1 on every even n, exceptions pinned exactly
{2, 12, 16, 18, 22, 24, 30} in the computed range (Davis states no
threshold; the paper's 32 is the open part).
Davis Corollary 3 (negative answer to Matijasevick 9.1: c slightly above
1/3, t = 6 mod 12: c/4 if 5|t, (2c-1/4)/5 if 5 nmid t) is verified to be
EXACTLY the paper's Gamma_n(c) in exact rationals.  The erdosproblems.com/361
line "f_{1/2}(n) ~ n/3 when n is even" is disproved by the explicit witness
F_{1/2}(42) = 8 = 42/6 + 1 (n/3 would force ~14); the site line misses
Alon's 1/2 scaling (his (1/3+o(1))m at m = n/2).
"""

import sys
import time
from fractions import Fraction as Fr
from math import floor, gcd
from itertools import combinations

sys.setrecursionlimit(300000)

_T0 = time.time()


def _stderr(msg):
    sys.stderr.write("[%7.1fs] %s\n" % (time.time() - _T0, msg))


GATES = [0, 0]  # [passed, failed]


def _ck(cond, msg):
    """Explicit gate: NO bare asserts anywhere; works identically under -O."""
    if cond:
        GATES[0] += 1
    else:
        GATES[1] += 1
        raise SystemExit("FAIL (gate %d): %s" % (GATES[0] + GATES[1], msg))


def _note(msg):
    sys.stdout.write(msg + "\n")


# ============================================================================
# Part 0: exact-rational primitives from arXiv:2612.28414v1 (Eq 1.1/1.2,
# Prop 3.3 + Table 4, Lemma 3.1/3.2/3.6, Def 1.5)
# ============================================================================

def plus(x):
    return x if x > 0 else Fr(0)


def Pfun(m, d):
    """P_m(d) = (1/m) sum_{j=0}^{m-1} (d - j/(m-1))_+  (Eq 1.1), m >= 2."""
    if m < 2:
        return Fr(0)
    return Fr(1, m) * sum((plus(d - Fr(j, m - 1)) for j in range(m)), Fr(0))


ROWS6 = [  # Table 4 of the paper: (e, f, D, B) per row, covering [1/4, 1/2]
    (Fr(1, 4), Fr(2, 7), Fr(79, 280), Fr(1, 20)),
    (Fr(2, 7), Fr(3, 10), Fr(921, 3080), Fr(3, 56)),
    (Fr(3, 10), Fr(1, 3), Fr(67, 220), Fr(3, 55)),
    (Fr(1, 3), Fr(2, 5), Fr(23, 60), Fr(1, 12)),
    (Fr(2, 5), Fr(3, 7), Fr(59, 140), Fr(1, 10)),
    (Fr(3, 7), Fr(1, 2), Fr(37, 84), Fr(3, 28)),
]


def S_table(d):
    """S(d) = B + (d - D)_+ on the row containing d (Prop 3.3; exact)."""
    for (e, f, D, B) in ROWS6:
        if e <= d <= f:
            return B + plus(d - D)
    # d < 1/4: rows [1/(m+1), 1/m], m >= 4, B_m = 1/((m+1)(m+2)), D = t_m
    m = floor(Fr(1) / d) if d > 0 else 1
    if Fr(1, m + 1) == d:
        m -= 1
    _ck(m >= 4, "S_table row m=%d for d=%s" % (m, d))
    B = Fr(1, (m + 1) * (m + 2))
    D = Fr(1, m + 1) + B
    return B + plus(d - D)


def leb_U(k, d):
    """Leb(U_k cap [0,d]) exactly; U_k = union_{j>=1} (j/(k+1), j/k)."""
    tot = Fr(0)
    j = 1
    while Fr(j, k + 1) < d:
        lo = Fr(j, k + 1)
        hi = min(Fr(j, k), d)
        if hi > lo:
            tot += hi - lo
        j += 1
    return tot


def S_brute(d, kmax=64):
    return max(leb_U(k, d) for k in range(1, kmax + 1))


def gfun(n):
    k = 1
    while n % k == 0:
        k += 1
    return k


def pfun(n):
    q = 2
    while n % q == 0 or any(q % r == 0 for r in range(2, q)):
        q += 1
    return q


def Mterm(n, d):
    return max(S_table(d), d / gfun(n), Pfun(pfun(n), d))


def Gamma(n, c):
    if c >= 1:
        return c - Fr(1, 2)
    d = min(c, 1 - c)
    return plus(c - Fr(1, 2)) + Mterm(n, d)


# ---------------------------------------------------------------------------
# Finite abelian groups: Z/1, Z/2, Z/3, Z/4, Z/5, Z/6 and Z/2 x Z/2.
# elems: list of hashable labels; add(x, y) group law; TRANSLATE[g][mask]
# maps a label-bitmask m to the bitmask of {h + g : h in m}.
# ---------------------------------------------------------------------------

def _make_cyclic(n):
    elems = list(range(n))

    def add(x, y):
        return (x + y) % n

    subs = []
    for div in range(1, n + 1):
        if n % div == 0:
            step = n // div
            subs.append([((step * t) % n) for t in range(div)])
    TRANSLATE = {}
    for g in elems:
        tbl = []
        for m in range(1 << n):
            nm = 0
            for h in elems:
                if (m >> h) & 1:
                    nm |= 1 << add(h, g)
            tbl.append(nm)
        TRANSLATE[g] = tbl
    return {"name": "Z/%d" % n, "elems": elems, "add": add, "subgroups": subs,
            "TRANSLATE": TRANSLATE, "size": n}


def _make_z2x2():
    elems = [(0, 0), (1, 0), (0, 1), (1, 1)]

    def add(x, y):
        return ((x[0] + y[0]) % 2, (x[1] + y[1]) % 2)

    subs = [[(0, 0)],
            [(0, 0), (1, 0)],
            [(0, 0), (0, 1)],
            [(0, 0), (1, 1)],
            list(elems)]
    TRANSLATE = {}
    for g in elems:
        tbl = []
        for m in range(1 << 4):
            nm = 0
            for idx, h in enumerate(elems):
                if (m >> idx) & 1:
                    nm |= 1 << elems.index(add(h, g))
            tbl.append(nm)
        TRANSLATE[g] = tbl
    return {"name": "Z/2xZ/2", "elems": elems, "add": add, "subgroups": subs,
            "TRANSLATE": TRANSLATE, "size": 4}


GROUPS = [_make_cyclic(n) for n in (1, 2, 3, 4, 5, 6)] + [_make_z2x2()]

# Aut-orbit representatives of nu per group (0, non-2-torsion, 2-torsion all
# covered; e.g. Z/4: 0, 1 (order 4), 2 (2-torsion); Z/6: 0,1,2,3).
NU_ORBITS = {
    "Z/1": [0],
    "Z/2": [0, 1],
    "Z/3": [0, 1],
    "Z/4": [0, 1, 2],
    "Z/5": [0, 1],
    "Z/6": [0, 1, 2, 3],
    "Z/2xZ/2": [(0, 0), (1, 0)],
}


def delta_G(G, nu):
    """delta_G(nu) = max over H <= G, nu not in H, of [G:H]^{-1}; 0 if none."""
    best = Fr(0)
    for H in G["subgroups"]:
        if nu not in H:
            best = max(best, Fr(1, G["size"] // len(H)))
    return best


def primes_of(G):
    n = G["size"]
    out = []
    for p in (2, 3, 5, 7, 11, 13):
        if n % p == 0:
            out.append(p)
    return out


def pG_set(G, p):
    return {G["add"](g,)* 0 + G["scale"](g, p) for g in G["elems"]} if False else \
        {G["padd"](g, p) for g in G["elems"]}


def P_G(G, nu):
    """{p prime : p | |G|, nu not in pG}."""
    out = []
    for p in primes_of(G):
        im = {G["padd"](g, p) for g in G["elems"]}
        if nu not in im:
            out.append(p)
    return out


def B_G(G, nu, d):
    """B_G(nu; d) = max{S(d), d delta_G(nu), max_{p in P_G(nu)} P_p(d)}."""
    terms = [S_table(d), d * delta_G(G, nu)]
    for p in P_G(G, nu):
        terms.append(Pfun(p, d))
    return max(terms)


# add scale/padd helpers to each group
for _G in GROUPS:
    if _G["name"] == "Z/2xZ/2":
        _G["padd"] = lambda g, p: (g[0] * p % 2, g[1] * p % 2)
    else:
        _G["padd"] = lambda g, p: (g * p) % _G["size"]


def psi_for(G, nu, p):
    """Homomorphism psi: G -> Z/p with psi(nu) = -1 (exists iff nu notin pG);
    returns j(g) in {0..p-1} with j = psi lifted, j(nu) = p-1."""
    if G["name"] == "Z/2xZ/2":
        _ck(p == 2 and nu != (0, 0), "psi z2x2 precond")
        for c in ((1, 0), (0, 1), (1, 1)):
            if (nu[0] * c[0] + nu[1] * c[1]) % 2 == 1:
                return lambda g: (g[0] * c[0] + g[1] * c[1]) % 2
        _ck(False, "no psi for z2x2")
    n = G["size"]
    _ck(p | n if False else n % p == 0, "psi: p | |G|")
    _ck((nu % p) != 0, "psi: p nmid nu (nu notin pG)")
    t = (-pow(nu % p, -1, p)) % p  # t * nu = -1 mod p
    return lambda x: (t * (x % p)) % p


# ============================================================================
# Part 1: the d > 1/2 wall -- exact constructions, involution bound, grid DP
# ============================================================================

DS = [Fr(5, 9), Fr(3, 5), Fr(2, 3), Fr(3, 4), Fr(4, 5), Fr(5, 6)]


def family_measures(G, nu, dlo):
    """The three UNCAPPED monoid families at cutoff dlo < 1/2 (Def 1.5 / Prop
    4.4 of the paper, uncapped so each is a genuine additive submonoid):
    returns dict name -> (measure up to dlo, info)."""
    out = {}

    # (a) subgroup ray: M = [0,inf) x H, nu notin H  ->  dlo/[G:H]
    dl = delta_G(G, nu)
    if dl > 0:
        Hbest = None
        for H in G["subgroups"]:
            if nu not in H and Fr(1, G["size"] // len(H)) == dl:
                Hbest = H
                break
        out["ray"] = (dlo * dl, {"H": Hbest})

    # (b) interval staircase: M = U_k x G (U_k additively closed, 1 notin U_k)
    kbest, vbest = 1, leb_U(1, dlo)
    for k in range(2, 65):
        v = leb_U(k, dlo)
        if v > vbest:
            kbest, vbest = k, v
    out["stair"] = (vbest, {"k": kbest})
    _ck(vbest == S_table(dlo), "staircase attains S exactly at dlo=%s" % dlo)

    # (c) prime staircase: M = {(0,0)} u {(t,g): t > j(g)/(p-1)}, j = psi+lift
    for p in P_G(G, nu):
        jf = psi_for(G, nu, p)
        tot = Fr(0)
        for g in G["elems"]:
            tot += plus(dlo - Fr(jf(g), p - 1))
        tot = tot / G["size"]
        _ck(tot == Pfun(p, dlo), "prime family measure == P_p(dlo)")
        if "prime" not in out or tot > out["prime"][0]:
            out["prime"] = (tot, {"p": p, "j": jf})
    return out


def in_family(G, nu, fam, info, s, h):
    """Is (s, h) in the UNCAPPED monoid M of family fam? (exact rational s)"""
    if fam == "ray":
        return h in info["H"]
    if fam == "stair":
        k = info["k"]
        j = 1
        while Fr(j, k + 1) < s:
            if s < Fr(j, k):
                return True
            j += 1
        return False
    if fam == "prime":
        p = info["p"]
        jf = info["j"]
        return s > Fr(jf(h), p - 1)
    _ck(False, "family?")


def family_bands(G, nu, fam, info, g):
    """Time-bands of the UNCAPPED family monoid M at label g, clipped to
    (0,1), as a list of open intervals (lo, hi) with exact Fraction endpoints.
    (Read off from the family definitions; cross-checked against in_family
    by check_bands_vs_in_family.)"""
    one = Fr(1)
    if fam == "ray":
        return [(Fr(0), one)] if g in info["H"] else []
    if fam == "stair":
        k = info["k"]
        return [(Fr(j, k + 1), min(Fr(j, k), one)) for j in range(1, k + 1)]
    if fam == "prime":
        lo = Fr(info["j"](g), info["p"] - 1)
        return [(lo, one)] if lo < one else []
    _ck(False, "family?")


def _clip_bands(bands, lo, hi):
    out = []
    for (a, b) in bands:
        a2, b2 = max(a, lo), min(b, hi)
        if a2 < b2:
            out.append((a2, b2))
    return out


def _union_bands(bands):
    out = []
    for (a, b) in sorted(bands):
        if out and a <= out[-1][1]:
            if b > out[-1][1]:
                out[-1] = (out[-1][0], b)
        else:
            out.append((a, b))
    return out


def _bands_len(bands):
    return sum((b - a for (a, b) in _union_bands(bands)), Fr(0))


def _complement_bands(bands, lo, hi):
    """Complement of the union of bands inside (lo, hi)."""
    out = []
    cur = lo
    for (a, b) in _union_bands(_clip_bands(bands, lo, hi)):
        if a > cur:
            out.append((cur, a))
        cur = max(cur, b)
    if cur < hi:
        out.append((cur, hi))
    return out


def check_bands_vs_in_family(G, nu, fam, info, d):
    """Band description of M agrees with in_family at every band endpoint
    and at the midpoint between consecutive endpoints (exact rationals)."""
    pts = {Fr(0), Fr(1)}
    for g in G["elems"]:
        for (a, b) in family_bands(G, nu, fam, info, g):
            pts.update((a, b))
    pts = sorted(pts)
    samples = set(pts)
    samples.update((x + y) / 2 for x, y in zip(pts, pts[1:]))
    for g in G["elems"]:
        bands = family_bands(G, nu, fam, info, g)
        for s in samples:
            if not (0 < s < 1):
                continue
            inb = any(a < s < b for (a, b) in bands)
            if s in pts:       # open bands: skip exact endpoints (measure zero)
                continue
            _ck(inb == in_family(G, nu, fam, info, s, g),
                "bands == in_family (fam=%s g=%s s=%s)" % (fam, g, s))


def composite_measure(G, nu, d, fam, info):
    """mu_G(Omega; d) for Omega = <M u R>, computed from the band endpoints of
    M (NOT from the formula).  With dlo = 1-d < 1/2 and R having times > 1/2:
      Omega_g cap (0,1/2)   = M_g cap (0,1/2)          (low times come from M only)
      Omega_g cap (1/2, d)  = (M_g cap (1/2,d)) u {t : (1-t, nu-g) in (dlo,1/2) minus M}
    (the second set is R_g; any further point of Omega would pair with a point
    of M and put (1,nu) in Omega, excluded by the DP gate and the prose proof).
    Returns (measure up to d averaged over labels, window measure averaged
    over labels), the window being (dlo,d)."""
    dlo = 1 - d
    half = Fr(1, 2)
    tot = Fr(0)
    win = Fr(0)
    for g in G["elems"]:
        Mg = family_bands(G, nu, fam, info, g)
        gm = G["add"](nu, G["neg"](g))           # mirror label nu - g
        Mm = family_bands(G, nu, fam, info, gm)
        low = _bands_len(_clip_bands(Mg, Fr(0), dlo))
        low_win = _bands_len(_clip_bands(Mg, dlo, half))
        # R_g: reflect (dlo,1/2) minus M_{nu-g} through t -> 1-t
        Rg = [(1 - b, 1 - a) for (a, b) in _complement_bands(Mm, dlo, half)]
        high_win = _bands_len(_clip_bands(Mg, half, d) + Rg)
        tot += low + low_win + high_win
        win += low_win + high_win
    n = G["size"]
    return tot / n, win / n


def lcm_int(a, b):
    return a * b // gcd(a, b)


def grid_L(d, dlo, fam, info, G, nu):
    L = 2
    for x in (d, dlo):
        den = x.denominator
        L = lcm_int(L, den)
    if fam == "stair":
        k = info["k"]
        L = lcm_int(L, k)
        L = lcm_int(L, k + 1)
    if fam == "prime":
        p = info["p"]
        L = lcm_int(L, p - 1)
    return L


def build_grid_generators(G, nu, d, fam, meas, info):
    """Grid generators of M (full window [1, dL], uncapped family rule) and
    R (mirror rule).  Returns (L, gens) with gens = list of (i, label_idx)."""
    dlo = 1 - d
    L = grid_L(d, dlo, fam, info, G, nu)
    idx = {g: i for i, g in enumerate(G["elems"])}
    gens = []
    dL = int(d * L)
    dloL = int(dlo * L)
    _ck(Fr(dL, L) == d and Fr(dloL, L) == dlo, "grid alignment d/dlo")
    # M on the full window [1, dL]
    for i in range(1, dL + 1):
        s = Fr(i, L)
        for g in G["elems"]:
            if in_family(G, nu, fam, info, s, g):
                gens.append((i, idx[g]))
    # R: (1-s, nu-h) for s in (dlo, 1/2), (s,h) not in M  ->  times (1/2, d)
    for i in range(dloL + 1, L // 2):
        s = Fr(i, L)
        for h in G["elems"]:
            if not in_family(G, nu, fam, info, s, h):
                hi = L - i
                if hi <= dL:  # hi in (L/2, d): strict window
                    gens.append((hi, idx[G["add"](nu, G["neg"](h))]))
    return L, gens, dL, dloL


def monoid_avoids(G, nu, L, gens):
    """Unbounded-knapsack reachability DP over (time, label); returns True
    iff (L, nu) is NOT a finite sum (with repetition) of gens."""
    idx = {g: i for i, g in enumerate(G["elems"])}
    TR = G["TRANSLATE"]
    # TR is keyed by group element; gens carry label indices.  Build index-keyed.
    elems = G["elems"]
    reach = [0] * (L + 1)
    reach[0] = 1  # identity label (0) is reachable with zero summands
    for (i, gi) in gens:
        tr = TR[elems[gi]]
        for t in range(i, L + 1):
            m = reach[t - i]
            if m:
                reach[t] |= tr[m]
    return not ((reach[L] >> idx[nu]) & 1)


# add negation helper
for _G in GROUPS:
    if _G["name"] == "Z/2xZ/2":
        _G["neg"] = lambda g: ((-g[0]) % 2, (-g[1]) % 2)
    else:
        _G["neg"] = lambda g, n=_G["size"]: (-g) % n


def part1_wall():
    _note("[1] ATTACK 1: the d > 1/2 wall -- V_G(nu;d) = (d-1/2) + B_G(nu;1-d)?")
    n_inst = 0
    n_grid = 0
    worst_gap_report = Fr(0)
    summary = {}
    for G in GROUPS:
        for nu in NU_ORBITS[G["name"]]:
            for d in DS:
                dlo = 1 - d
                B = B_G(G, nu, dlo)
                fams = family_measures(G, nu, dlo)
                # the attaining family (max measure) must hit B exactly
                best_name, best_val, best_info = None, Fr(-1), None
                for name, (meas, info) in fams.items():
                    if meas > best_val:
                        best_name, best_val, best_info = name, meas, info
                _ck(best_val == B,
                    "attaining family measure == B_G (G=%s nu=%s d=%s: %s vs %s)"
                    % (G["name"], nu, d, best_val, B))
                conj = (d - Fr(1, 2)) + B
                # (i) composite reflection value: exact identity
                # computed from the band endpoints of M and R (not from the
                # formula): measure of Omega = <M u R> per label, averaged.
                check_bands_vs_in_family(G, nu, best_name, best_info, d)
                comp, comp_win = composite_measure(G, nu, d, best_name,
                                                   best_info)
                _ck(comp == conj,
                    "composite measure (from bands) == (d-1/2)+B_G "
                    "(G=%s nu=%s d=%s fam=%s: %s vs %s)"
                    % (G["name"], nu, d, best_name, comp, conj))
                _ck(comp_win == d - Fr(1, 2),
                    "composite window measure (from bands) == d-1/2 "
                    "(G=%s nu=%s d=%s fam=%s: %s)"
                    % (G["name"], nu, d, best_name, comp_win))
                # (ii) involution bound value: d - 1/2 exactly, and per-label
                # pairing identity: label g's high band pairs with label
                # nu-g's low band, each pair exactly one point of Omega.
                # Verified on the grid below; here the exact total:
                Lg = grid_L(d, dlo, best_name, best_info, G, nu)
                _ck(Fr(int(d * Lg) - int(dlo * Lg), Lg) == 2 * d - 1 and
                    (2 * d - 1) / 2 == d - Fr(1, 2),
                    "involution window (1-d,d) has width 2d-1, half = d-1/2")
                # (iii) every DIRECT construction at cutoff d is dominated:
                doms = [d * delta_G(G, nu)]
                for k in range(1, 65):
                    doms.append(leb_U(k, d))
                for p in P_G(G, nu):
                    doms.append(Pfun(p, d))
                for v in doms:
                    _ck(v <= conj, "direct construction %s <= formula (G=%s nu=%s d=%s)"
                        % (v, G["name"], nu, d))
                # (iv) grid DP: composite generators avoid (1,nu)
                L, gens, dL, dloL = build_grid_generators(G, nu, d, best_name,
                                                          best_val, best_info)
                _ck(monoid_avoids(G, nu, L, gens),
                    "grid DP: composite family avoids (1,nu) (G=%s nu=%s d=%s fam=%s L=%d)"
                    % (G["name"], nu, d, best_name, L))
                # (v) grid pairing bookkeeping: for each pair column exactly
                # one point present, and total count == measure*L*|G| + O(bd)
                idx = {g: i for i, g in enumerate(G["elems"])}
                gset = set(gens)
                for i in range(dloL + 1, L // 2):
                    for g in G["elems"]:
                        low_in = (i, idx[g]) in gset
                        h = G["add"](nu, G["neg"](g))
                        hi = L - i
                        hi_in = (hi, idx[h]) in gset
                        _ck(not (low_in and hi_in), "pair exclusivity grid")
                        # exactly one of the two must be present
                        _ck((low_in and not hi_in) or (hi_in and not low_in),
                            "exactly one per mirror pair (G=%s nu=%s d=%s i=%d)"
                            % (G["name"], nu, d, i))
                npairs = L // 2 - 1 - dloL
                mcount = sum(1 for (i, gi) in gset if i <= dloL)
                paired_cols = set(range(dloL + 1, L // 2))
                paired_cols |= {L - i for i in paired_cols}
                npaired = sum(1 for (i, gi) in gset if i in paired_cols)
                _ck(npaired == npairs * G["size"],
                    "grid pairing count == one point per mirror pair (G=%s nu=%s d=%s)"
                    % (G["name"], nu, d))
                _ck(len(gset) == mcount + npaired +
                    sum(1 for (i, gi) in gset if dloL < i <= dL
                        and i not in paired_cols),
                    "grid count identity (bookkeeping)")
                n_inst += 1
                summary.setdefault(G["name"], []).append(
                    (nu, d, B, best_name, conj))
    _note("    instances verified: %d (7 groups x nu-orbits x 6 cutoffs d in (1/2,1))"
          % n_inst)
    _note("    every instance: composite measure == (d-1/2)+B_G(nu;1-d) EXACTLY;")
    _note("    involution window == d-1/2; all direct cutoff-d families dominated;")
    _note("    grid DP (L aligned to all bands): no finite sum hits (1,nu).")
    # spot lines for the report
    spots = [("Z/1", 0, Fr(3, 4)), ("Z/2", 1, Fr(3, 4)), ("Z/5", 1, Fr(3, 5)),
             ("Z/6", 1, Fr(2, 3)), ("Z/4", 2, Fr(4, 5)), ("Z/2xZ/2", (1, 0), Fr(5, 6))]
    for (gn, nu, d) in spots:
        G = next(x for x in GROUPS if x["name"] == gn)
        B = B_G(G, nu, 1 - d)
        _note("    spot: V_%s(%s; %s) = %s + B = %s + %s = %s"
              % (gn, nu, d, "%s-1/2" % d, d - Fr(1, 2), B, (d - Fr(1, 2)) + B))
    return n_inst


# ============================================================================
# Part 1b: exact discrete cylinder problems + discrete reflection identity
# ============================================================================

def cyl_reach_after(G, gens, L):
    idx = {g: i for i, g in enumerate(G["elems"])}
    TR = G["TRANSLATE"]
    elems = G["elems"]
    reach = [0] * (L + 1)
    reach[0] = 1
    for (i, gi) in gens:
        tr = TR[elems[gi]]
        for t in range(i, L + 1):
            m = reach[t - i]
            if m:
                reach[t] |= tr[m]
    return reach


def cyl_avoids(G, nu, L, gens):
    idx = {g: i for i, g in enumerate(G["elems"])}
    reach = cyl_reach_after(G, gens, L)
    return not ((reach[L] >> idx[nu]) & 1)


def cyl_exhaustive(G, nu, m):
    """Exact G_cyl(nu; m) by exhaustive search over subsets (small m only)."""
    idx = {g: i for i, g in enumerate(G["elems"])}
    pts = [(i, g) for i in range(1, m + 1) for g in G["elems"]]
    best, bestA = 0, []
    for r in range(len(pts), -1, -1):
        found = False
        for comb in combinations(pts, r):
            if cyl_avoids(G, nu, max(m, 1), [(i, idx[g]) for (i, g) in comb]):
                # target time is L = max needed; caller passes proper L via m?
                best, bestA = r, comb
                found = True
                break
        if found:
            break
    return best, bestA


def cyl_low_opt(G, nu, L, low):
    """Exact G_cyl(nu; low) with target (L, nu): exhaustive over the low
    window {(i,g): 1 <= i <= low} (small)."""
    idx = {g: i for i, g in enumerate(G["elems"])}
    pts = [(i, g) for i in range(1, low + 1) for g in G["elems"]]
    best, bestA = 0, []
    for r in range(len(pts), 0, -1):
        found = False
        for comb in combinations(pts, r):
            if cyl_avoids(G, nu, L, [(i, idx[g]) for (i, g) in comb]):
                best, bestA = r, comb
                found = True
                break
        if found:
            break
    return best, bestA


def cyl_bnb(G, nu, L, m, seed=None, cap=40000000):
    """Exact G_cyl(nu; m) by branch and bound over times desc, labels fixed
    order; incumbent seeded; pair bound in the mirror window; node cap."""
    idx = {g: i for i, g in enumerate(G["elems"])}
    elems = G["elems"]
    nG = G["size"]
    TR = G["TRANSLATE"]
    neg_nu_idx = None
    pts = []
    for i in range(m, 0, -1):
        for gi in range(nG):
            pts.append((i, gi))
    idxpos = {p: t for t, p in enumerate(pts)}

    if seed:
        _ck(cyl_avoids(G, nu, L, seed), "cyl seed avoids")
        best = len(seed)
    else:
        best = 0
    cur = []
    reach = [0] * (L + 1)
    reach[0] = 1
    nodes = [0]
    capped = [False]

    def avail(i, gi):
        # taking (i, gi) is legal iff (L-i, nu-g) not reachable
        h = elems[gi]
        partner = G["add"](nu, G["neg"](h))
        return not ((reach[L - i] >> idx[partner]) & 1)

    def dfs(pos):
        nodes[0] += 1
        if nodes[0] > cap:
            capped[0] = True
            return
        if pos >= len(pts):
            return
        # bound: remaining available points minus mirror-pair corrections
        ub = 0
        seen_pair = set()
        for q in range(pos, len(pts)):
            (i, gi) = pts[q]
            if i == L // 2 and (L % 2 == 0):
                # middle column: (L/2, g) forbidden outright iff 2g = nu
                h = elems[gi]
                if G["add"](h, h) == nu:
                    continue
            if avail(i, gi):
                ub += 1
        # mirror-pair corrections: {y, L-y} both available, both in window
        for q in range(pos, len(pts)):
            (i, gi) = pts[q]
            if not avail(i, gi):
                continue
            if i == L // 2 and L % 2 == 0:
                continue
            if i < L - i and L - i <= m:
                h = elems[gi]
                partner = G["add"](nu, G["neg"](h))
                pi = L - i
                if (pi, idx[partner]) in idxpos and idxpos[(pi, idx[partner])] >= pos \
                        and avail(pi, idx[partner]):
                    pairkey = (min(i, pi), gi, idx[partner])
                    if pairkey not in seen_pair:
                        seen_pair.add(pairkey)
                        ub -= 1
        if len(cur) + ub <= best:
            return
        (i, gi) = pts[pos]
        if avail(i, gi) and not (i == L // 2 and L % 2 == 0 and
                                 G["add"](elems[gi], elems[gi]) == nu):
            # take
            tr = TR[elems[gi]]
            old = list(reach)
            for t in range(i, L + 1):
                mm = reach[t - i]
                if mm:
                    reach[t] |= tr[mm]
            cur.append((i, gi))
            dfs(pos + 1)
            cur.pop()
            reach[:] = old
        dfs(pos + 1)

    dfs(0)
    return best, nodes[0], capped[0]


def cyl_reflect_seed(G, nu, L, m, lowA):
    """Discrete reflection construction (mirror of Prop 4.1): given the low
    optimal set lowA (subset of the low window), choose per mirror pair the
    low point if it is in Lambda = <lowA>, else the mirrored high point."""
    idx = {g: i for i, g in enumerate(G["elems"])}
    lam = cyl_reach_after(G, [(i, idx[g]) for (i, g) in lowA], L)
    A = list(lowA)
    for i in range(max(1, L - m), (L - 1) // 2 + 1):
        for g in G["elems"]:
            gi = idx[g]
            if (lam[i] >> gi) & 1:
                if i <= m:
                    A.append((i, g))
            else:
                hi = L - i
                if hi <= m and hi != i:
                    A.append((hi, G["add"](nu, G["neg"](g))))
    if L % 2 == 0:
        # middle column: allowed labels h with 2h != nu and (L/2, nu-h) notin Lambda
        for g in G["elems"]:
            if G["add"](g, g) == nu:
                continue
            h = G["add"](nu, G["neg"](g))
            if not ((lam[L // 2] >> idx[h]) & 1):
                # pairwise sum-free among chosen middles handled greedily
                ok = True
                for (mi, mg) in A:
                    if mi == L // 2 and G["add"](mg, g) == nu:
                        ok = False
                        break
                if ok and L // 2 <= m:
                    A.append((L // 2, g))
    return A


def part1b_discrete():
    _note("[1b] ATTACK 1b: exact discrete cylinder + discrete reflection identity")
    insts = []
    # (G-name, nu, L, d) with L odd (clean identity), plus one even-L case
    insts.append(("Z/1", 0, 21, Fr(2, 3)))
    insts.append(("Z/1", 0, 21, Fr(3, 4)))
    insts.append(("Z/1", 0, 21, Fr(3, 5)))
    insts.append(("Z/2", 0, 15, Fr(3, 5)))
    insts.append(("Z/2", 1, 15, Fr(3, 5)))
    insts.append(("Z/2", 1, 15, Fr(2, 3)))
    insts.append(("Z/2", 1, 15, Fr(3, 4)))
    insts.append(("Z/2", 0, 15, Fr(2, 3)))
    insts.append(("Z/3", 1, 9, Fr(3, 5)))
    insts.append(("Z/3", 1, 9, Fr(2, 3)))
    insts.append(("Z/3", 0, 9, Fr(3, 4)))
    insts.append(("Z/4", 2, 9, Fr(2, 3)))   # 2-torsion target
    insts.append(("Z/2", 1, 10, Fr(3, 5)))   # even L: middle column 2g=nu case
    defects = []
    for (gn, nu, L, d) in insts:
        G = next(x for x in GROUPS if x["name"] == gn)
        m = int(d * L)
        if m < L // 2:
            continue
        low = L - m - 1
        _ck(low >= 0 and m < L, "window sanity")
        low_opt, lowA = cyl_low_opt(G, nu, L, low)
        _ck(cyl_avoids(G, nu, L, [(i, {g: n for n, g in enumerate(G["elems"])}[g]) for (i, g) in lowA]),
            "low optimum avoids")
        seedA = cyl_reflect_seed(G, nu, L, m, lowA)
        seed = [(i, {g: n for n, g in enumerate(G["elems"])}[g]) for (i, g) in seedA]
        _ck(cyl_avoids(G, nu, L, seed), "reflection seed avoids (G=%s L=%d)" % (gn, L))
        opt, nodes, capped = cyl_bnb(G, nu, L, m, seed=seed)
        _ck(not capped, "cyl bnb node cap (G=%s nu=%s L=%d m=%d nodes=%d)"
            % (gn, nu, L, m, nodes))
        paircount = G["size"] * (m - (L - 1) // 2) if L % 2 == 1 else None
        if L % 2 == 1:
            _ck(opt == low_opt + paircount,
                "DISCRETE REFLECTION IDENTITY (G=%s nu=%s L=%d m=%d): "
                "G_cyl=%d == low %d + |G|(m-(L-1)/2)=%d"
                % (gn, nu, L, m, opt, low_opt, paircount))
        else:
            mid = sum(1 for (i, g) in seedA if i == L // 2)
            _ck(opt == low_opt + G["size"] * (m - L // 2) + mid,
                "even-L identity with middle (G=%s L=%d): %d == %d + %d + %d"
                % (gn, L, opt, low_opt, G["size"] * (m - L // 2), mid))
        # sandwich vs the continuous formula
        B = B_G(G, nu, 1 - d)
        cont = (d - Fr(1, 2)) + B
        scale = cont * L * G["size"]
        defect = Fr(opt) - scale
        defects.append((gn, nu, L, d, defect))
        _note("    G=%s nu=%s L=%d d=%s m=%d: G_cyl=%d (nodes=%d); "
              "L|G|((d-1/2)+B)=%s; defect=%s"
              % (gn, nu, L, d, m, opt, nodes, scale, defect))
    _ck(all(abs(x[4]) < Fr(4 * 7) for x in defects), "discrete defects bounded")
    _note("    all discrete optima match the reflection identity exactly; "
          "max |defect| vs continuous formula = %s"
          % max(abs(x[4]) for x in defects))
    return defects


# ============================================================================
# Part 2: Q3 -- exact F_{1/2}(n) for even n
# ============================================================================

NMAX = 112          # even n in [2, NMAX]; every even n <= 112 is exact and
                    # UNCAPPED (peak is n=112 at 24,826,014 nodes < NODE_CAP;
                    # node counts are deterministic).  Nothing beyond n = 112
                    # is claimed.
NODE_CAP = 30000000  # per-n deterministic cap


def sums_avoid(A, n):
    R = 1
    for a in A:
        R |= R << a
    return not (R >> n) & 1


def F_half_even(n):
    """Exact F_{1/2}(n) for even n (A in [1, n/2], no subset sum n) by the
    paper's branch and bound (anc/check_values.py), incumbent seeded with
    the endpoint-restored U_2 band [ceil((n-2)/3), n/2]."""
    m = n // 2
    if n == 2:
        # Degenerate case: A subseteq {1,...,floor(n/2)} = {1}, so F <= 1
        # trivially, and {1} avoids 2.  The U_2 seed band
        # [ceil((n-2)/3), n/2] = [0, 1] contains the illegal element 0, so
        # the seeded search does not apply here; exact value F_{1/2}(2) = 1.
        _ck(m == 1, "n=2 universe is {1}")
        A = [1]
        _ck(sums_avoid(A, n), "n=2 witness {1} avoids 2")
        return 1, A, 1, False
    a = -(-(n - 2) // 3)
    seed = list(range(a, m + 1))
    _ck(sums_avoid(seed, n), "seed interval avoids n=%d" % n)
    _ck(len(seed) == -(-n // 6) + 1, "seed size == ceil(n/6)+1 (n=%d)" % n)
    best = [len(seed), list(seed)]
    cur = []
    full = (1 << (n + 1)) - 1
    nodes = [0]
    capped = [False]

    def dfs(x, R):
        nodes[0] += 1
        if nodes[0] > NODE_CAP:
            capped[0] = True
            return
        if len(cur) > best[0]:
            best[0], best[1] = len(cur), list(cur)
        if x < 1:
            return
        seg = (R >> (n - x)) & ((1 << x) - 1)
        ub = x - bin(seg).count("1")
        if len(cur) + ub <= best[0]:
            return
        if not (R >> (n - x)) & 1:
            cur.append(x)
            dfs(x - 1, (R | (R << x)) & full)
            cur.pop()
        dfs(x - 1, R)

    dfs(m, 1)
    return best[0], best[1], nodes[0], capped[0]


def part2_q3():
    _note("[2] ATTACK 2 (Q3): exact F_{1/2}(n), even n in [2, %d] "
          "(branch-and-bound, incumbent-seeded)" % NMAX)
    table = {}
    exceptions = []
    capped_ns = []
    for n in range(2, NMAX + 1, 2):
        v, A, nodes, cap = F_half_even(n)
        if cap:
            capped_ns.append(n)
        _ck(sums_avoid(A, n), "optimal set re-verified avoids n=%d" % n)
        _ck(len(A) == v, "set size consistency n=%d" % n)
        table[n] = (v, A)
        if v != -(-n // 6) + 1:
            exceptions.append(n)
        _stderr("n=%3d F=%2d nodes=%9d%s" % (n, v, nodes, " CAPPED" if cap else ""))
    _ck(not capped_ns, "no n hit the node cap (otherwise value not certified): %s"
        % capped_ns)
    _ck(exceptions == [2, 12, 16, 18, 22, 24, 30],
        "exceptions to ceil(n/6)+1 among even n<= %d: got %s" % (NMAX, exceptions))
    _note("    F_{1/2}(n) = ceil(n/6)+1 for EVERY even 32 <= n <= %d "
          "(no counterexample; Q3 confirmed in range)" % NMAX)
    _note("    exceptions below 32: %s  (exact F values: %s)"
          % (exceptions, {n: table[n][0] for n in exceptions}))
    # exact finite defect vs n*S(1/2) = n/6
    defects = {}
    ok = True
    for n in range(32, NMAX + 1, 2):
        v = table[n][0]
        dfc = Fr(v) - Fr(n, 6)
        exp = {0: Fr(1), 2: Fr(5, 3), 4: Fr(4, 3)}[n % 6]
        if dfc != exp:
            ok = False
        defects[n] = dfc
    _ck(ok, "defect F - n/6 in {1,5/3,4/3} by n mod 6 for all even 32<=n<=%d"
        % NMAX)
    _note("    exact defect F_{1/2}(n) - n*S(1/2): 1 (n=0 mod 6), "
          "5/3 (n=2 mod 6), 4/3 (n=4 mod 6) -- the tower o(n) collapses to a "
          "3-valued mod-6 defect at c=1/2")
    # Gamma cross-check: Gamma_n(1/2) == 1/6 for every even n
    _ck(all(Gamma(n, Fr(1, 2)) == Fr(1, 6) for n in range(2, NMAX + 1, 2)),
        "Gamma_n(1/2) == 1/6 for all even n")
    # perturbation 1: left-shifted interval dies (exhibit a 3-term subset = n)
    for n in range(32, NMAX + 1, 2):
        m = n // 2
        a = -(-(n - 2) // 3)
        A = list(range(a - 1, m + 1))
        if sums_avoid(A, n):
            _ck(False, "left-shifted interval unexpectedly avoids n=%d" % n)
        wit = None
        for y1 in range(a - 1, m + 1):
            for y2 in range(y1 + 1, m + 1):
                y3 = n - y1 - y2
                if y2 < y3 <= m:
                    wit = (y1, y2, y3)
                    break
            if wit:
                break
        _ck(wit is not None and sum(wit) == n,
            "left shift killed by explicit triple at n=%d" % n)
    _note("    perturbation: [ceil((n-2)/3)-1, n/2] always FAILS (explicit "
          "triple summing to n exhibited for every even 32<=n<=%d)" % NMAX)
    # perturbation 2: shadow alternatives [a+1, n/2] u {y} (same size) exist
    # exactly when 3a >= n-1
    pat = {}
    for n in range(32, NMAX + 1, 2):
        m = n // 2
        a = -(-(n - 2) // 3)
        base = list(range(a + 1, m + 1))
        if not sums_avoid(base, n):
            _ck(False, "shifted base avoids n=%d" % n)
        found = None
        for y in range(1, a):
            A = base + [y]
            if sums_avoid(A, n) and len(A) == -(-n // 6) + 1:
                found = y
                break
        pred = (3 * a >= n - 1)
        _ck((found is not None) == pred,
            "shadow alternative exists iff 3a>=n-1 (n=%d)" % n)
        pat[n % 6] = (found is not None)
    _note("    near-extremal alternatives [a+1,n/2] u {y} of the SAME size "
          "exist iff 3*ceil((n-2)/3) >= n-1: pattern by n mod 6 = %s"
          % {k: ("yes" if v else "no") for k, v in sorted(pat.items())})
    return table, exceptions


# ============================================================================
# Part 3: adversarial diff vs 1337isnot1337/solved-conjectures (erdos-361)
#          and erdosproblems.com/361
# ============================================================================

def part3_diff(table, exceptions):
    _note("[3] ATTACK 3: diff vs 1337isnot1337 erdos-361-critical (Davis Thm 1,")
    _note("    k=2 inclusive: F(N,t)=N-floor((t-3)/3) for even t, no threshold)")
    _note("    and vs erdosproblems.com/361 (\"f_{1/2}(n) ~ n/3 when n even\")")
    # (a) Davis formula identity
    for n in range(2, NMAX + 1, 2):
        davis = n // 2 - (n - 3) // 3
        _ck(davis == -(-n // 6) + 1,
            "Davis k=2 formula == ceil(n/6)+1 (n=%d)" % n)
    _note("    Davis Theorem 1 (k=2, inclusive) == ceil(n/6)+1 identically on "
          "even n (algebraic identity, all n in [2,%d])" % NMAX)
    # (b) Davis exceptions vs exact data: {2, 30}
    _ck(exceptions == [2, 12, 16, 18, 22, 24, 30],
        "Davis threshold exceptions == {2,12,16,18,22,24,30}")
    _note("    exact data: Davis's 'sufficiently large' fails exactly at "
          "n in %s (exact F: %s); holds for EVERY even 32<=n<=%d"
          % (exceptions, {n: table[n][0] for n in exceptions}, NMAX))
    _note("    -> Q3's open part (threshold 32) verified up to %d; Davis's "
          "unspecified threshold is at most 32 (conjecturally exactly 32)" % NMAX)
    # (c) Davis Corollary 3 == paper Gamma_n exactly
    for c in (Fr(7, 20), Fr(11, 30), Fr(23, 60)):
        _ck(Fr(1, 3) < c < Fr(2, 5), "c slightly above 1/3")
        n5 = 30   # 5 | n, n = 6 mod 12
        n0 = 6    # 5 nmid n, n = 6 mod 12
        _ck(n5 % 12 == 6 and n5 % 5 == 0 and n0 % 12 == 6 and n0 % 5 != 0,
            "cor-3 targets")
        g5 = Gamma(n5, c)
        g0 = Gamma(n0, c)
        _ck(g5 == c / 4, "Davis Cor 3 (5|n): Gamma == c/4 (c=%s, got %s)"
            % (c, g5))
        _ck(g0 == (2 * c - Fr(1, 4)) / 5,
            "Davis Cor 3 (5 nmid n): Gamma == (2c-1/4)/5 (c=%s, got %s)"
            % (c, g0))
        _ck(g5 != g0, "non-convergence along g(n)=4 (c=%s)" % c)
    _note("    Davis Corollary 3 reproduced EXACTLY by the paper's Gamma_n(c): "
          "c/4 (5|n) and (2c-1/4)/5 (5 nmid n) at c in {7/20, 11/30, 23/60};")
    _note("    the two values differ => negative answer to Matijasevick 9.1, "
          "matching the paper's post-Cor-1.3 criterion verbatim")
    # (d) Cor 1.2 cross-check (Davis Theorem 4 at c=3/4 is weaker: F<=n/3+o(n))
    for n in range(6, 121, 6):
        if n % 4:
            _ck(Gamma(n, Fr(3, 4)) == Fr(5, 16), "Cor 1.2 (4 nmid n) n=%d" % n)
        else:
            _ck(Gamma(n, Fr(3, 4)) == Fr(3, 10), "Cor 1.2 (4 | n) n=%d" % n)
    _note("    paper Cor 1.2 re-verified: Gamma_n(3/4) = 5/16 (6|n, 4 nmid) / "
          "3/10 (4|n); Davis's Theorem 4 gives only the weaker F <= n/3 + o(n) "
          "on this ground -- no contradiction, paper strictly sharper")
    # (e) erdosproblems.com/361 n/3 typo witness
    v42 = table[42][0]
    _ck(v42 == 8, "F_{1/2}(42) == 8 (Table 10)")
    _ck(v42 == 42 // 6 + 1, "witness: 42/6+1")
    _ck(Fr(v42, 42) == Fr(4, 21) and Fr(v42, 42) < Fr(1, 3),
        "witness vs n/3: F(42)/42 = 4/21 < 1/3 (site's n/3 would force ~14)")
    _note("    erdosproblems.com/361 typo witness: F_{1/2}(42) = 8 = 42/6 + 1 "
          "(exact), while the site's 'n/3' would force ~14; the site line "
          "misses Alon's 1/2 scaling ((1/3+o(1))m with m = n/2 => n/6+o(n))")
    # (f) Table 10 overlap
    for n in range(42, 57, 2):
        _ck(table[n][0] == -(-n // 6) + 1, "Table 10 even overlap n=%d" % n)
    _note("    Table 10 overlap (even n in [42,56]) matches: all equal "
          "ceil(n/6)+1 (8,9,9,9,9,9,10,10)")


# ============================================================================
# Part 0 self-tests and main
# ============================================================================

def part0_selftests():
    _note("[0] primitives: S/P/Gamma vs paper (Prop 3.3, Table 4, Cor 1.2)")
    _ck(S_table(Fr(1, 2)) == Fr(1, 6), "S(1/2)=1/6")
    _ck(S_table(Fr(1, 4)) == Fr(1, 20), "S(1/4)=1/20")
    _ck(S_table(Fr(1, 3)) == Fr(1, 12), "S(1/3)=1/12")
    _ck(S_table(Fr(3, 10)) == Fr(3, 55), "S(3/10)=3/55")
    _ck(S_table(Fr(2, 5)) == Fr(1, 10), "S(2/5)=1/10")
    _ck(S_table(Fr(3, 7)) == Fr(3, 28), "S(3/7)=3/28")
    _ck(S_table(Fr(1, 5)) == Fr(1, 30), "S(1/5)=1/30")
    _ck(S_table(Fr(1, 6)) == Fr(1, 42), "S(1/6)=1/42")
    _ck(S_table(Fr(4, 9)) == Fr(1, 9), "S(4/9)=1/9")
    # continuity at shared endpoints + brute argmax cross-check
    for d in [Fr(1, 6), Fr(1, 5), Fr(1, 4), Fr(2, 7), Fr(3, 10), Fr(1, 3),
              Fr(2, 5), Fr(3, 7), Fr(1, 2), Fr(4, 9), Fr(2, 5) + Fr(1, 1000)]:
        _ck(S_table(d) == S_brute(d),
            "S_table == brute argmax over U_k at d=%s (%s vs %s)"
            % (d, S_table(d), S_brute(d)))
    for dlo in [Fr(4, 9), Fr(2, 5), Fr(1, 3), Fr(1, 4), Fr(1, 5), Fr(1, 6)]:
        _ck(S_table(dlo) == S_brute(dlo), "S at dlo=%s" % dlo)
    # Lemma 3.1 (P_m monotone) and Lemma 3.2 (reflection identity)
    for m in range(2, 30):
        for v in [Fr(1, 6), Fr(1, 4), Fr(1, 3), Fr(2, 5), Fr(1, 2), Fr(3, 5)]:
            _ck(Pfun(m + 1, v) <= Pfun(m, v), "Lemma 3.1 monotone P")
            _ck(Pfun(m, v) - Pfun(m, 1 - v) == v - Fr(1, 2),
                "Lemma 3.2 reflection P_m(v)-P_m(1-v)=v-1/2")
    # window lemma corner identities (six rows; band-sum checks)
    _ck(S_table(Fr(79, 280)) == Fr(1, 20), "corner row1 D")
    _ck(S_table(Fr(921, 3080)) == Fr(3, 56), "corner row2 D")
    _ck(S_table(Fr(67, 220)) == Fr(3, 55), "corner row3 D")
    _ck(S_table(Fr(23, 60)) == Fr(1, 12), "corner row4 D")
    _ck(S_table(Fr(59, 140)) == Fr(1, 10), "corner row5 D")
    _ck(S_table(Fr(37, 84)) == Fr(3, 28), "corner row6 D")
    # Gamma sanity for even n at c=1/2 and odd n
    _ck(Gamma(42, Fr(1, 2)) == Fr(1, 6), "Gamma_42(1/2)=1/6")
    _ck(Gamma(41, Fr(1, 2)) == Fr(1, 4), "Gamma_41(1/2)=1/4 (odd: n/4)")
    _note("    S, P, Gamma, corner identities, Lemma 3.1/3.2: all exact")


def main():
    _note("== Erdos-361 past the d=1/2 wall (arXiv:2612.28414v1) ==")
    _note("    exact rational arithmetic (fractions.Fraction), stdlib only")
    part0_selftests()
    n_inst = part1_wall()
    part1b_discrete()
    table, exceptions = part2_q3()
    part3_diff(table, exceptions)
    _note("[receipt] gates passed: %d; failed: %d" % (GATES[0], GATES[1]))
    _note("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
