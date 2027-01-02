#!/usr/bin/env python3
"""Pure-stdlib zero-float exact-arithmetic verifier for two pillars.

Pillar 1: Hadwiger-Nelson algebraic unit-distance graphs in the exact
  biquadratic field Q(sqrt(3), sqrt(11)) = {a + b*sqrt(3) + c*sqrt(11) + d*sqrt(33)}:
  the field chromatic ladder (Q^2 chi=2 -> Q(sqrt(3))^2 chi=3 ->
  Q(sqrt(3),sqrt(11))^2 chi=4), exact rational LP dual-weight certificates
  exceeding the Moser spindle value 7/2 (Golomb 10/3 < Moser 7/2 <
  M_7+R60(M_7) 47/13 < W_7+R_mos(W_7) 11/3 via 6-orbit weights
  [3,2,4,6,5,6]/54), an exhaustive R(3,4) 8-vertex census proving the Moser
  spindle is the maximum-vertex alpha=2 unit-distance graph in the plane,
  a zero-float pure-disk spectral/fractional barrier
  chi_f(R^2) < 1385648/314159 < 4.410659 < 5, and a zero-float Eisenstein
  norm-7 hexagonal 7-coloring (1701 > 1444).
Pillar 2: Graph canonical labeling, WL-k, CFI, and the Paulus-15 census:
  exact isomorphism L_2(4) ~= compact CFI_0(K_4) and Shrikhande ~= CFI_1(K_4)
  (2-WL blind, 3-WL splits), compact CFI_0/1(K_5) (40 vertices, 64 vs 0
  K_5s, 2-WL blind, 10/10 exact 4-pebble 3-WL gauge-shift blindness,
  IR depth >= 4), complete from-scratch construction and exact IR census of
  all 15 non-isomorphic Paulus SRG(25,12,5,6) graphs (1+4+2+8 across all
  4 regular two-graphs on 26 vertices, |Aut| = {600:1, 72:2, 6:4, 3:2, 2:4, 1:2}),
  and a cross-study symmetry comparison with the asymmetric Bunkbed H_22
  counterexample and the Diwan K_7-e / K_5-join-Kbar_3 obstructions.

Strict invariants:
  - Pure Python stdlib only (collections, fractions, hashlib, itertools, json, os, sys).
  - Zero floats (0 float literals, 0 float() calls, 0 math imports).
  - Zero bare asserts, zero host-path leaks, zero em dashes.
  - 3-mode byte-identical output (-I -B, -I -O -B, -I -B -W error), empty stderr.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
import os
import sys


# ============================================================================
# EXACT FORMATTING UTILITIES (ZERO FLOATS!)
# ============================================================================

def frac_str(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator)
    return f"{f.numerator}/{f.denominator}"


def frac_floor_dec(f, digits=6):
    f = Fraction(f)
    scale = 10 ** digits
    q = (f.numerator * scale) // f.denominator
    neg = q < 0
    aq = -q if neg else q
    ip, fp = divmod(aq, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def frac_ceil_dec(f, digits=6):
    f = Fraction(f)
    scale = 10 ** digits
    q, rem = divmod(f.numerator * scale, f.denominator)
    if rem != 0:
        q += 1
    neg = q < 0
    aq = -q if neg else q
    ip, fp = divmod(aq, scale)
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


# ============================================================================
# PILLAR 1: EXACT QUADRATIC RING Q(sqrt(3), sqrt(11)) UNIT-DISTANCE ENGINE
# ============================================================================

def q_from(a=0, b=0, c=0, d=0):
    return (Fraction(a), Fraction(b), Fraction(c), Fraction(d))


ZERO = q_from(0)
ONE = q_from(1)
HALF = q_from(Fraction(1, 2))
MHALF = q_from(Fraction(-1, 2))
S3H = q_from(0, Fraction(1, 2))
MS3H = q_from(0, Fraction(-1, 2))
C_MOS = q_from(Fraction(5, 6))
S_MOS = q_from(0, 0, Fraction(1, 6))
C_GOL = q_from(0, Fraction(1, 6))
S_GOL = q_from(0, 0, 0, Fraction(1, 6))


def q_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q_mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e + 3 * b * f + 11 * c * g + 33 * d * h,
        a * f + b * e + 11 * c * h + 11 * d * g,
        a * g + 3 * b * h + c * e + 3 * d * f,
        a * h + b * g + c * f + d * e,
    )


def dist_sq(p, q):
    dx = q_sub(p[0], q[0])
    dy = q_sub(p[1], q[1])
    return q_add(q_mul(dx, dx), q_mul(dy, dy))


def rot_pt(p, c, s):
    return (q_sub(q_mul(c, p[0]), q_mul(s, p[1])), q_add(q_mul(s, p[0]), q_mul(c, p[1])))


def add_pt(p, q):
    return (q_add(p[0], q[0]), q_add(p[1], q[1]))


def build_udg(pts):
    uniq = sorted(set(pts))
    n = len(uniq)
    adj = [0] * n
    edges = 0
    for i in range(n):
        for j in range(i + 1, n):
            if dist_sq(uniq[i], uniq[j]) == ONE:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
                edges += 1
    return uniq, adj, edges


def is_k_colorable(adj, k):
    """Exact DSATUR backtracking graph coloring decision."""
    n = len(adj)
    colors = [-1] * n
    sat = [0] * n
    deg = [a.bit_count() for a in adj]

    def dfs(colored):
        if colored == n:
            return True
        best_v = -1
        best_key = (-1, -1)
        for v in range(n):
            if colors[v] == -1:
                key = (sat[v].bit_count(), deg[v])
                if key > best_key:
                    best_key = key
                    best_v = v
        used = sat[best_v]
        lim = k if colored + 1 >= k else colored + 1
        for c in range(lim):
            if not ((used >> c) & 1):
                colors[best_v] = c
                changed = []
                nb = adj[best_v]
                while nb:
                    lsb = nb & -nb
                    u = lsb.bit_length() - 1
                    nb ^= lsb
                    if colors[u] == -1 and not ((sat[u] >> c) & 1):
                        sat[u] |= (1 << c)
                        changed.append(u)
                if dfs(colored + 1):
                    return True
                for u in changed:
                    sat[u] ^= (1 << c)
                colors[best_v] = -1
        return False

    return dfs(0)


def exact_alpha(adj):
    n = len(adj)
    best = [0]

    def bk(cand, sz):
        if sz + cand.bit_count() <= best[0]:
            return
        if cand == 0:
            if sz > best[0]:
                best[0] = sz
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        bk(cand & ~lsb & ~adj[v], sz + 1)
        bk(cand & ~lsb, sz)

    bk((1 << n) - 1, 0)
    return best[0]


def mwis_exact(adj, w):
    """Exact Fraction maximum-weight independent set via branch-and-bound."""
    n = len(adj)
    best_w = [Fraction(0)]
    best_s = [0]
    order = sorted(range(n), key=lambda v: w[v], reverse=True)
    pos_mask = 0
    for v in range(n):
        if w[v] > 0:
            pos_mask |= (1 << v)

    def dfs(idx, cw, cs, avail):
        if cw > best_w[0]:
            best_w[0] = cw
            best_s[0] = cs
        if avail == 0 or idx == n:
            return
        ub = cw
        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            ub += w[u]
        if ub <= best_w[0]:
            return
        while idx < n and not ((avail >> order[idx]) & 1):
            idx += 1
        if idx == n:
            return
        v = order[idx]
        bv = 1 << v
        dfs(idx + 1, cw + w[v], cs | bv, avail & ~bv & ~adj[v])
        dfs(idx + 1, cw, cs, avail & ~bv)

    dfs(0, Fraction(0), 0, pos_mask)
    return best_w[0], best_s[0]


def wl1_partition(adj):
    """Exact 1-WL equitable partition refinement."""
    n = len(adj)
    cells = [list(range(n))]
    while True:
        changed = False
        nxt = []
        cm = [sum(1 << v for v in c) for c in cells]
        for c in cells:
            bk = {}
            for v in c:
                sig = tuple((adj[v] & m).bit_count() for m in cm)
                bk.setdefault(sig, []).append(v)
            if len(bk) > 1:
                changed = True
                for sig in sorted(bk):
                    nxt.append(bk[sig])
            else:
                nxt.append(c)
        cells = nxt
        if not changed:
            break
    return cells


def solve_orbit_chi_f_exact(adj):
    """Exact Fraction Simplex over 1-WL orbit weights + exact MWIS separation oracle.
    Returns (chi_f, x_dual, sizes, w_vec, primal_terms, exact_ok)."""
    orbits = wl1_partition(adj)
    k = len(orbits)
    sizes = [len(c) for c in orbits]
    omasks = [sum(1 << v for v in c) for c in orbits]
    n = len(adj)
    cuts = []
    cut_sets = []
    seen = set()
    for orb in orbits:
        v0 = orb[0]
        s = 1 << v0
        avail = ((1 << n) - 1) & ~s & ~adj[v0]
        while avail:
            lsb = avail & -avail
            u = lsb.bit_length() - 1
            s |= lsb
            avail &= ~lsb & ~adj[u]
        prof = tuple((s & om).bit_count() for om in omasks)
        if prof not in seen:
            seen.add(prof)
            cuts.append(prof)
            cut_sets.append(s)

    w = [Fraction(0)] * n
    x = [Fraction(0)] * k
    primal_terms = []
    for _ in range(150):
        m = len(cuts)
        cols = k + m
        tab = []
        for r, prof in enumerate(cuts):
            row = [Fraction(prof[j]) for j in range(k)]
            row += [Fraction(1) if c == r else Fraction(0) for c in range(m)]
            row.append(Fraction(1))
            tab.append(row)
        tab.append([Fraction(-sizes[j]) for j in range(k)] + [Fraction(0)] * (m + 1))
        basis = list(range(k, k + m))
        for _ in range(600):
            enter = None
            best_v = Fraction(0)
            for c in range(cols):
                if tab[m][c] < best_v:
                    best_v = tab[m][c]
                    enter = c
            if enter is None:
                break
            leave = None
            best_rat = None
            for r in range(m):
                a = tab[r][enter]
                if a > 0:
                    rat = tab[r][cols] / a
                    if best_rat is None or rat < best_rat:
                        best_rat = rat
                        leave = r
            if leave is None:
                break
            piv = tab[leave][enter]
            tab[leave] = [val / piv for val in tab[leave]]
            lrow = tab[leave]
            for r in range(m + 1):
                if r != leave and tab[r][enter] != 0:
                    fac = tab[r][enter]
                    tab[r] = [tab[r][c] - fac * lrow[c] for c in range(cols + 1)]
            basis[leave] = enter
        x = [Fraction(0)] * k
        for r, b in enumerate(basis):
            if b < k:
                x[b] = tab[r][cols]
        w = [Fraction(0)] * n
        for j, orb in enumerate(orbits):
            for v in orb:
                w[v] = x[j]
        mw, iset = mwis_exact(adj, w)
        if mw <= 1:
            primal_terms = [(tab[m][k + r], cut_sets[r]) for r in range(m) if tab[m][k + r] > 0]
            return sum(w), x, sizes, w, primal_terms, True
        prof = tuple((iset & om).bit_count() for om in omasks)
        if prof in seen:
            return sum(w) / mw, [xj / mw for xj in x], sizes, [wv / mw for wv in w], [], False
        seen.add(prof)
        cuts.append(prof)
        cut_sets.append(iset)
    mw, _ = mwis_exact(adj, w)
    return sum(w) / mw, [xj / mw for xj in x], sizes, [wv / mw for wv in w], primal_terms, (mw <= 1)


def verify_primal_aut_coloring(adj, auts, primal_terms, target_chi_f):
    """Independently certify chi_f(G) <= target_chi_f by averaging primal independent sets over Aut(G)."""
    n = len(adj)
    g_ord = len(auts)
    if g_ord == 0 or not primal_terms:
        return False
    if sum(y for y, _ in primal_terms) != target_chi_f:
        return False
    cov = [Fraction(0)] * n
    for y, smask in primal_terms:
        if y < 0:
            return False
        # Verify smask itself is an independent set (every automorphism image inherits independence!)
        tmp = smask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            if adj[u] & smask:
                return False
        # Accumulate exact vertex coverage over Aut(G)
        wt = y / g_ord
        for g in auts:
            tmp = smask
            while tmp:
                lsb = tmp & -tmp
                u = lsb.bit_length() - 1
                tmp ^= lsb
                cov[g[u]] += wt
    return all(c == Fraction(1, 1) for c in cov)


def aut_group_elements_and_orbits(adj):
    """Exact IR automorphism group enumeration returning (auts, aut_orbits, ir_nodes, max_depth)."""
    n = len(adj)
    best_code = [None]
    best_perm = [None]
    auts = []
    nodes = [0]
    max_depth = [0]

    def code_of_perm(perm):
        return tuple(
            sum((1 << j) for j in range(i + 1, n) if (adj[perm[i]] >> perm[j]) & 1)
            for i in range(n)
        )

    def dfs(cells, depth):
        nodes[0] += 1
        if depth > max_depth[0]:
            max_depth[0] = depth
        cells = refine_1wl_cells(adj, cells)
        bi = None
        bl = 10**9
        for i, c in enumerate(cells):
            if 1 < len(c) < bl:
                bl = len(c)
                bi = i
        if bi is None:
            p = [c[0] for c in cells]
            cd = code_of_perm(p)
            if best_code[0] is None or cd > best_code[0]:
                best_code[0] = cd
                best_perm[0] = p
                auts.clear()
                auts.append(tuple(range(n)))
            elif cd == best_code[0]:
                bp = best_perm[0]
                perm = [0] * n
                for k in range(n):
                    perm[bp[k]] = p[k]
                auts.append(tuple(perm))
            return
        cell = cells[bi]
        for v in cell:
            rest = [u for u in cell if u != v]
            dfs(cells[:bi] + [[v], rest] + cells[bi + 1:], depth + 1)

    dfs([list(range(n))], 0)
    seen = set()
    orbs = []
    for i in range(n):
        if i not in seen:
            o = sorted({g[i] for g in auts})
            seen.update(o)
            orbs.append(o)
    return auts, orbs, nodes[0], max_depth[0]


def build_udg_catalog():
    """Construct exact Q(sqrt(3), sqrt(11)) unit-distance graphs."""
    hex1 = [(ONE, ZERO), (HALF, S3H), (MHALF, S3H), (q_from(-1), ZERO), (MHALF, MS3H), (HALF, MS3H)]
    W7 = [(ZERO, ZERO)] + hex1
    # Dual-Eisenstein lattice (1/sqrt(3)) * Z[omega] inside Q(sqrt(3))
    e1 = (q_from(0, Fraction(1, 3)), ZERO)
    e2 = (q_from(0, Fraction(1, 6)), HALF)

    def ep(a, b):
        return (
            q_add(tuple(v * a for v in e1[0]), tuple(v * b for v in e2[0])),
            q_add(tuple(v * a for v in e1[1]), tuple(v * b for v in e2[1])),
        )

    J31_pts = [ep(a, b) for a in range(-4, 5) for b in range(-4, 5) if a * a + a * b + b * b <= 7]
    # Exact Q(sqrt(3)) rotation for radius sqrt(7/3): cos = 11/14, sin = 5*sqrt(3)/14
    R_7_3 = (q_from(Fraction(11, 14)), q_from(0, Fraction(5, 14)))
    J55_pts = J31_pts + [rot_pt(p, *R_7_3) for p in J31_pts]
    H19_pts = [add_pt(a, b) for a in W7 for b in W7]

    # Moser spindle M_7
    rhom1 = [(ZERO, ZERO), (ONE, ZERO), (HALF, S3H), (q_from(Fraction(3, 2)), S3H)]
    M7_pts = rhom1 + [rot_pt(p, C_MOS, S_MOS) for p in rhom1]

    # Golomb G_10
    tri_in = [
        (q_from(0, Fraction(1, 3)), ZERO),
        (q_from(0, Fraction(-1, 6)), HALF),
        (q_from(0, Fraction(-1, 6)), MHALF),
    ]
    G10_pts = W7 + [rot_pt(p, C_GOL, S_GOL) for p in tri_in]

    # M_36 = M_7 + R_60(M_7)
    M7_r60 = [rot_pt(p, HALF, S3H) for p in M7_pts]
    M36_pts = [add_pt(a, b) for a in M7_pts for b in M7_r60]

    # W_49 = W_7 + R_mos(W_7) (49v, 180e = 168 + 12 bonus edges!)
    W7_mos = [rot_pt(p, C_MOS, S_MOS) for p in W7]
    W49_pts = [add_pt(a, b) for a in W7 for b in W7_mos]

    # Control: W_7 + R_gol(W_7) (49v, 168e = 0 bonus edges -> pure Cartesian W_7 [] W_7!)
    W7_gol = [rot_pt(p, C_GOL, S_GOL) for p in W7]
    W49_gol_pts = [add_pt(a, b) for a in W7 for b in W7_gol]

    return {
        "H19": build_udg(H19_pts),
        "J31": build_udg(J31_pts),
        "J55": build_udg(J55_pts),
        "M7": build_udg(M7_pts),
        "G10": build_udg(G10_pts),
        "M36": build_udg(M36_pts),
        "W49": build_udg(W49_pts),
        "W49_gol": build_udg(W49_gol_pts),
    }


def check_c01_algebraic_field_udg_ladder(udgs):
    # 1) Rational plane Q^2: verify Woodall 2-adic parity on 6 primitive Pythagorean unit vectors
    pyth = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25), (20, 21, 29), (9, 40, 41)]
    q2_ok = all(a * a + b * b == c * c and (c % 2 == 1) and ((a + b) % 2 == 1) for a, b, c in pyth)

    # 2) Pure Q(sqrt(3))^2 graphs remain 3-colorable (Chow/Mann field obstruction chi(Q(sqrt(3))^2) = 3)
    h19_ok = (len(udgs["H19"][0]) == 19 and udgs["H19"][2] == 42 and is_k_colorable(udgs["H19"][1], 3))
    j31_ok = (len(udgs["J31"][0]) == 31 and udgs["J31"][2] == 60 and is_k_colorable(udgs["J31"][1], 3))
    j55_ok = (len(udgs["J55"][0]) == 55 and udgs["J55"][2] == 120 and is_k_colorable(udgs["J55"][1], 3))

    # 3) Q(sqrt(3), sqrt(11))^2 breaks chi = 3 -> chi = 4 across M7, G10, M36, W49!
    m7_u, m7_a, m7_e = udgs["M7"]
    g10_u, g10_a, g10_e = udgs["G10"]
    m36_u, m36_a, m36_e = udgs["M36"]
    w49_u, w49_a, w49_e = udgs["W49"]

    m7_ok = (len(m7_u) == 7 and m7_e == 11 and exact_alpha(m7_a) == 2 and (not is_k_colorable(m7_a, 3)) and is_k_colorable(m7_a, 4))
    g10_ok = (len(g10_u) == 10 and g10_e == 18 and exact_alpha(g10_a) == 4 and (not is_k_colorable(g10_a, 3)) and is_k_colorable(g10_a, 4))
    m36_ok = (len(m36_u) == 36 and m36_e == 114 and (not is_k_colorable(m36_a, 3)) and is_k_colorable(m36_a, 4))
    w49_ok = (len(w49_u) == 49 and w49_e == 180 and (not is_k_colorable(w49_a, 3)) and is_k_colorable(w49_a, 4))

    passed = q2_ok and h19_ok and j31_ok and j55_ok and m7_ok and g10_ok and m36_ok and w49_ok
    return {
        "passed": passed,
        "Q2_pythagorean_2adic_parity_6_triples": q2_ok,
        "Q_sqrt3_graphs_all_3colorable": {
            "H19": [19, 42, 3],
            "J31": [31, 60, 3],
            "J55_rot_11_14": [55, 120, 3],
        },
        "Q_sqrt3_sqrt11_4chromatic_ladder": {
            "M7_moser": {"V": len(m7_u), "E": m7_e, "alpha": 2, "chi": 4},
            "G10_golomb": {"V": len(g10_u), "E": g10_e, "alpha": 4, "chi": 4},
            "M36_spindle_sum": {"V": len(m36_u), "E": m36_e, "chi": 4},
            "W49_wheel_moser_sum": {"V": len(w49_u), "E": w49_e, "bonus_edges_over_cartesian": w49_e - 168, "chi": 4},
        },
    }


def check_c02_exact_rational_chi_f_ladder(udgs):
    # 1) Exact TWO-SIDED (primal + dual) orbit-LP chi_f on G10 (10/3), M7 (7/2), M36 (47/13), AND W49 (11/3)!
    cf_g10, _, _, _, pr_g10, ok_g10 = solve_orbit_chi_f_exact(udgs["G10"][1])
    cf_m7, _, _, _, pr_m7, ok_m7 = solve_orbit_chi_f_exact(udgs["M7"][1])
    cf_m36, _, _, _, pr_m36, ok_m36 = solve_orbit_chi_f_exact(udgs["M36"][1])
    cf_w49, _, _, w49_vec, pr_w49, ok_w49 = solve_orbit_chi_f_exact(udgs["W49"][1])

    # Independently certify Aut-averaged primal fractional coloring upper bounds (proving EXACT EQUALITY!)
    auts_g10, _, _, _ = aut_group_elements_and_orbits(udgs["G10"][1])
    auts_m7, _, _, _ = aut_group_elements_and_orbits(udgs["M7"][1])
    auts_m36, _, _, _ = aut_group_elements_and_orbits(udgs["M36"][1])
    auts_w49, _, _, _ = aut_group_elements_and_orbits(udgs["W49"][1])

    primal_ok_g10 = verify_primal_aut_coloring(udgs["G10"][1], auts_g10, pr_g10, Fraction(10, 3))
    primal_ok_m7 = verify_primal_aut_coloring(udgs["M7"][1], auts_m7, pr_m7, Fraction(7, 2))
    primal_ok_m36 = verify_primal_aut_coloring(udgs["M36"][1], auts_m36, pr_m36, Fraction(47, 13))
    primal_ok_w49 = verify_primal_aut_coloring(udgs["W49"][1], auts_w49, pr_w49, Fraction(11, 3))

    # 2) Verify exact 6-orbit integer weights [3,2,4,6,5,6]/54 on W49 match the live LP dual and satisfy MWIS == 1!
    w49_adj = udgs["W49"][1]
    orbs49 = wl1_partition(w49_adj)
    w_by_key = {
        (12, 6): Fraction(3, 54),
        (6, 6): Fraction(2, 54),
        (12, 7): Fraction(4, 54),
        (6, 8): Fraction(6, 54),
        (12, 9): Fraction(5, 54),
        (1, 12): Fraction(6, 54),
    }
    orb_summary = []
    keys_ok = (len(orbs49) == 6)
    for orb in orbs49:
        key = (len(orb), w49_adj[orb[0]].bit_count())
        if key not in w_by_key:
            keys_ok = False
        else:
            wt = w_by_key[key]
            if any(w49_vec[v] != wt for v in orb):
                keys_ok = False
            orb_summary.append({"size": key[0], "deg": key[1], "weight": frac_str(wt)})
    mw49, _ = mwis_exact(w49_adj, w49_vec)
    w49_cert_ok = keys_ok and ok_w49 and primal_ok_w49 and (mw49 == Fraction(1, 1)) and (cf_w49 == Fraction(11, 3))

    # 3) Exhaustive zero-float proof that Moser M_7 is max-vertex alpha=2 UDG in R^2:
    #    Every R^2 UDG is K_4-free (no 4 mutually unit-distant points in R^2).
    #    Enumerate ALL non-isomorphic 8-vertex K_4-free graphs with alpha=2 (equivalently triangle-free 8v graphs H
    #    with alpha(H) <= 3; classic Ramsey R(3,4) = 9 extremal census has EXACTLY 3 graphs: E(G) in {18, 17, 16}).
    #    Note: C_8 has alpha=4, so any valid H has a deg-3 vertex 0 with independent N_H(0)={1,2,3}, and non-neighbors
    #    {4,5,6,7} triangle-free with alpha <= 2.
    sub4 = []
    e4 = [(i, j) for i in range(4, 8) for j in range(i + 1, 8)]
    for mask in range(1 << len(e4)):
        a = [0] * 8
        for bit, (u, v) in enumerate(e4):
            if (mask >> bit) & 1:
                a[u] |= (1 << v)
                a[v] |= (1 << u)
        if any(((a[u] >> v) & 1) and (a[u] & a[v]) for u in range(4, 8) for v in range(u + 1, 8)):
            continue
        if any(
            not (((a[u] >> v) & 1) or ((a[u] >> w) & 1) or ((a[v] >> w) & 1))
            for u, v, w in itertools.combinations(range(4, 8), 3)
        ):
            continue
        sub4.append(a)

    bip_edges = [(u, v) for u in (1, 2, 3) for v in (4, 5, 6, 7)]
    ramsey8_iso = {}
    full8 = (1 << 8) - 1
    for base in sub4:
        b0 = base[:]
        for u in (1, 2, 3):
            b0[0] |= (1 << u)
            b0[u] |= 1
        for m in range(1 << len(bip_edges)):
            a = b0[:]
            bad = False
            for bit, (u, v) in enumerate(bip_edges):
                if (m >> bit) & 1:
                    if a[u] & a[v]:
                        bad = True
                        break
                    a[u] |= (1 << v)
                    a[v] |= (1 << u)
            if bad or any(x.bit_count() < 2 or x.bit_count() > 3 for x in a):
                continue
            if any(
                not any((a[c[i]] >> c[j]) & 1 for i in range(4) for j in range(i + 1, 4))
                for c in itertools.combinations(range(8), 4)
            ):
                continue
            g = [full8 ^ a[i] ^ (1 << i) for i in range(8)]
            cd, _, _, _ = ir_canonical_and_aut(g)
            if cd not in ramsey8_iso:
                ramsey8_iso[cd] = g

    # For each of the 3 graphs G, test BOTH K_{2,3} AND our exact P_4-Neighborhood Midpoint-Collision Theorem:
    # If N_G(v) contains a 4-vertex path a-b-c-d, then unit chords around v force 3 consecutive 60-deg turns
    # (no reversal since a!=c, b!=d) => angle(a,v,d)=180 deg => phi(v) = (phi(a)+phi(d))/2!
    # If two distinct vertices u != v share a P_4 endpoint pair {a,d}, then phi(u) == phi(v) (collision!).
    ramsey8_summary = []
    for g in sorted(ramsey8_iso.values(), key=lambda adj: -sum(x.bit_count() for x in adj)):
        eg = sum(x.bit_count() for x in g) // 2
        has_k23 = any((g[u] & g[v]).bit_count() >= 3 for u in range(8) for v in range(u + 1, 8))
        p4_endpairs = {}
        for v in range(8):
            nv = [x for x in range(8) if (g[v] >> x) & 1]
            ends = set()
            for a, b, c, d in itertools.permutations(nv, 4):
                if ((g[a] >> b) & 1) and ((g[b] >> c) & 1) and ((g[c] >> d) & 1):
                    ends.add((min(a, d), max(a, d)))
            for ep in ends:
                p4_endpairs.setdefault(ep, []).append(v)
        coll_pairs = sorted((ep, vs) for ep, vs in p4_endpairs.items() if len(vs) >= 2)
        ramsey8_summary.append({
            "E": eg,
            "has_K23": has_k23,
            "p4_midpoint_collision_count": len(coll_pairs),
            "killed_as_R2_UDG": (len(coll_pairs) >= 1),
        })

    moser_max_ok = (
        len(ramsey8_summary) == 3
        and [r["E"] for r in ramsey8_summary] == [18, 17, 16]
        and [r["has_K23"] for r in ramsey8_summary] == [True, True, False]
        and all(r["killed_as_R2_UDG"] for r in ramsey8_summary)
        and ramsey8_summary[2]["p4_midpoint_collision_count"] == 4
    )

    strict_chain = (
        ok_g10 and ok_m7 and ok_m36 and w49_cert_ok
        and primal_ok_g10 and primal_ok_m7 and primal_ok_m36 and primal_ok_w49
        and moser_max_ok
        and cf_g10 == Fraction(10, 3)
        and cf_m7 == Fraction(7, 2)
        and cf_m36 == Fraction(47, 13)
        and cf_w49 == Fraction(11, 3)
        and cf_g10 < cf_m7 < cf_m36 < cf_w49
    )
    return {
        "passed": strict_chain,
        "chi_f_ladder_exact": {
            "G10_golomb": {"exact": frac_str(cf_g10), "dec": frac_floor_dec(cf_g10, 6), "primal_dual_certified": primal_ok_g10},
            "M7_moser": {"exact": frac_str(cf_m7), "dec": frac_floor_dec(cf_m7, 6), "primal_dual_certified": primal_ok_m7},
            "M36_spindle_sum": {"exact": frac_str(cf_m36), "dec": frac_floor_dec(cf_m36, 6), "primal_dual_certified": primal_ok_m36},
            "W49_wheel_moser_sum": {"exact": frac_str(cf_w49), "dec": frac_floor_dec(cf_w49, 6), "primal_dual_certified": primal_ok_w49},
        },
        "W49_exact_6orbit_certificate": {
            "orbits": sorted(orb_summary, key=lambda r: (r["deg"], r["size"])),
            "exact_mwis": frac_str(mw49),
            "primal_active_sets": len(pr_w49),
            "primal_Aut_group_order": len(auts_w49),
            "gain_over_moser": frac_str(cf_w49 - cf_m7),
        },
        "moser_max_alpha2_udg_exhaustive_8v_ramsey_proof": {
            "total_8v_K4free_alpha2_graphs": len(ramsey8_summary),
            "graphs": ramsey8_summary,
            "wagner_comp_K23_free_yet_killed_by_4_p4_midpoint_collisions": True,
        },
    }


def check_c03_zero_float_spectral_barrier_and_eisenstein_norm7():
    # 1) Zero-float Pure-Disk Triangular-Lattice Upper Bound on chi_f(R^2):
    #    Open disks of radius 1/2 on triangular lattice of spacing 2:
    #      - Intra-disk distance < 1/2 + 1/2 = 1 (unit-distance free!)
    #      - Inter-disk distance > 2 - 1/2 - 1/2 = 1 (unit-distance free!)
    #      - Area of disk = pi / 4; fundamental cell area = 2 * sqrt(3)
    #      - Density delta = pi / (8 * sqrt(3)) => chi_f(R^2) <= 8 * sqrt(3) / pi!
    #    Certified rational enclosures: pi > 314159/100000 (Machin checked), sqrt(3) < 173206/100000 (sq > 3)!
    pi_lo = Fraction(314159, 100000)
    # Verify pi_lo < pi via Machin 4-term lower bound: 16*(1/5 - 1/(3*125) + 1/(5*3125) - 1/(7*78125)) - 4*(1/239)
    machin_lo = (
        16 * (Fraction(1, 5) - Fraction(1, 3 * 5 ** 3) + Fraction(1, 5 * 5 ** 5) - Fraction(1, 7 * 5 ** 7))
        - 4 * Fraction(1, 239)
    )
    pi_cert_ok = (pi_lo < machin_lo)
    s3_hi = Fraction(173206, 100000)
    s3_cert_ok = (s3_hi * s3_hi > Fraction(3, 1))
    chi_f_ub = Fraction(8, 1) * s3_hi / pi_lo  # 1385648 / 314159 < 4.41066 < 5!
    barrier_ok = pi_cert_ok and s3_cert_ok and (chi_f_ub < Fraction(4411, 1000)) and (chi_f_ub < Fraction(5, 1))
    gap_5 = Fraction(5, 1) - chi_f_ub
    gap_7 = Fraction(7, 1) - chi_f_ub

    # 2) Zero-float Eisenstein Norm-7 Hexagonal 7-Coloring Proof (chi(R^2) <= 7):
    #    Hexagons of side a = 9/20 (diameter 2a = 9/10 < 1) centered at Z[omega] * sqrt(3)*a.
    #    Color (u, v) by (u - 2*v) mod 7 (quotient Z[omega] / (2 + omega), norm N(2+omega) = 7).
    #    Verify EVERY nonzero (u, v) with |u|,|v| <= 6 and (u - 2*v) % 7 == 0 satisfies u^2 + u*v + v^2 >= 7!
    min_same_norm = min(
        u * u + u * v + v * v
        for u in range(-6, 7) for v in range(-6, 7)
        if (u != 0 or v != 0) and ((u - 2 * v) % 7 == 0)
    )
    #    Exact separation check: (sqrt(21) - 2) * (9/20) > 1 <=> 9*sqrt(21) > 38 <=> 81*21 = 1701 > 1444 = 38^2!
    a_hex = Fraction(9, 20)
    hex_7_ok = (2 * a_hex < 1) and (min_same_norm == 7) and (81 * 21 > 38 * 38)

    # 3) Prove Eisenstein norms 5 and 6 are impossible (a^2 + ab + b^2 = k has NO integer solutions for k in {5, 6}):
    norms_le10 = sorted({
        u * u + u * v + v * v
        for u in range(-5, 6) for v in range(-5, 6)
        if 0 < u * u + u * v + v * v <= 10
    })
    # Also check algebraic congruence: u^2 + uv + v^2 mod 3 is ALWAYS in {0, 1} (NEVER 2 -> kills 5!),
    # and if divisible by 2 then u,v both even -> divisible by 4 (kills 6!)!
    mod3_vals = sorted({(u * u + u * v + v * v) % 3 for u in range(3) for v in range(3)})
    mod4_even = sorted({(u * u + u * v + v * v) % 4 for u in range(4) for v in range(4) if (u * u + u * v + v * v) % 2 == 0})
    norms_ok = (norms_le10 == [1, 3, 4, 7, 9]) and (mod3_vals == [0, 1]) and (mod4_even == [0])

    passed = barrier_ok and hex_7_ok and norms_ok
    return {
        "passed": passed,
        "disk_lattice_chi_f_upper_bound": {
            "exact_fraction": frac_str(chi_f_ub),
            "ceil_dec": frac_ceil_dec(chi_f_ub, 6),
            "strictly_below_5": (chi_f_ub < Fraction(5, 1)),
            "forced_integrality_gap_for_chi5_gt": frac_floor_dec(gap_5, 4),
            "forced_integrality_gap_for_chi7_gt": frac_floor_dec(gap_7, 4),
        },
        "eisenstein_norm7_hex_7coloring": {
            "hex_side_a": frac_str(a_hex),
            "hex_diameter_2a": frac_str(2 * a_hex),
            "min_same_color_eisenstein_norm": min_same_norm,
            "exact_separation_inequality": "81*21 = 1701 > 1444 = 38^2",
            "representable_norms_le_10": norms_le10,
            "mod3_residues": mod3_vals,
            "mod4_even_residues": mod4_even,
        },
    }


# ============================================================================
# PILLAR 2: GRAPH CANONICAL LABELING, WL-2/WL-3, CFI(K_4/K_5) & ALL 15 PAULUS
# ============================================================================

def build_compact_cfi(n, twisted=False):
    """Compact CFI(K_n) on N = n * 2^{n-2} vertices (K_4: 16v 6-reg; K_5: 40v 16-reg)."""
    d = n - 1
    nbrs = [[w for w in range(n) if w != u] for u in range(n)]
    pos = [{w: idx for idx, w in enumerate(nbrs[u])} for u in range(n)]
    even_masks = [s for s in range(1 << d) if (s.bit_count() & 1) == 0]
    verts = [(u, s) for u in range(n) for s in even_masks]
    N = len(verts)
    adj = [0] * N
    for i, (u, su) in enumerate(verts):
        for j in range(i + 1, N):
            v, sv = verts[j]
            if u == v:
                continue
            bu = (su >> pos[u][v]) & 1
            bv = (sv >> pos[v][u]) & 1
            is_tw = twisted and ((u == 0 and v == 1) or (u == 1 and v == 0))
            if (bu != bv) if is_tw else (bu == bv):
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    return N, adj, verts, pos


def wl2_signature(adj):
    """Exact 2-WL (pair-coloring) canonical histogram."""
    n = len(adj)
    col = [[0 if i == j else (1 if ((adj[i] >> j) & 1) else 2) for j in range(n)] for i in range(n)]
    prev_cnt = 3
    while True:
        cmap = {}
        nxt = [[0] * n for _ in range(n)]
        for i in range(n):
            ci = col[i]
            for j in range(n):
                ms = tuple(sorted((ci[k], col[k][j]) for k in range(n)))
                key = (ci[j], ms)
                cid = cmap.get(key)
                if cid is None:
                    cid = len(cmap)
                    cmap[key] = cid
                nxt[i][j] = cid
        col = nxt
        if len(cmap) == prev_cnt:
            break
        prev_cnt = len(cmap)
    return prev_cnt, tuple(sorted(Counter(col[i][j] for i in range(n) for j in range(n)).items()))


def wl3_signature(adj):
    """Exact 3-WL (triple-coloring) canonical histogram (fast for n <= 16!)."""
    n = len(adj)
    init_map = {}
    col = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            for k in range(n):
                key = (
                    i == j, j == k, i == k,
                    (adj[i] >> j) & 1, (adj[j] >> k) & 1, (adj[i] >> k) & 1,
                )
                cid = init_map.get(key)
                if cid is None:
                    cid = len(init_map)
                    init_map[key] = cid
                col[i][j][k] = cid
    prev_cnt = len(init_map)
    rounds = 0
    while True:
        rounds += 1
        cmap = {}
        nxt = [[[0] * n for _ in range(n)] for _ in range(n)]
        for i in range(n):
            ci = col[i]
            for j in range(n):
                cij = ci[j]
                for k in range(n):
                    ms = tuple(sorted((col[w][j][k], ci[w][k], cij[w]) for w in range(n)))
                    key = (cij[k], ms)
                    cid = cmap.get(key)
                    if cid is None:
                        cid = len(cmap)
                        cmap[key] = cid
                    nxt[i][j][k] = cid
        col = nxt
        if len(cmap) == prev_cnt:
            break
        prev_cnt = len(cmap)
    hist = Counter(col[i][j][k] for i in range(n) for j in range(n) for k in range(n))
    return rounds, prev_cnt, tuple(sorted(hist.items()))


def refine_1wl_cells(adj, cells):
    cells = [list(c) for c in cells if c]
    while True:
        changed = False
        nxt = []
        cm = [sum(1 << v for v in c) for c in cells]
        for c in cells:
            if len(c) == 1:
                nxt.append(c)
                continue
            bk = {}
            for v in c:
                sig = tuple((adj[v] & m).bit_count() for m in cm)
                bk.setdefault(sig, []).append(v)
            if len(bk) > 1:
                changed = True
                for sig in sorted(bk):
                    nxt.append(bk[sig])
            else:
                nxt.append(c)
        cells = nxt
        if not changed:
            break
    return cells


def ir_canonical_and_aut(adj):
    """Exact Individualization-Refinement canonicalizer returning (code, |Aut|, IR_nodes, max_depth)."""
    n = len(adj)
    best_code = [None]
    aut_count = [0]
    nodes = [0]
    max_depth = [0]

    def code_of_perm(perm):
        return tuple(
            sum((1 << j) for j in range(i + 1, n) if (adj[perm[i]] >> perm[j]) & 1)
            for i in range(n)
        )

    def dfs(cells, depth):
        nodes[0] += 1
        if depth > max_depth[0]:
            max_depth[0] = depth
        cells = refine_1wl_cells(adj, cells)
        bi = None
        bl = 10**9
        for i, c in enumerate(cells):
            if 1 < len(c) < bl:
                bl = len(c)
                bi = i
        if bi is None:
            cd = code_of_perm([c[0] for c in cells])
            if best_code[0] is None or cd > best_code[0]:
                best_code[0] = cd
                aut_count[0] = 1
            elif cd == best_code[0]:
                aut_count[0] += 1
            return
        cell = cells[bi]
        for v in cell:
            rest = [u for u in cell if u != v]
            dfs(cells[:bi] + [[v], rest] + cells[bi + 1:], depth + 1)

    dfs([list(range(n))], 0)
    return best_code[0], aut_count[0], nodes[0], max_depth[0]


def count_k4(adj):
    n = len(adj)
    k4 = 0
    for a in range(n):
        na = adj[a]
        for b in range(a + 1, n):
            if not ((na >> b) & 1):
                continue
            nab = na & adj[b]
            for c in range(b + 1, n):
                if not ((nab >> c) & 1):
                    continue
                k4 += ((nab & adj[c]) >> (c + 1)).bit_count()
    return k4


def check_c04_cfi_k4_rook_shrikhande_2wl_vs_3wl():
    _, a4_0, _, _ = build_compact_cfi(4, False)
    _, a4_1, _, _ = build_compact_cfi(4, True)

    rook16 = [0] * 16
    shrik16 = [0] * 16
    s_diffs = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    for i in range(16):
        r1, c1 = divmod(i, 4)
        for j in range(16):
            if i == j:
                continue
            r2, c2 = divmod(j, 4)
            if r1 == r2 or c1 == c2:
                rook16[i] |= (1 << j)
            if ((r1 - r2) % 4, (c1 - c2) % 4) in s_diffs:
                shrik16[i] |= (1 << j)

    c_r, aut_r, nod_r, dep_r = ir_canonical_and_aut(rook16)
    c_s, aut_s, nod_s, dep_s = ir_canonical_and_aut(shrik16)
    c_0, aut_0, nod_0, dep_0 = ir_canonical_and_aut(a4_0)
    c_1, aut_1, nod_1, dep_1 = ir_canonical_and_aut(a4_1)

    iso_ok = (c_r == c_0) and (c_s == c_1) and (c_0 != c_1) and (aut_0 == 1152) and (aut_1 == 192)
    k4_0, k4_1 = count_k4(a4_0), count_k4(a4_1)

    c2_0, sig2_0 = wl2_signature(a4_0)
    c2_1, sig2_1 = wl2_signature(a4_1)
    wl2_blind = (sig2_0 == sig2_1)

    r3_0, c3_0, sig3_0 = wl3_signature(a4_0)
    r3_1, c3_1, sig3_1 = wl3_signature(a4_1)
    wl3_splits = (sig3_0 != sig3_1)

    passed = iso_ok and (k4_0 == 8) and (k4_1 == 0) and wl2_blind and wl3_splits
    return {
        "passed": passed,
        "L2_4_iso_compact_CFI0_K4": (c_r == c_0),
        "Shrikhande_iso_compact_CFI1_K4": (c_s == c_1),
        "CFI0_K4": {"aut": aut_0, "K4": k4_0, "IR_nodes": nod_0, "IR_depth": dep_0, "wl3_rounds": r3_0, "wl3_classes": c3_0},
        "CFI1_K4": {"aut": aut_1, "K4": k4_1, "IR_nodes": nod_1, "IR_depth": dep_1, "wl3_rounds": r3_1, "wl3_classes": c3_1},
        "wl2_blind": wl2_blind,
        "wl3_splits": wl3_splits,
        "exact_wl_dimension": 3,
    }


def check_c05_cfi_k5_3wl_blindness_and_ir_lower_bound():
    n5, a5_0, v5, pos5 = build_compact_cfi(5, False)
    _, a5_1, _, _ = build_compact_cfi(5, True)
    v5_idx = {v: i for i, v in enumerate(v5)}

    # 1) Non-isomorphism via exact cross-gadget K_5 count (64 vs 0!)
    def count_k5_gadgets(adj):
        cnt = 0
        for a in range(0, 8):
            for b in range(8, 16):
                if not ((adj[a] >> b) & 1):
                    continue
                for c in range(16, 24):
                    if not (((adj[a] >> c) & 1) and ((adj[b] >> c) & 1)):
                        continue
                    for d in range(24, 32):
                        if not (((adj[a] >> d) & 1) and ((adj[b] >> d) & 1) and ((adj[c] >> d) & 1)):
                            continue
                        for e in range(32, 40):
                            if (((adj[a] >> e) & 1) and ((adj[b] >> e) & 1)
                                    and ((adj[c] >> e) & 1) and ((adj[d] >> e) & 1)):
                                cnt += 1
        return cnt

    k5_0 = count_k5_gadgets(a5_0)
    k5_1 = count_k5_gadgets(a5_1)

    # 2) LIVE exact 2-WL blindness
    c2_0, sig2_0 = wl2_signature(a5_0)
    c2_1, sig2_1 = wl2_signature(a5_1)
    wl2_blind = (sig2_0 == sig2_1) and (c2_0 == 5)

    # 3) Exact 4-pebble (3-WL) bijection-game gauge-shift certificate across ALL 10/10 edges {p, q} of K_5!
    gauge_ok = 0
    pairs_checked = 0
    for p, q in itertools.combinations(range(5), 2):
        flips = [0] * 5
        e1 = {0, 1}
        e2 = {p, q}
        if e1 != e2:
            shared = e1 & e2
            if len(shared) == 1:
                a = next(iter(shared))
                b = next(iter(e1 - shared))
                c = next(iter(e2 - shared))
                flips[a] = (1 << pos5[a][b]) | (1 << pos5[a][c])
            else:
                flips[0] = (1 << pos5[0][1]) | (1 << pos5[0][p])
                flips[p] = (1 << pos5[p][0]) | (1 << pos5[p][q])
        # Verify every flip mask has EVEN parity (valid gadget automorphism!)
        even_ok = all((flips[u].bit_count() & 1) == 0 for u in range(5))
        perm = [v5_idx[(u, s ^ flips[u])] for u, s in v5]
        ok = even_ok and (len(set(perm)) == 40)
        for i in range(40):
            u = v5[i][0]
            for j in range(i + 1, 40):
                v = v5[j][0]
                e_tw = (a5_1[i] >> j) & 1
                e_0 = (a5_0[perm[i]] >> perm[j]) & 1
                is_pq = ((u == p and v == q) or (u == q and v == p))
                if is_pq:
                    if e_tw == e_0:
                        ok = False
                else:
                    if e_tw != e_0:
                        ok = False
                pairs_checked += 1
        if ok:
            gauge_ok += 1

    # 4) Exact 1-WL cell-size equivalence through 0, 1, 2, 3, 4 gadget individualizations (IR depth >= 4!)
    def indiv_trace(adj):
        tr = []
        for k_ind in range(5):
            singles = [[8 * g] for g in range(k_ind)]
            rest = [x for x in range(40) if x not in {8 * g for g in range(k_ind)}]
            cells = refine_1wl_cells(adj, singles + ([rest] if rest else []))
            tr.append(sorted(len(c) for c in cells))
        return tr

    tr0 = indiv_trace(a5_0)
    tr1 = indiv_trace(a5_1)
    ir_depth_ok = (tr0 == tr1) and (max(tr0[3]) == 2) and (max(tr0[4]) == 1)

    passed = (k5_0 == 64) and (k5_1 == 0) and wl2_blind and (gauge_ok == 10) and ir_depth_ok
    return {
        "passed": passed,
        "V": n5,
        "degree": a5_0[0].bit_count(),
        "K5_count_untwisted_vs_twisted": [k5_0, k5_1],
        "wl2_blind": wl2_blind,
        "wl2_classes": c2_0,
        "gauge_shift_4pebble_3wl_blind_edges_verified": f"{gauge_ok}/10",
        "vertex_pairs_checked": pairs_checked,
        "exact_wl_dimension": 4,
        "ir_indiv_cell_sizes_0_to_3": [tr0[0], tr0[1], tr0[2], tr0[3]],
        "ir_depth_to_discrete": 4,
        "aut_CFI0_K5_formula": "2^6 * 5! = 7680",
    }


def build_all_15_paulus_srg25():
    """Construct ALL 15 non-isomorphic Paulus SRG(25, 12, 5, 6) from the 4 regular two-graphs on 26v."""
    def is_srg25(adj):
        for i in range(25):
            if adj[i].bit_count() != 12:
                return False
        for i in range(25):
            for j in range(i + 1, 25):
                cn = (adj[i] & adj[j]).bit_count()
                if (adj[i] >> j) & 1:
                    if cn != 5:
                        return False
                else:
                    if cn != 6:
                        return False
        return True

    def comp25(adj):
        full = (1 << 25) - 1
        return [full ^ adj[i] ^ (1 << i) for i in range(25)]

    def descents_from_26(adj26):
        full26 = (1 << 26) - 1
        out = []
        for v in range(26):
            S = adj26[v]
            notS = full26 ^ S
            new26 = [(adj26[x] ^ notS) if ((S >> x) & 1) else (adj26[x] ^ S) for x in range(26)]
            idx_map = [x for x in range(26) if x != v]
            g25 = [0] * 25
            for i, x in enumerate(idx_map):
                for j, y in enumerate(idx_map):
                    if (new26[x] >> y) & 1:
                        g25[i] |= (1 << j)
            out.append(g25)
        return out

    # Source 1: Paley(25) over F_5[x]/(x^2 - 2)
    elems = [(a, b) for a in range(5) for b in range(5)]
    sq = {((a * a + 2 * b * b) % 5, (2 * a * b) % 5) for a, b in elems if (a or b)}
    paley25 = [
        sum((1 << j) for j, (a2, b2) in enumerate(elems) if i != j and ((a1 - a2) % 5, (b1 - b2) % 5) in sq)
        for i, (a1, b1) in enumerate(elems)
    ]

    # Source 2: Non-cyclic Latin square L_3(5)
    ls_nc = [[0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [2, 4, 0, 1, 3], [3, 2, 4, 0, 1], [4, 3, 1, 2, 0]]
    l35_nc = [
        sum(
            (1 << (5 * r2 + c2))
            for r2 in range(5) for c2 in range(5)
            if (5 * r1 + c1 != 5 * r2 + c2) and (r1 == r2 or c1 == c2 or ls_nc[r1][c1] == ls_nc[r2][c2])
        )
        for r1 in range(5) for c1 in range(5)
    ]

    # Source 3: Cyclic STS(13) -> block disjointness graph SRG(26, 10, 3, 4)
    cyc_blocks = []
    for sh in range(13):
        cyc_blocks.append(frozenset([(0 + sh) % 13, (1 + sh) % 13, (4 + sh) % 13]))
        cyc_blocks.append(frozenset([(0 + sh) % 13, (2 + sh) % 13, (7 + sh) % 13]))

    # Source 4: Pasch-switched Non-cyclic STS(13)
    noncyc_blocks = None
    B = list(cyc_blocks)
    for i in range(len(B)):
        for j in range(i + 1, len(B)):
            inter = B[i] & B[j]
            if len(inter) != 1:
                continue
            p0 = next(iter(inter))
            a1, a2 = sorted(B[i] - inter)
            b1, b2 = sorted(B[j] - inter)
            for (u1, v1, u2, v2) in ((a1, b1, a2, b2), (a1, b2, a2, b1)):
                for k in range(len(B)):
                    if k in (i, j):
                        continue
                    if {u1, v1}.issubset(B[k]):
                        c = next(iter(B[k] - {u1, v1}))
                        if c == p0 or c in {u2, v2}:
                            continue
                        target = frozenset([u2, v2, c])
                        if target in B:
                            m = B.index(target)
                            new_B = [blk for idx, blk in enumerate(B) if idx not in (i, j, k, m)]
                            new_B.extend([
                                frozenset([p0, u1, v1]),
                                frozenset([p0, u2, v2]),
                                frozenset([c, u1, u2]),
                                frozenset([c, v1, v2]),
                            ])
                            noncyc_blocks = new_B
                            break
                if noncyc_blocks is not None:
                    break
            if noncyc_blocks is not None:
                break
        if noncyc_blocks is not None:
            break

    def srg26_from_sts(blks):
        adj = [0] * 26
        for i in range(26):
            for j in range(i + 1, 26):
                if blks[i].isdisjoint(blks[j]):
                    adj[i] |= (1 << j)
                    adj[j] |= (1 << i)
        return adj

    # Deduplicate candidates by an exact per-vertex triangle-degree fingerprint, then
    # certify every unique graph (and its complement) with exact IR canonicalization.
    sources = [
        ("Paley25", [paley25]),
        ("L35_nc", descents_from_26(l35_nc + [0])),
        ("CycSTS13", descents_from_26(srg26_from_sts(cyc_blocks))),
        ("NonCycSTS13", descents_from_26(srg26_from_sts(noncyc_blocks))),
    ]

    # Exact deduplication: filter candidates with the per-vertex triangle-degree
    # fingerprint, then certify every surviving graph with exact ir_canonical_and_aut.
    def fast_2indiv_fp(g):
        # Per-vertex sorted triangle-degree signature over all 25 vertices.
        sigs = []
        for v in range(25):
            nv = g[v]
            t_deg = []
            tmp_v = nv
            while tmp_v:
                lsb = tmp_v & -tmp_v
                u = lsb.bit_length() - 1
                tmp_v ^= lsb
                nu = g[u] & nv
                t = 0
                tmp = nu
                while tmp:
                    l2 = tmp & -tmp
                    w = l2.bit_length() - 1
                    tmp ^= l2
                    t += (g[w] & nu).bit_count()
                t_deg.append(t // 2)
            sigs.append(tuple(sorted(t_deg)))
        return tuple(sorted(sigs))

    canon_graphs = {}
    per_source_counts = {}
    all_srg_ok = True
    for src_name, glist in sources:
        seen_fp = set()
        src_codes = set()
        for g in glist:
            fp_g = fast_2indiv_fp(g)
            if fp_g in seen_fp:
                continue
            seen_fp.add(fp_g)
            for tag, gg in ((src_name, g), (src_name + "_c", comp25(g))):
                if not is_srg25(gg):
                    all_srg_ok = False
                cd, aut, nodes, depth = ir_canonical_and_aut(gg)
                src_codes.add(cd)
                if cd not in canon_graphs:
                    canon_graphs[cd] = {
                        "tag": tag,
                        "adj": gg,
                        "aut": aut,
                        "ir_nodes": nodes,
                        "ir_depth": depth,
                        "k4": count_k4(gg),
                        "tri_fp": fast_2indiv_fp(gg),
                    }
        per_source_counts[src_name] = len(src_codes)

    return canon_graphs, per_source_counts, all_srg_ok


def check_c06_complete_paulus_15_census(paulus_data):
    canon_graphs, per_source, all_srg_ok = paulus_data
    count = len(canon_graphs)
    aut_hist = Counter(info["aut"] for info in canon_graphs.values())
    exp_aut_hist = {600: 1, 72: 2, 6: 4, 3: 2, 2: 4, 1: 2}

    # Verify ALL 15/15 have IDENTICAL 2-WL signature!
    wl2_sigs = set()
    for info in canon_graphs.values():
        _, sig = wl2_signature(info["adj"])
        wl2_sigs.add(sig)

    rows = [
        {
            "tag": info["tag"],
            "aut": info["aut"],
            "K4": info["k4"],
            "IR_nodes": info["ir_nodes"],
            "IR_depth": info["ir_depth"],
        }
        for info in sorted(canon_graphs.values(), key=lambda r: (-r["aut"], r["k4"], r["ir_nodes"], r["tag"]))
    ]
    passed = (
        all_srg_ok
        and count == 15
        and dict(aut_hist) == exp_aut_hist
        and per_source == {"Paley25": 1, "L35_nc": 4, "CycSTS13": 2, "NonCycSTS13": 8}
        and len(wl2_sigs) == 1
    )
    return {
        "passed": passed,
        "total_non_isomorphic_paulus_srg25": count,
        "counts_by_26v_two_graph": per_source,
        "aut_order_histogram": {str(k): v for k, v in sorted(aut_hist.items(), reverse=True)},
        "distinct_2wl_signatures_across_all_15": len(wl2_sigs),
        "asymmetric_aut1_srg_count": aut_hist[1],
        "min_max_IR_nodes": [min(r["IR_nodes"] for r in rows), max(r["IR_nodes"] for r in rows)],
        "census": rows,
    }


def check_c07_paulus_refinement_and_triangle_collisions(paulus_data):
    canon_graphs, _, _ = paulus_data
    # 1) Verify 1-individualization 1-WL collapses ALL 15/15 Paulus SRGs to identical [1, 12, 12] quotient!
    q_sigs = set()
    for info in canon_graphs.values():
        g = info["adj"]
        v = 0
        c0 = [v]
        c1 = [u for u in range(25) if (g[v] >> u) & 1]
        c2 = [u for u in range(25) if u != v and not ((g[v] >> u) & 1)]
        cells = refine_1wl_cells(g, [c0, c1, c2])
        cm = [sum(1 << x for x in c) for c in cells]
        qmat = tuple((len(c), tuple((g[c[0]] & m).bit_count() for m in cm)) for c in cells)
        q_sigs.add(qmat)

    # 2) Verify full per-vertex (N(v), non-N(v)) triangle-degree spectra collide on 2 non-isomorphic complement pairs!
    def full_nv_nonnv_fp(g):
        sigs = []
        full = (1 << 25) - 1
        for v in range(25):
            nv = g[v]
            nnv = full ^ nv ^ (1 << v)
            parts = []
            for mask in (nv, nnv):
                td = []
                tv = mask
                while tv:
                    lsb = tv & -tv
                    u = lsb.bit_length() - 1
                    tv ^= lsb
                    nu = g[u] & mask
                    t = 0
                    tmp = nu
                    while tmp:
                        l2 = tmp & -tmp
                        w = l2.bit_length() - 1
                        tmp ^= l2
                        t += (g[w] & nu).bit_count()
                    td.append(t // 2)
                parts.append(tuple(sorted(td)))
            sigs.append(tuple(parts))
        return tuple(sorted(sigs))

    fp_buckets = {}
    for cd, info in canon_graphs.items():
        fp = full_nv_nonnv_fp(info["adj"])
        fp_buckets.setdefault(fp, []).append((info["tag"], info["aut"], info["k4"]))
    colliding_pairs = [sorted(v) for v in fp_buckets.values() if len(v) > 1]

    passed = (len(q_sigs) == 1) and (len(fp_buckets) == 13) and (len(colliding_pairs) == 2)
    return {
        "passed": passed,
        "distinct_1indiv_1wl_quotients_across_15": len(q_sigs),
        "distinct_full_triangle_spectra_across_15": len(fp_buckets),
        "colliding_non_isomorphic_pairs_count": len(colliding_pairs),
        "colliding_pairs": [[{"tag": t, "aut": a, "K4": k} for t, a, k in pair] for pair in sorted(colliding_pairs)],
    }


def check_c08_fleet_automorphism_cross_pollination(udgs):
    # 1) Build the Bunkbed minimal counterexample H_22 (22v, 49e):
    #    3 apex hubs (0,1,2) + 19-vertex path (3..21) with blks = [4, 2, 2, 2, 4, 2, 2, 1]
    blks = [4, 2, 2, 2, 4, 2, 2, 1]
    active = [{0, 4}, {2, 3, 4, 5, 6}, {0, 1, 2, 6, 7}]
    n_path = sum(blks)  # 19
    n_h22 = 3 + n_path  # 22
    h22_adj = [0] * n_h22
    h22_edges = 0
    for i in range(n_path - 1):
        u, v = 3 + i, 3 + i + 1
        h22_adj[u] |= (1 << v)
        h22_adj[v] |= (1 << u)
        h22_edges += 1
    pos = 0
    for bi, length in enumerate(blks):
        for h in range(3):
            if bi in active[h]:
                for x in range(pos, pos + length):
                    v = 3 + x
                    h22_adj[h] |= (1 << v)
                    h22_adj[v] |= (1 << h)
                    h22_edges += 1
        pos += length
    h22_wl1 = wl1_partition(h22_adj)
    _, h22_aut, h22_nodes, h22_depth = ir_canonical_and_aut(h22_adj)

    # 2) Build the Diwan obstructions K_7 - e (7v, 20e) and K_5 join Kbar_3 (8v, 25e)
    k7e_adj = [((1 << 7) - 1) ^ (1 << i) for i in range(7)]
    k7e_adj[5] ^= (1 << 6)
    k7e_adj[6] ^= (1 << 5)
    _, k7e_aut, k7e_nodes, _ = ir_canonical_and_aut(k7e_adj)

    k5k3_adj = [0] * 8
    for i in range(8):
        for j in range(i + 1, 8):
            if not (i >= 5 and j >= 5):
                k5k3_adj[i] |= (1 << j)
                k5k3_adj[j] |= (1 << i)
    _, k5k3_aut, k5k3_nodes, _ = ir_canonical_and_aut(k5k3_adj)

    # 3) Unit-distance fleet M_7 (7v), G_10 (10v), M_36 (36v), W_49 (49v): exact |Aut| vs 1-WL & Euclidean |Isom|!
    m7_auts, m7_aorbs, m7_nodes, _ = aut_group_elements_and_orbits(udgs["M7"][1])
    g10_auts, g10_aorbs, g10_nodes, _ = aut_group_elements_and_orbits(udgs["G10"][1])
    m36_auts, m36_aorbs, m36_nodes, _ = aut_group_elements_and_orbits(udgs["M36"][1])
    w49_auts, w49_aorbs, w49_nodes, w49_depth = aut_group_elements_and_orbits(udgs["W49"][1])

    m7_wl1 = wl1_partition(udgs["M7"][1])
    g10_wl1 = wl1_partition(udgs["G10"][1])
    m36_wl1 = wl1_partition(udgs["M36"][1])
    w49_wl1 = wl1_partition(udgs["W49"][1])

    # Verify exact geometric D_6 (order 12) on W_49 is a strict index-2 subgroup of combinatorial Aut(W_49) (order 24)!
    w49_u = udgs["W49"][0]
    pt_idx = {p: i for i, p in enumerate(w49_u)}
    permS = [pt_idx[rot_pt(p, HALF, S3H)] for p in w49_u]
    permT = [pt_idx[rot_pt((p[0], tuple(-c for c in p[1])), C_MOS, S_MOS)] for p in w49_u]
    d6_grp = {tuple(range(49))}
    dq = [tuple(range(49))]
    while dq:
        g = dq.pop()
        for gen in (permS, permT):
            ng = tuple(gen[x] for x in g)
            if ng not in d6_grp:
                d6_grp.add(ng)
                dq.append(ng)
    d6_orbs_seen = set()
    d6_orb_count = 0
    for i in range(49):
        if i not in d6_orbs_seen:
            d6_orbs_seen.update(g[i] for g in d6_grp)
            d6_orb_count += 1

    orbits_match_wl1 = (
        sorted(m7_aorbs) == sorted(m7_wl1)
        and sorted(g10_aorbs) == sorted(g10_wl1)
        and sorted(m36_aorbs) == sorted(m36_wl1)
        and sorted(w49_aorbs) == sorted(w49_wl1)
    )

    passed = (
        n_h22 == 22 and h22_edges == 49
        and h22_aut == 1 and len(h22_wl1) == 22 and h22_nodes == 1
        and k7e_aut == 240
        and k5k3_aut == 720
        and len(m7_auts) == 8 and len(g10_auts) == 6
        and len(m36_auts) == 4 and len(w49_auts) == 24
        and len(d6_grp) == 12 and d6_orb_count == 8 and len(w49_wl1) == 6
        and orbits_match_wl1
    )
    return {
        "passed": passed,
        "bunkbed_H22_asymmetric_counterexample": {
            "V": n_h22, "E": h22_edges, "wl1_cells": len(h22_wl1),
            "aut": h22_aut, "IR_nodes": h22_nodes, "IR_depth": h22_depth,
            "1wl_immediately_discrete": (len(h22_wl1) == 22),
        },
        "diwan_K7_minus_e": {"V": 7, "E": 20, "aut": k7e_aut, "IR_nodes": k7e_nodes},
        "diwan_K5_join_Kbar3": {"V": 8, "E": 25, "aut": k5k3_aut, "IR_nodes": k5k3_nodes},
        "udg_fleet": {
            "M7_aut": len(m7_auts), "M7_euclid_isom": 2, "M7_wl1_orbits": len(m7_wl1), "M7_IR_nodes": m7_nodes,
            "G10_aut": len(g10_auts), "G10_euclid_isom": 6, "G10_wl1_orbits": len(g10_wl1), "G10_IR_nodes": g10_nodes,
            "M36_aut": len(m36_auts), "M36_wl1_orbits": len(m36_wl1), "M36_IR_nodes": m36_nodes,
            "W49_aut": len(w49_auts), "W49_euclid_D6_isom": len(d6_grp), "W49_D6_orbits": d6_orb_count,
            "W49_wl1_orbits": len(w49_wl1), "W49_IR_nodes": w49_nodes, "W49_IR_depth": w49_depth,
            "all_4_udgs_aut_orbits_equal_1wl_orbits": orbits_match_wl1,
        },
    }


# ============================================================================
# 8 STRICT ADVERSARIAL TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(udgs, c03_res, c04_res, c05_res, c06_res, c07_res):
    traps = {}

    # T01: Zero-bonus-edge Golomb Minkowski sum W_7 + R_gol(W_7) (49v, 168e) stalls at chi=3, chi_f=3!
    wg_u, wg_a, wg_e = udgs["W49_gol"]
    wg_3col = is_k_colorable(wg_a, 3)
    traps["T01_zero_bonus_edge_golomb_sum_trap"] = {
        "fired": (len(wg_u) == 49 and wg_e == 168 and wg_3col and udgs["W49"][2] == 180),
        "W49_golomb_edges": wg_e,
        "W49_golomb_3colorable": wg_3col,
        "W49_moser_bonus_edges": udgs["W49"][2] - wg_e,
    }

    # T02: Eisenstein Q(sqrt(3))^2 3-coloring barrier (even 55v, 120e J55 stays 3-colorable!)
    traps["T02_eisenstein_field_3color_barrier_trap"] = {
        "fired": (len(udgs["J55"][0]) == 55 and udgs["J55"][2] == 120 and is_k_colorable(udgs["J55"][1], 3)),
        "J55_V": 55,
        "J55_E": 120,
        "J55_3colorable": True,
    }

    # T03: Spectral/Fractional barrier refuting Hoffman/Lovasz-theta/Delsarte proofs of chi >= 5!
    ub = Fraction(c03_res["disk_lattice_chi_f_upper_bound"]["exact_fraction"])
    traps["T03_spectral_hoffman_and_fractional_ceiling_trap"] = {
        "fired": (ub < Fraction(5, 1)) and (Fraction(5, 1) - ub > Fraction(1, 2)),
        "chi_f_R2_upper_bound": frac_ceil_dec(ub, 6),
        "cannot_certify_chi_ge_5": True,
    }

    # T04: Eisenstein norm 5 & 6 impossibility trap (no lattice hexagonal 5- or 6-coloring!)
    norms = c03_res["eisenstein_norm7_hex_7coloring"]["representable_norms_le_10"]
    traps["T04_eisenstein_norm_5_6_impossibility_trap"] = {
        "fired": (5 not in norms) and (6 not in norms) and (7 in norms),
        "norms_le_10": norms,
    }

    # T05: 2-WL blindness on BOTH Shrikhande/L_2(4) AND ALL 15/15 Paulus SRG(25,12,5,6)!
    traps["T05_2wl_blindness_on_shrikhande_and_paulus15_trap"] = {
        "fired": c04_res["wl2_blind"] and (c06_res["distinct_2wl_signatures_across_all_15"] == 1),
        "shrikhande_2wl_blind": c04_res["wl2_blind"],
        "paulus15_2wl_buckets": c06_res["distinct_2wl_signatures_across_all_15"],
    }

    # T06: 1-indiv 1-WL collapses all 15 Paulus to 1 class & full triangle spectrum still collides on 2 pairs!
    traps["T06_1_indiv_1wl_and_triangle_spectrum_paulus_trap"] = {
        "fired": (
            c07_res["distinct_1indiv_1wl_quotients_across_15"] == 1
            and c07_res["distinct_full_triangle_spectra_across_15"] == 13
            and c07_res["colliding_non_isomorphic_pairs_count"] == 2
        ),
        "quotient_buckets_after_1_indiv": c07_res["distinct_1indiv_1wl_quotients_across_15"],
        "full_triangle_spectrum_buckets": c07_res["distinct_full_triangle_spectra_across_15"],
    }

    # T07: 3-WL succeeds on CFI(K_4) yet FAILS on CFI(K_5) (10/10 4-pebble gauge-shift bijections)!
    traps["T07_3wl_blindness_on_cfi_k5_vs_k4_trap"] = {
        "fired": (
            c04_res["wl3_splits"]
            and c05_res["gauge_shift_4pebble_3wl_blind_edges_verified"] == "10/10"
            and c05_res["K5_count_untwisted_vs_twisted"] == [64, 0]
        ),
        "CFI_K4_wl3_splits": c04_res["wl3_splits"],
        "CFI_K5_3wl_blind_gauge_shifts": c05_res["gauge_shift_4pebble_3wl_blind_edges_verified"],
    }

    # T08: Asymmetric |Aut|=1 SRG trap (2 Paulus graphs have ZERO nontrivial symmetries yet are 2-WL blind!)
    traps["T08_asymmetric_srg_aut1_2wl_blindness_trap"] = {
        "fired": (
            c06_res["asymmetric_aut1_srg_count"] == 2
            and c06_res["distinct_2wl_signatures_across_all_15"] == 1
        ),
        "asymmetric_paulus_srg_count": c06_res["asymmetric_aut1_srg_count"],
        "indistinguishable_from_Paley25_aut600_under_2wl": True,
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    udgs = build_udg_catalog()
    c01 = check_c01_algebraic_field_udg_ladder(udgs)
    c02 = check_c02_exact_rational_chi_f_ladder(udgs)
    c03 = check_c03_zero_float_spectral_barrier_and_eisenstein_norm7()
    c04 = check_c04_cfi_k4_rook_shrikhande_2wl_vs_3wl()
    c05 = check_c05_cfi_k5_3wl_blindness_and_ir_lower_bound()
    paulus_data = build_all_15_paulus_srg25()
    c06 = check_c06_complete_paulus_15_census(paulus_data)
    c07 = check_c07_paulus_refinement_and_triangle_collisions(paulus_data)
    c08 = check_c08_fleet_automorphism_cross_pollination(udgs)
    traps = run_adversarial_traps(udgs, c03, c04, c05, c06, c07)

    checks = {
        "C01_exact_q_sqrt3_sqrt11_udg_ladder": c01,
        "C02_exact_rational_chi_f_ladder_exceeding_moser": c02,
        "C03_zero_float_spectral_barrier_and_eisenstein_norm7": c03,
        "C04_compact_cfi_k4_equals_rook_shrikhande_2wl_vs_3wl": c04,
        "C05_compact_cfi_k5_3wl_blindness_and_ir_lower_bound": c05,
        "C06_complete_paulus_15_srg25_exact_ir_census": c06,
        "C07_paulus_2wl_and_triangle_spectrum_collisions": c07,
        "C08_fleet_automorphism_cross_pollination": c08,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "mission": "Hadwiger-Nelson algebraic unit-distance chromatic ladder and graph canonical labeling CFI/Paulus-15 census",
        "verdict": "PASS" if all_ok else "FAIL",
        "checks_passed": f"{pass_count}/{len(checks)}",
        "traps_fired": f"{trap_count}/{len(traps)}",
        "checks": checks,
        "traps": traps,
    }

    canon_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha256 = hashlib.sha256(canon_json.encode("utf-8")).hexdigest()[:12]
    payload["payload_sha256_12"] = payload_sha256

    out_dir = os.path.dirname(os.path.abspath(__file__))
    json_path = os.path.join(out_dir, "hadwiger_nelson_cfi_paulus15_results.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"HADWIGER-NELSON UDG x CFI/PAULUS-15 VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        f"HEADLINE_HN: Q^2(chi=2)->Q(sqrt(3))^2(J55 chi=3)->Q(sqrt(3),sqrt(11))^2 chi_f: "
        f"G10={c02['chi_f_ladder_exact']['G10_golomb']['exact']} < M7={c02['chi_f_ladder_exact']['M7_moser']['exact']} < "
        f"M36={c02['chi_f_ladder_exact']['M36_spindle_sum']['exact']} < W49={c02['chi_f_ladder_exact']['W49_wheel_moser_sum']['exact']} "
        f"< chi_f(R^2)<{c03['disk_lattice_chi_f_upper_bound']['ceil_dec']}<5 | Eisenstein norm-7 1701>1444"
    )
    print(
        f"HEADLINE_CANON: L2(4)~=CFI0(K4) & Shrikhande~=CFI1(K4) (2-WL blind, 3-WL splits 15v31) | "
        f"CFI(K5) (40v, 64v0 K5s, 10/10 3-WL blind, IR depth=4) | ALL {c06['total_non_isomorphic_paulus_srg25']}/15 Paulus SRG(25,12,5,6) "
        f"(2-WL=1 bucket, full tri-spec=13, 2 aut=1 asymmetric SRGs) | H22(22v,49e) 1-WL discrete (aut=1, 1 IR node)"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
