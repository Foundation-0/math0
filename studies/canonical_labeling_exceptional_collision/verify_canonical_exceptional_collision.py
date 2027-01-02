#!/usr/bin/env python3
"""Pure-stdlib exact int/Fraction verifier for the Cross-Study Adversarial Tomography:
  - Public Graph-Canonical-Labeling manuscript (Ch. 3 BFS flag-group, Ch. 24 refinement
    threshold t(G), Ch. 27 3-WL core, & SRG/CFI complexity ceilings)
  - Public Exceptional-Cases-in-Geometry-and-Representation-Theory preprint series
    (Paper 07 Fake Projective Planes, Paper 08 E_7 Serre Conj. II + Schlafli/Chang
    Seidel two-graph bridge, Paper 09 Global Langlands / Exceptional Deligne-Simpson)
  - Non-Abelian Association-Scheme & Cayley Twins (D_4 vs Q_8)

Checks: C1..C6 + 6 strict adversarial traps T1..T6.
Zero floats, zero bare asserts, AST 0/0/0/0, 3-mode byte-identical output.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json


# ============================================================================
# SHARED EXACT GRAPH, 2-WL, CH. 24 t(G), & CANONICAL LABELING UTILITIES
# ============================================================================

def srg_params(adj):
    """Verify exact Bose-Mesner identity A^2 = k*I + lam*A + mu*(J - I - A)."""
    n = len(adj)
    degs = {sum(row) for row in adj}
    if len(degs) != 1:
        return None
    k = next(iter(degs))
    lams = set()
    mus = set()
    for i in range(n):
        if adj[i][i] != 0:
            return None
        for j in range(i + 1, n):
            if adj[i][j] != adj[j][i]:
                return None
            common = sum(adj[i][t] & adj[j][t] for t in range(n))
            if adj[i][j]:
                lams.add(common)
            else:
                mus.add(common)
    if len(lams) == 1 and len(mus) == 1:
        return (n, k, next(iter(lams)), next(iter(mus)))
    return None


def wl2_signature(adj, directed=False):
    """Canonical 2-WL (Weisfeiler-Leman on ordered pairs) color-multiset fingerprint."""
    n = len(adj)
    if directed:
        col = [[(i == j, adj[i][j], adj[j][i]) for j in range(n)] for i in range(n)]
    else:
        col = [[0 if i == j else (1 if adj[i][j] else 2) for j in range(n)] for i in range(n)]
    while True:
        keys = [
            [(col[i][j], tuple(sorted((col[i][k], col[k][j]) for k in range(n)))) for j in range(n)]
            for i in range(n)
        ]
        uniq = sorted({keys[i][j] for i in range(n) for j in range(n)})
        mp = {k: idx for idx, k in enumerate(uniq)}
        new_col = [[mp[keys[i][j]] for j in range(n)] for i in range(n)]
        if new_col == col:
            break
        col = new_col
    return tuple(sorted(Counter(col[i][j] for i in range(n) for j in range(n)).items()))


def clique4_count(adj):
    n = len(adj)
    nbrs = [[j for j in range(n) if adj[i][j]] for i in range(n)]
    cnt = 0
    for i in range(n):
        ni = [j for j in nbrs[i] if j > i]
        for idx, j in enumerate(ni):
            nij = [k for k in ni[idx + 1:] if adj[j][k]]
            for idx2, k in enumerate(nij):
                for l in nij[idx2 + 1:]:
                    if adj[k][l]:
                        cnt += 1
    return cnt


def clique5_count(adj):
    n = len(adj)
    nbrs = [[j for j in range(n) if adj[i][j]] for i in range(n)]
    cnt = 0
    for i in range(n):
        ni = [j for j in nbrs[i] if j > i]
        for a in range(len(ni)):
            u = ni[a]
            nu = [v for v in ni[a + 1:] if adj[u][v]]
            for b in range(len(nu)):
                v = nu[b]
                nv = [w for w in nu[b + 1:] if adj[v][w]]
                for c in range(len(nv)):
                    w = nv[c]
                    for x in nv[c + 1:]:
                        if adj[w][x]:
                            cnt += 1
    return cnt


def per_vertex_nbr_triangles(adj):
    """Exact multiset of triangle counts inside each vertex's open neighborhood N(v)."""
    n = len(adj)
    res = Counter()
    for v in range(n):
        nv = [u for u in range(n) if adj[v][u]]
        tc = 0
        m = len(nv)
        for a in range(m):
            va = nv[a]
            for b in range(a + 1, m):
                vb = nv[b]
                if adj[va][vb]:
                    for c in range(b + 1, m):
                        vc = nv[c]
                        if adj[va][vc] and adj[vb][vc]:
                            tc += 1
        res[tc] += 1
    return dict(sorted(res.items()))


def ch24_b_and_t(adj, roots_to_check=None):
    """Exact implementation of Chapter 24 Definition 24.1 (b(G)) & Definition 24.4/24.10 (t(G))."""
    n = len(adj)
    nbrs = [[j for j in range(n) if adj[i][j]] for i in range(n)]

    # 1. Global 1-WL stable partition P
    part = [0] * n
    while True:
        k = max(part) + 1
        sigs = []
        for v in range(n):
            cnts = [0] * k
            for u in nbrs[v]:
                cnts[part[u]] += 1
            sigs.append((part[v], tuple(cnts)))
        uniq = sorted(set(sigs))
        mp = {s: i for i, s in enumerate(uniq)}
        npart = [mp[s] for s in sigs]
        if npart == part:
            break
        part = npart

    classes = {}
    for v, c in enumerate(part):
        classes.setdefault(c, []).append(v)
    c_ids = sorted(classes)
    b_val = 0
    toggle = {}
    for ca in c_ids:
        rep = classes[ca][0]
        for cb in c_ids:
            m_ab = len(classes[cb]) - (1 if ca == cb else 0)
            d_ab = sum(1 for u in classes[cb] if adj[rep][u])
            b_val = max(b_val, min(d_ab, m_ab - d_ab))
            toggle[(ca, cb)] = (2 * d_ab > m_ab)

    # Toggled graph F (Definition 24.1)
    f_adj = [[0] * n for _ in range(n)]
    for i in range(n):
        ci = part[i]
        for j in range(n):
            if i != j:
                f_adj[i][j] = adj[i][j] ^ (1 if toggle[(ci, part[j])] else 0)
    f_nbrs = [[j for j in range(n) if f_adj[i][j]] for i in range(n)]

    # 2. For each root r, binary/linear search least t making 1-WL + split(<=t) discrete on F
    def succeeds(r, t):
        p = [part[v] * 2 + (0 if v == r else 1) for v in range(n)]
        # normalize ids
        uniq0 = sorted(set(p))
        mp0 = {c: i for i, c in enumerate(uniq0)}
        p = [mp0[c] for c in p]
        while True:
            while True:
                k = max(p) + 1
                sigs = []
                for v in range(n):
                    cnts = [0] * k
                    for u in f_nbrs[v]:
                        cnts[p[u]] += 1
                    sigs.append((p[v], tuple(cnts)))
                uniq = sorted(set(sigs))
                mp = {s: i for i, s in enumerate(uniq)}
                np = [mp[s] for s in sigs]
                if np == p:
                    break
                p = np
            if max(p) + 1 == n:
                return True
            counts = Counter(p)
            if not any(2 <= counts[c] <= t for c in counts):
                return False
            out = [0] * n
            cur = 0
            for c in sorted(counts):
                mem = [v for v in range(n) if p[v] == c]
                if len(mem) <= t:
                    for v in mem:
                        out[v] = cur
                        cur += 1
                else:
                    for v in mem:
                        out[v] = cur
                    cur += 1
            p = out

    root_list = range(n) if roots_to_check is None else roots_to_check
    best_t = n
    for r in root_list:
        for t in range(best_t + 1):
            if succeeds(r, t):
                best_t = t
                break
    return b_val, best_t


def seidel_switch(adj, s_verts):
    n = len(adj)
    s_set = set(s_verts)
    return [
        [adj[i][j] ^ 1 if (i != j and ((i in s_set) != (j in s_set))) else adj[i][j] for j in range(n)]
        for i in range(n)
    ]


def seidel_poly_check_28(adj):
    """Verify exact Seidel matrix identity S^2 + 6*S - 27*I == 0 on srg(28, 12, 6, 4)."""
    n = len(adj)
    s_mat = [[0 if i == j else (1 - 2 * adj[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            sq = sum(s_mat[i][k] * s_mat[k][j] for k in range(n))
            rhs = (27 if i == j else 0) - 6 * s_mat[i][j]
            if sq != rhs:
                return False
    return True


def relabel_graph(adj, perm):
    """Return G^perm where vertex u moves to perm[u]."""
    n = len(adj)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        pi = perm[i]
        for j in range(n):
            if adj[i][j]:
                out[pi][perm[j]] = 1
    return out


# ============================================================================
# C1: SRG 2-WL BLINDNESS & CH. 24 REFINEMENT CEILING t(G) = Delta(G)
# ============================================================================

def build_srg_zoo():
    # 1. L_2(4) vs Shrikhande: srg(16, 6, 2, 2)
    l24 = [[1 if (i != j and (i // 4 == j // 4 or i % 4 == j % 4)) else 0 for j in range(16)] for i in range(16)]
    shr_gens = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    shr = [
        [1 if ((i // 4 - j // 4) % 4, (i % 4 - j % 4) % 4) in shr_gens else 0 for j in range(16)]
        for i in range(16)
    ]

    # 2. T(8) vs 3 Chang graphs: srg(28, 12, 6, 4)
    pairs8 = [(i, j) for i in range(8) for j in range(i + 1, 8)]
    pidx = {p: i for i, p in enumerate(pairs8)}
    t8 = [
        [1 if (i != j and len({pairs8[i][0], pairs8[i][1]} & {pairs8[j][0], pairs8[j][1]}) == 1) else 0 for j in range(28)]
        for i in range(28)
    ]
    ch1 = seidel_switch(t8, [pidx[(0, 1)], pidx[(2, 3)], pidx[(4, 5)], pidx[(6, 7)]])
    ch2 = seidel_switch(t8, [pidx[tuple(sorted((i, (i + 1) % 8)))] for i in range(8)])
    ch3 = seidel_switch(
        t8,
        [pidx[(0, 1)], pidx[(1, 2)], pidx[(0, 2)], pidx[(3, 4)], pidx[(4, 5)], pidx[(5, 6)], pidx[(6, 7)], pidx[(3, 7)]],
    )

    # 3. Paley(25) vs Cyclic L_3(5) (isomorphic!) vs Non-cyclic L_3(5) (non-isomorphic!): srg(25, 12, 5, 6)
    elems25 = [(a, b) for a in range(5) for b in range(5)]

    def mul25(x, y):
        return ((x[0] * y[0] + 2 * x[1] * y[1]) % 5, (x[0] * y[1] + x[1] * y[0]) % 5)

    sq25 = {mul25(x, x) for x in elems25 if x != (0, 0)}
    pal25 = [
        [1 if ((elems25[i][0] - elems25[j][0]) % 5, (elems25[i][1] - elems25[j][1]) % 5) in sq25 else 0 for j in range(25)]
        for i in range(25)
    ]
    l35_cyc = [
        [
            1 if (i != j and (i // 5 == j // 5 or i % 5 == j % 5 or (i // 5 + i % 5) % 5 == (j // 5 + j % 5) % 5)) else 0
            for j in range(25)
        ]
        for i in range(25)
    ]
    ls_nc = [
        [0, 1, 2, 3, 4],
        [1, 0, 3, 4, 2],
        [2, 4, 0, 1, 3],
        [3, 2, 4, 0, 1],
        [4, 3, 1, 2, 0],
    ]
    l35_nc = [
        [
            1 if (i != j and (i // 5 == j // 5 or i % 5 == j % 5 or ls_nc[i // 5][i % 5] == ls_nc[j // 5][j % 5])) else 0
            for j in range(25)
        ]
        for i in range(25)
    ]
    return {
        "L2_4": l24,
        "Shrikhande": shr,
        "T8": t8,
        "Chang1": ch1,
        "Chang2": ch2,
        "Chang3": ch3,
        "Paley25": pal25,
        "L3_5_cyc": l35_cyc,
        "L3_5_nc": l35_nc,
    }


def check_c1_srg_and_ch24():
    zoo = build_srg_zoo()

    # 1. Verify Proposition 24.12 positive case: cycle powers C_{4m+1}^m have b(G)=2m -> t(G)=2!
    cyc_pow_ok = True
    cyc_pow_res = {}
    for m in (2, 3, 4):
        n = 4 * m + 1
        g = [[1 if (i != j and min((i - j) % n, (j - i) % n) <= m) else 0 for j in range(n)] for i in range(n)]
        b_val, t_val = ch24_b_and_t(g, roots_to_check=None)
        if not (b_val == 2 * m and t_val == 2):
            cyc_pow_ok = False
        cyc_pow_res[f"C_{n}^{m}"] = {"b": b_val, "t": t_val}

    # 2. Verify all 3 SRG families: Bose-Mesner params, 2-WL blindness, Seidel poly, per-v triangles, & t(G) == k!
    srg_ok = True
    # Family A: srg(16, 6, 2, 2)
    p_l24, p_shr = srg_params(zoo["L2_4"]), srg_params(zoo["Shrikhande"])
    wl2_16_eq = (wl2_signature(zoo["L2_4"]) == wl2_signature(zoo["Shrikhande"]))
    k4_l24, k4_shr = clique4_count(zoo["L2_4"]), clique4_count(zoo["Shrikhande"])
    bt_l24 = ch24_b_and_t(zoo["L2_4"])
    bt_shr = ch24_b_and_t(zoo["Shrikhande"])
    fam16_ok = (p_l24 == (16, 6, 2, 2) == p_shr) and wl2_16_eq and (k4_l24 == 8 and k4_shr == 0) and (bt_l24 == (6, 6) == bt_shr)

    # Family B: srg(28, 12, 6, 4)
    wl2_t8 = wl2_signature(zoo["T8"])
    fam28_info = {}
    fam28_ok = True
    tri_profiles_28 = set()
    for nm in ("T8", "Chang1", "Chang2", "Chang3"):
        g = zoo[nm]
        par = srg_params(g)
        seidel_ok = seidel_poly_check_28(g)
        wl2_eq = (wl2_signature(g) == wl2_t8)
        k4 = clique4_count(g)
        k5 = clique5_count(g)
        pvt = per_vertex_nbr_triangles(g)
        bt = ch24_b_and_t(g)
        tri_profiles_28.add(tuple(pvt.items()))
        if not (par == (28, 12, 6, 4) and seidel_ok and wl2_eq and bt == (12, 12)):
            fam28_ok = False
        fam28_info[nm] = {"K4": k4, "K5": k5, "per_v_N_tri": {str(k): v for k, v in pvt.items()}, "b_t": list(bt)}
    # Verify all 4 graphs have DISTINCT per-vertex neighborhood-triangle spectra & Chang2/Chang3 share K4=240, K5=48!
    fam28_ok = fam28_ok and (len(tri_profiles_28) == 4) and (fam28_info["Chang2"]["K4"] == fam28_info["Chang3"]["K4"] == 240) and (fam28_info["Chang2"]["K5"] == fam28_info["Chang3"]["K5"] == 48)

    # Family C: srg(25, 12, 5, 6)
    p_pal, p_l35nc = srg_params(zoo["Paley25"]), srg_params(zoo["L3_5_nc"])
    wl2_25_eq = (wl2_signature(zoo["Paley25"]) == wl2_signature(zoo["L3_5_nc"]))
    pvt_pal = per_vertex_nbr_triangles(zoo["Paley25"])
    pvt_l35nc = per_vertex_nbr_triangles(zoo["L3_5_nc"])
    pvt_l35cyc = per_vertex_nbr_triangles(zoo["L3_5_cyc"])
    bt_pal = ch24_b_and_t(zoo["Paley25"])
    bt_l35nc = ch24_b_and_t(zoo["L3_5_nc"])
    fam25_ok = (
        p_pal == (25, 12, 5, 6) == p_l35nc
        and wl2_25_eq
        and pvt_pal == {12: 25}
        and pvt_l35nc == {12: 12, 13: 12, 16: 1}
        and bt_pal == (12, 12) == bt_l35nc
    )

    passed = cyc_pow_ok and fam16_ok and fam28_ok and fam25_ok
    return {
        "passed": passed,
        "prop24_12_cycle_powers": cyc_pow_res,
        "srg_16_6_2_2": {
            "2WL_indistinguishable": wl2_16_eq,
            "K4_L2_4": k4_l24,
            "K4_Shrikhande": k4_shr,
            "b_t": list(bt_l24),
        },
        "srg_28_12_6_4": fam28_info,
        "srg_25_12_5_6": {
            "2WL_indistinguishable": wl2_25_eq,
            "Paley25_per_v_tri": {str(k): v for k, v in pvt_pal.items()},
            "L3_5_nc_per_v_tri": {str(k): v for k, v in pvt_l35nc.items()},
            "L3_5_cyc_matches_Paley25": (pvt_l35cyc == pvt_pal),
            "b_t": list(bt_pal),
        },
    }, zoo


# ============================================================================
# C2: CFI 2-WL KILLERS (3-REGULAR, EXCLUDES K_5) & EXACT IR CANONICAL LABELING
# ============================================================================

def build_cfi_3reg(n0, edges0, twist_idx=None):
    inc = [[] for _ in range(n0)]
    for ei, (u, v) in enumerate(edges0):
        inc[u].append(ei)
        inc[v].append(ei)
    vid = {}
    idx = 0
    for v in range(n0):
        t = 1 if v == twist_idx else 0
        for bits in itertools.product((0, 1), repeat=3):
            if (bits[0] ^ bits[1] ^ bits[2]) == t:
                vid[("v", v, bits)] = idx
                idx += 1
    for ei, (u, v) in enumerate(edges0):
        for end in (u, v):
            for bit in (0, 1):
                vid[("e", ei, end, bit)] = idx
                idx += 1
    n_tot = idx
    adj = [[0] * n_tot for _ in range(n_tot)]

    def add(a, b):
        adj[a][b] = 1
        adj[b][a] = 1

    for v in range(n0):
        t = 1 if v == twist_idx else 0
        for bits in itertools.product((0, 1), repeat=3):
            if (bits[0] ^ bits[1] ^ bits[2]) == t:
                gv = vid[("v", v, bits)]
                for k in range(3):
                    add(gv, vid[("e", inc[v][k], v, bits[k])])
    for ei, (u, v) in enumerate(edges0):
        for bit in (0, 1):
            add(vid[("e", ei, u, bit)], vid[("e", ei, v, bit)])
    return adj


def ir_canonical_label(adj):
    """Exact Individualization-Refinement canonicalizer returning (code_sha12, |Aut|, tree_nodes)."""
    n = len(adj)
    nbrs = [[j for j in range(n) if adj[i][j]] for i in range(n)]

    def refine(part):
        p = list(part)
        while True:
            k = max(p) + 1
            sigs = []
            for v in range(n):
                cnts = [0] * k
                for u in nbrs[v]:
                    cnts[p[u]] += 1
                sigs.append((p[v], tuple(cnts)))
            uniq = sorted(set(sigs))
            mp = {s: i for i, s in enumerate(uniq)}
            np = [mp[s] for s in sigs]
            if np == p:
                return np
            p = np

    best_code = None
    best_count = 0
    nodes = 0

    def dfs(part):
        nonlocal best_code, best_count, nodes
        nodes += 1
        p = refine(part)
        cells = {}
        for v, c in enumerate(p):
            cells.setdefault(c, []).append(v)
        ns = [(len(vs), c, vs) for c, vs in cells.items() if len(vs) > 1]
        if not ns:
            order = [0] * n
            for v, c in enumerate(p):
                order[c] = v
            code = tuple(adj[order[i]][order[j]] for i in range(n) for j in range(i + 1, n))
            if best_code is None or code < best_code:
                best_code = code
                best_count = 1
            elif code == best_code:
                best_count += 1
            return
        ns.sort()
        _, target_c, vs = ns[0]
        for v in vs:
            p2 = [c + (1 if c >= target_c else 0) for c in p]
            p2[v] = target_c
            dfs(p2)

    dfs([0] * n)
    raw = "".join("1" if b else "0" for b in best_code).encode("ascii")
    return hashlib.sha256(raw).hexdigest()[:12], best_count, nodes


def check_c2_cfi_killers_and_canon():
    k4_e = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    cfi_k4_0 = build_cfi_3reg(4, k4_e, None)
    cfi_k4_1 = build_cfi_3reg(4, k4_e, 0)

    k33_e = [(i, 3 + j) for i in range(3) for j in range(3)]
    cfi_k33_0 = build_cfi_3reg(6, k33_e, None)
    cfi_k33_1 = build_cfi_3reg(6, k33_e, 0)

    deg_k4 = ({sum(r) for r in cfi_k4_0} == {3}) and ({sum(r) for r in cfi_k4_1} == {3})
    deg_k33 = ({sum(r) for r in cfi_k33_0} == {3}) and ({sum(r) for r in cfi_k33_1} == {3})

    # Exact 2-WL blindness on BOTH 3-regular CFI pairs!
    wl2_k4_eq = (wl2_signature(cfi_k4_0) == wl2_signature(cfi_k4_1))
    wl2_k33_eq = (wl2_signature(cfi_k33_0) == wl2_signature(cfi_k33_1))

    # Exact Ch. 24 t(G) across ALL roots of CFI(K4) (40) & CFI(K3,3) (60):
    # Gadget roots give t=3, whereas edge roots achieve minimizing t(G)=2 (< Delta=3), forcing a pure 2-group history!
    bt_k4_0_all = ch24_b_and_t(cfi_k4_0, roots_to_check=None)
    bt_k4_1_all = ch24_b_and_t(cfi_k4_1, roots_to_check=None)
    bt_k4_0_gadget = ch24_b_and_t(cfi_k4_0, roots_to_check=[0])
    bt_k33_0_all = ch24_b_and_t(cfi_k33_0, roots_to_check=None)
    bt_k33_1_all = ch24_b_and_t(cfi_k33_1, roots_to_check=None)
    bt_k33_0_gadget = ch24_b_and_t(cfi_k33_0, roots_to_check=[0])

    # Exact IR canonical labeling on CFI_0(K4) & CFI_1(K4) + deterministic relabel invariance!
    c0, aut0, nod0 = ir_canonical_label(cfi_k4_0)
    c1, aut1, nod1 = ir_canonical_label(cfi_k4_1)
    # Deterministic nontrivial permutation of 40 vertices: p[i] = (17*i + 7) % 40 (gcd(17, 40) = 1)
    perm40 = [(17 * i + 7) % 40 for i in range(40)]
    c0_rel, aut0_rel, _ = ir_canonical_label(relabel_graph(cfi_k4_0, perm40))
    c1_rel, aut1_rel, _ = ir_canonical_label(relabel_graph(cfi_k4_1, perm40))

    # Exact F_2 global parity obstruction for CFI(K_{3,3}):
    # Sum of gadget parities over all 6 base vertices equals 0 mod 2 in CFI_0 vs 1 mod 2 in CFI_1;
    # any edge-flip touches 2 base endpoints, preserving global parity mod 2 (linear invariant over F_2)!
    # Verify exact cycle-space dimension b_1(K_{3,3}) = |E| - |V| + 1 = 9 - 6 + 1 = 4 -> 2^4 = 16 gauge twists!
    b1_k4 = len(k4_e) - 4 + 1
    b1_k33 = len(k33_e) - 6 + 1
    aut_formula_k4_ok = (aut0 == (2 ** b1_k4) * 24 == 192) and (aut1 == 192)

    passed = (
        len(cfi_k4_0) == 40
        and len(cfi_k33_0) == 60
        and deg_k4
        and deg_k33
        and wl2_k4_eq
        and wl2_k33_eq
        and bt_k4_0_all == (3, 2) == bt_k4_1_all
        and bt_k4_0_gadget == (3, 3)
        and bt_k33_0_all == (3, 2) == bt_k33_1_all
        and bt_k33_0_gadget == (3, 3)
        and (c0 != c1)
        and (c0 == c0_rel)
        and (c1 == c1_rel)
        and aut_formula_k4_ok
        and (aut0_rel == 192 and aut1_rel == 192)
        and (b1_k33 == 4)
    )
    return {
        "passed": passed,
        "CFI_K4": {
            "n": 40,
            "degree": 3,
            "2WL_indistinguishable": wl2_k4_eq,
            "b_t_all_roots": list(bt_k4_0_all),
            "b_t_gadget_root": list(bt_k4_0_gadget),
            "canon_0": c0,
            "canon_1": c1,
            "canon_distinct": (c0 != c1),
            "relabel_invariant": (c0 == c0_rel and c1 == c1_rel),
            "Aut_order": aut0,
            "IR_tree_nodes": nod0,
        },
        "CFI_K33": {
            "n": 60,
            "degree": 3,
            "2WL_indistinguishable": wl2_k33_eq,
            "b_t_all_roots": list(bt_k33_0_all),
            "b_t_gadget_root": list(bt_k33_0_gadget),
            "cycle_rank_b1": b1_k33,
        },
    }


# ============================================================================
# C3: D_4 vs Q_8 ASSOCIATION-SCHEME BLINDNESS VS SQUARING & DIRECTED CAYLEY
# ============================================================================

def check_c3_d4_vs_q8_twins():
    d4 = [(i, j) for i in range(4) for j in range(2)]

    def d4_mul(x, y):
        return ((x[0] + y[0]) % 4, y[1]) if x[1] == 0 else ((x[0] - y[0]) % 4, 1 - y[1])

    def d4_inv(x):
        return ((-x[0]) % 4, 0) if x[1] == 0 else x

    q8 = [(s, a) for s in (1, -1) for a in range(4)]
    qmul_tbl = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }

    def q8_mul(x, y):
        s, a = qmul_tbl[(x[1], y[1])]
        return (x[0] * y[0] * s, a)

    def q8_inv(x):
        return x if x[1] == 0 else (-x[0], x[1])

    cd4 = [[(0, 0)], [(2, 0)], [(1, 0), (3, 0)], [(0, 1), (2, 1)], [(1, 1), (3, 1)]]
    cq8 = [[(1, 0)], [(-1, 0)], [(1, 1), (-1, 1)], [(1, 2), (-1, 2)], [(1, 3), (-1, 3)]]

    def class_mat(grp, mul, inv, cls):
        cm = {x: ci for ci, c in enumerate(cls) for x in c}
        return [[cm[mul(inv(grp[i]), grp[j])] for j in range(8)] for i in range(8)]

    md4 = class_mat(d4, d4_mul, d4_inv, cd4)
    mq8 = class_mat(q8, q8_mul, q8_inv, cq8)

    # 1. Exact Bose-Mesner structure constants p_{ij}^k (all 125 entries!)
    def bm_struct(mat):
        p = {}
        for k in range(5):
            a, b = next((i, j) for i in range(8) for j in range(8) if mat[i][j] == k)
            for i in range(5):
                for j in range(5):
                    p[(i, j, k)] = sum(1 for c in range(8) if mat[a][c] == i and mat[c][b] == j)
        return p

    bm_identical = (bm_struct(md4) == bm_struct(mq8))
    # Explicit isomorphism between conjugacy-class schemes md4 and mq8
    iso_scheme = any(
        all(md4[i][j] == mq8[p[i]][p[j]] for i in range(8) for j in range(8))
        for p in itertools.permutations(range(8))
    )

    # 2. Squaring operator g -> g^2 splits D_4 (6 solutions to g^2=1) from Q_8 (2 solutions to g^2=1)!
    d4_sq1 = sum(1 for g in d4 if d4_mul(g, g) == (0, 0))
    q8_sq1 = sum(1 for g in q8 if q8_mul(g, g) == (1, 0))

    # 3. Directed 2-generator Cayley graphs Cay(D_4, {r, s}) vs Cay(Q_8, {i, j}) ARE split by 2-WL!
    def dir_cay(grp, mul, gens):
        gi = {g: i for i, g in enumerate(grp)}
        mat = [[0] * 8 for _ in range(8)]
        for i, g in enumerate(grp):
            for s in gens:
                mat[i][gi[mul(g, s)]] = 1
        return mat

    dc_d4 = dir_cay(d4, d4_mul, [(1, 0), (0, 1)])
    dc_q8 = dir_cay(q8, q8_mul, [(1, 1), (1, 2)])
    dir_cay_2wl_diff = (wl2_signature(dc_d4, directed=True) != wl2_signature(dc_q8, directed=True))

    passed = bm_identical and iso_scheme and (d4_sq1 == 6 and q8_sq1 == 2) and dir_cay_2wl_diff
    return {
        "passed": passed,
        "bose_mesner_p_ijk_identical": bm_identical,
        "conjugacy_class_schemes_isomorphic": iso_scheme,
        "D4_solutions_g2_eq_1": d4_sq1,
        "Q8_solutions_g2_eq_1": q8_sq1,
        "directed_2gen_Cayley_2WL_distinguished": dir_cay_2wl_diff,
    }


# ============================================================================
# C4: PAPER 08 (E_7 SERRE II) + SCHLAFLI(27) & T(8)/CHANG BRIDGE
# ============================================================================

def check_c4_e7_serre2_and_schlafli_seidel():
    signs = (-1, 1)

    def pair_vec(i, j, a, b, rank=8):
        v = [0] * rank
        v[i] = 2 * a
        v[j] = 2 * b
        return tuple(v)

    def orth_roots(rank):
        return {
            pair_vec(i, j, a, b, rank)
            for i, j in itertools.combinations(range(rank), 2)
            for a, b in itertools.product(signs, repeat=2)
        }

    def spin_vecs(rank, parity):
        return {v for v in itertools.product(signs, repeat=rank) if v.count(-1) % 2 == parity}

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    e8 = orth_roots(8) | spin_vecs(8, 0)
    e7 = {r for r in e8 if r[6] + r[7] == 0}

    # 1. Exact A_1 x D_6 branching of E_7 minuscule (56 = 24 + 32) and adjoint (133 = 3 + 66 + 64)
    def restrict(roots_set, level):
        sub = [r for r in roots_set if r[6] + r[7] == 2 * level]
        return {((r[6] - r[7]) // 2, r[:6]) for r in sub}

    vec6 = {tuple(2 * s * (j == i) for j in range(6)) for i in range(6) for s in signs}
    minuscule_exp = set(itertools.product(signs, vec6)) | set(itertools.product([0], spin_vecs(6, 0)))
    min_ok = (len(minuscule_exp) == 56) and (minuscule_exp == restrict(e8, 1))

    a1_part = {(-2, (0,) * 6), (2, (0,) * 6)}
    d6_part = {(0, r) for r in orth_roots(6)}
    mixed_part = set(itertools.product(signs, spin_vecs(6, 1)))
    adj_ok = (
        len(a1_part) == 2
        and len(d6_part) == 60
        and len(mixed_part) == 64
        and (a1_part | d6_part | mixed_part) == restrict(e8, 0)
    )

    # 2. Chiral perpendicular root systems inside E_7 across all 8 sign triples: 4 of D_4 (24) & 4 of A_1^4 (8)!
    alpha = pair_vec(6, 7, 1, -1)
    perp_counts = Counter()
    triples_ok = True
    for s_triple in itertools.product(signs, repeat=3):
        selected = [alpha] + [pair_vec(2 * i, 2 * i + 1, 1, s) for i, s in enumerate(s_triple)]
        other = [pair_vec(2 * i, 2 * i + 1, 1, -s) for i, s in enumerate(s_triple)]
        comp = {r for r in e7 if all(dot(r, b) == 0 for b in other)}
        exp = {tuple(sg * x for x in r) for r in selected for sg in signs}
        if s_triple.count(-1) % 2 == 1:
            exp |= {tuple(dot(t, col) // 2 for col in zip(*selected)) for t in itertools.product(signs, repeat=4)}
        if exp != comp:
            triples_ok = False
        perp_counts[len(comp)] += 1
    perp_ok = triples_ok and (dict(perp_counts) == {8: 4, 24: 4})

    # 3. Cross-study bridge: E_7 56 minuscule weights -> Schlafli srg(27, 16, 10, 8) AND balanced 28 -> T(8) srg(28, 12, 6, 4)!
    def proj_e7(r):
        d = r[6] - r[7]
        return r[:6] + (d // 2, -d // 2)

    w56 = sorted(proj_e7(r) for r in e8 if r[6] + r[7] == 2)
    w0 = w56[0]
    w27 = [w for w in w56 if dot(w0, w) == 2]
    sch27 = [[1 if (i != j and dot(w27[i], w27[j]) == 2) else 0 for j in range(27)] for i in range(27)]
    sch27_comp = [[1 - sch27[i][j] if i != j else 0 for j in range(27)] for i in range(27)]
    sch_ok = (
        len(w56) == 56
        and len(w27) == 27
        and srg_params(sch27) == (27, 16, 10, 8)
        and srg_params(sch27_comp) == (27, 10, 1, 5)
        and ch24_b_and_t(sch27_comp, roots_to_check=None) == (10, 10)
    )

    # Explicit zero-sum 28-element antipodal transversal in W_56 -> exact T(8) = srg(28, 12, 6, 4)!
    v12_bal = []
    for i in range(6):
        v1 = [0] * 8
        v1[i] = 2
        v1[6] = 1
        v1[7] = -1
        v2 = [0] * 8
        v2[i] = 2
        v2[6] = -1
        v2[7] = 1
        v12_bal.append(tuple(v1))
        v12_bal.append(tuple(v2))
    s16_bal = [(1, 1, 1, 1, 1, 1, 0, 0)]
    for neg_idx in itertools.combinations(range(6), 4):
        v = [1] * 6 + [0, 0]
        for k in neg_idx:
            v[k] = -1
        s16_bal.append(tuple(v))
    all28 = v12_bal + s16_bal
    w56_set = set(w56)
    bal28_sum = [sum(v[k] for v in all28) for k in range(8)]
    a28_e7 = [[1 if (i != j and dot(all28[i], all28[j]) == 2) else 0 for j in range(28)] for i in range(28)]
    bridge28_ok = (
        len(set(all28)) == 28
        and all(v in w56_set for v in all28)
        and all(tuple(-x for x in v) not in set(all28) for v in all28)
        and bal28_sum == [0] * 8
        and srg_params(a28_e7) == (28, 12, 6, 4)
        and seidel_poly_check_28(a28_e7)
        and per_vertex_nbr_triangles(a28_e7) == {40: 28}
    )

    passed = (len(e8) == 240 and len(e7) == 126) and min_ok and adj_ok and perp_ok and sch_ok and bridge28_ok
    return {
        "passed": passed,
        "E8_roots": len(e8),
        "E7_roots": len(e7),
        "E7_minuscule_A1xD6": "24+32=56",
        "E7_adjoint_A1xD6": "3+66+64=133",
        "perpendicular_systems": {"D4_24": perp_counts[24], "A1_4_8": perp_counts[8]},
        "Schlafli_from_E7_56": [27, 16, 10, 8],
        "Schlafli_comp_ch24_t": 10,
        "E7_zero_sum_28_equals_T8": bridge28_ok,
    }, (all28, dot, e8, a1_part, d6_part, spin_vecs)


# ============================================================================
# C5: PAPER 09 — ALL 18 EXCEPTIONAL DELIGNE-SIMPSON CASES
# ============================================================================

def check_c5_langlands_deligne_simpson_18():
    def diagram_matrix(r):
        edges = [(0, {6: 2, 7: 1, 8: 8}[r]), (1, 3), (2, 4)] + [(i, i + 1) for i in range(3, r)]
        return [[2 * int(i == j) - int((min(i, j), max(i, j)) in edges) for j in range(r + 1)] for i in range(r + 1)]

    def pos_roots_from_cartan(a_mat):
        r = len(a_mat) - 1
        todo = [tuple(sg * int(i == j) for i in range(r)) for j in range(r) for sg in (1, -1)]
        seen = set(todo)
        while todo:
            v = todo.pop()
            for i, row in enumerate(a_mat[1:]):
                u = list(v)
                u[i] -= sum(x * y for x, y in zip(v, row[1:]))
                ut = tuple(u)
                if ut not in seen:
                    seen.add(ut)
                    todo.append(ut)
        return [a for a in seen if min(a) >= 0]

    def arm(adj, start, prev):
        tail = [start]
        while True:
            nxt = adj[tail[-1]] - {prev}
            if not nxt:
                return tail
            prev = tail[-1]
            (n1,) = nxt
            tail.append(n1)

    def sl2_weights(part):
        return sorted((sz - 1 - 2 * i for sz in part for i in range(sz)), reverse=True)

    def richardson_labels(a_mat, nodes, levi):
        nodes = set(nodes)
        adj = {i: {j for j in nodes if a_mat[i][j] == -1} for i in nodes}
        d_map = {}
        while nodes:
            comp = {min(nodes)}
            for _ in range(len(nodes)):
                comp.update(set().union(*(adj[i] for i in comp)))
            nodes -= comp
            junc = [i for i in comp if len(adj[i]) == 3]
            if not junc:
                path = arm(adj, min(i for i in comp if len(adj[i]) < 2), None)
                blocks = [1]
                for i in path:
                    if levi is not None and i in levi:
                        blocks[-1] += 1
                    else:
                        blocks.append(1)
                part = [sum(b >= k for b in blocks) for k in range(1, max(blocks) + 1)]
                w = sl2_weights(part)
                d_map.update(zip(path, [u - v for u, v in zip(w, w[1:])]))
                continue
            (piv,) = junc
            arms = sorted((arm(adj, a, piv) for a in adj[piv]), key=len)
            if len(arms[1]) != 1:
                d_map.update({i: 2 * int(i == 4) for i in comp})
                continue
            n = len(comp)
            if n == 4 and levi is not None:
                arms.sort(key=lambda a: a[0] in levi, reverse=True)
            path = list(reversed(arms[-1])) + [piv] + arms[0] + arms[1]
            if levi is None:
                part = {4: [5, 3], 7: [9, 5]}[n]
            else:
                blocks = [1]
                for i in path[:-3]:
                    if i in levi:
                        blocks[-1] += 1
                    else:
                        blocks.append(1)
                part = [1 + 2 * sum(b >= k for b in blocks) for k in range(1, 5)]
            w = sl2_weights(part)[:n]
            d_map.update(zip(path, [u - v for u, v in zip(w, w[1:])] + [w[-2] + w[-1]]))
        return d_map

    def dominant_coroot(a_mat, d_map):
        idxs = sorted(d_map)
        rows = [[Fraction(a_mat[i][j]) for j in idxs] + [Fraction(d_map[i])] for i in idxs]
        for j, row in enumerate(rows):
            piv = row[j]
            row[:] = [x / piv for x in row]
            for k, r2 in enumerate(rows):
                if k != j:
                    r2[:] = [x - r2[j] * y for x, y in zip(r2, row)]
        h = [sum(row[j] * r2[-1] for j, r2 in zip(idxs, rows)) for row in a_mat]
        for _ in range(121):
            if min(h[1:]) >= 0:
                return tuple(h[1:])
            j = h.index(min(h[1:]), 1)
            h = [x - h[j] * row[j] for x, row in zip(h, a_mat)]
        return None

    # All 14 Type-E rows from Paper 09 Table 1 (e-types.tsv)
    e_rows = [
        (6, 2, 9, {4}, {0, 1, 2, 3, 4, 6}, {1, 2, 3, 4, 6}, (1, 1, 1, 0, 1, 1), 16),
        (6, 4, 9, {4}, {1, 2, 4, 5}, {1, 2, 3}, (1, 1, 0, 0, 0, 1), 32),
        (6, 7, 9, {4}, {2, 4}, {1}, (0, 1, 0, 0, 0, 0), 56),
        (7, 3, 14, {4}, {0, 1, 2, 3, 4, 6, 7}, {1, 2, 3, 4, 6, 7}, (0, 0, 0, 2, 0, 0, 0), 27),
        (7, 9, 14, {4}, {1, 4, 5}, {1, 2}, (0, 0, 0, 0, 0, 1, 0), 81),
        (7, 11, 14, {4}, {3, 4}, {1}, (1, 0, 0, 0, 0, 0, 0), 99),
        (7, 7, 18, set(), {0, 2, 3, 5, 6}, {1, 2, 3, 5, 7}, (0, 2, 0, 0, 0, 0, 0), 49),
        (8, 3, 10, {1, 2, 3, 5, 6, 8}, {0, 1, 2, 3, 4, 5, 6, 8}, {2, 3, 4, 5, 7}, (0, 1, 0, 0, 0, 0, 1, 0), 72),
        (8, 2, 15, {2, 3, 5, 7}, {0, 2, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 5, 6, 7, 8}, (1, 0, 0, 1, 0, 1, 0, 1), 32),
        (8, 4, 15, {2, 3, 5, 7}, {0, 1, 2, 3, 4, 5, 7, 8}, {2, 3, 4, 5, 7, 8}, (0, 2, 0, 0, 0, 0, 0, 0), 64),
        (8, 7, 15, {2, 3, 5, 7}, {2, 3, 4, 5, 7, 8}, {1, 2, 3}, (1, 0, 0, 0, 0, 0, 0, 1), 112),
        (8, 3, 20, {4, 6}, {0, 1, 3, 4, 5, 6, 7, 8}, {1, 2, 4, 5, 6, 7, 8}, (1, 0, 0, 1, 0, 1, 0, 0), 36),
        (8, 13, 20, {4, 6}, {3, 4, 6, 7}, {1, 2}, (1, 0, 0, 0, 0, 0, 0, 0), 156),
        (8, 19, 24, {4}, {4, 5}, {1}, (0, 0, 0, 0, 0, 0, 0, 1), 190),
    ]
    cartans = {r: diagram_matrix(r) for r in (6, 7, 8)}
    phis = {r: pos_roots_from_cartan(cartans[r]) for r in (6, 7, 8)}
    e_ok = (len(phis[6]) == 36 and len(phis[7]) == 63 and len(phis[8]) == 120)
    e_verified = 0
    for r, a, m, i_set, j_set, s_set, diag, exp_dim in e_rows:
        a_mat = cartans[r]
        phi = phis[r]
        theta = max(phi, key=sum)
        slope_ok = (sum(v for idx, v in enumerate((1,) + theta) if idx not in j_set) == a)
        levi_roots = 2 * sum(all(idx in i_set or x == 0 for idx, x in enumerate(v, 1)) for v in phi)
        m_ok = (m * (r + levi_roots) == 2 * len(phi))
        hj = dominant_coroot(a_mat, richardson_labels(a_mat, j_set, i_set))
        hs = dominant_coroot(a_mat, richardson_labels(a_mat, s_set, None))
        degs = Counter(sum(x * y for x, y in zip(v, diag)) for v in phi)
        dim = r + 2 * degs[0] + degs[1]
        row_ok = slope_ok and m_ok and (hj == hs == diag) and (dim == exp_dim) and (dim * m == 2 * len(phi) * a)
        if row_ok:
            e_verified += 1
        else:
            e_ok = False

    # All 4 non-simply-laced rows (G_2 and F_4): tame invariants vs Swan conductor!
    g_short = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(x * x for x in v) == 1]
    g_long = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(x * x for x in v) == 2 and sum(v) == 0]
    f_coord = [v for v in itertools.product((-2, 0, 2), repeat=4) if sum(x * x for x in v) == 4]
    f_long = [v for v in itertools.product((-2, 0, 2), repeat=4) if sum(x * x for x in v) == 8]
    f_half = list(itertools.product((-1, 1), repeat=4))

    g2f4_rows = [
        ("G2", 2, 3, (1, -1, 0), 8, (5, 4, 1)),
        ("F4", 3, 4, (1, -1, 0, 0), 36, (20, 18, 2)),
        ("F4", 3, 8, (2, 0, -2, 2), 18, (10, 9, 1)),
        ("F4", 5, 8, (1, -1, 1, -1), 30, (16, 15, 1)),
    ]
    g2f4_ok = ([len(g_long), len(g_short), len(f_long), len(f_coord), len(f_half)] == [6, 6, 24, 8, 16])
    diffs = []
    for grp, a, m, h, exp_dim, exp_small in g2f4_rows:
        if grp == "G2":
            parts, scale, rk, mult = [g_long, g_short], 1, 2, 1
        else:
            parts, scale, rk, mult = [f_long, f_coord, f_half], 2, 4, 2
        cnts = []
        for vecs in parts:
            d_cnt = Counter(Fraction(sum(x * y for x, y in zip(v, h)), scale) for v in vecs)
            if not all(k.denominator == 1 for k in d_cnt):
                g2f4_ok = False
            cnts.append((d_cnt[0], d_cnt[1]))
        dim = rk + sum(c[0] + c[1] for c in cnts)
        fixed = mult + sum(c[0] + c[1] for c in cnts[1:])
        swan = Fraction(a, m) * sum(len(p) for p in parts[1:])
        if not (dim == exp_dim and m * dim == a * sum(len(p) for p in parts) and (fixed, swan, fixed - swan) == exp_small):
            g2f4_ok = False
        diffs.append(int(fixed - swan))

    passed = e_ok and (e_verified == 14) and g2f4_ok and (diffs == [1, 2, 1, 1])
    return {
        "passed": passed,
        "type_E_cases_verified": e_verified,
        "G2_F4_cases_verified": len(diffs),
        "tame_minus_swan_differences": diffs,
    }, phis[8]


# ============================================================================
# C6: PAPER 07 — FAKE PROJECTIVE PLANES (50 PAIRS & SIDON CAPS)
# ============================================================================

def check_c6_fake_projective_planes():
    plane = sorted(itertools.product(range(3), repeat=2))
    plane_set = frozenset(plane)

    def p_add(p, q):
        return ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)

    def p_sums(a, b):
        return {p_add(p, q) for p in a for q in b}

    def is_cap(pts):
        return all(p_add(p_add(p, q), r) != (0, 0) for p, q, r in itertools.combinations(pts, 3))

    # 1. Exhaustive cap census on AG(2, 3) = F_3^2: max size 4, exactly 54 four-point caps, 0 five-point caps!
    caps4 = []
    size5_caps = 0
    for t in itertools.combinations(plane, 4):
        if is_cap(t):
            caps4.append(frozenset(t))
    for t in itertools.combinations(plane, 5):
        if is_cap(t):
            size5_caps += 1

    # 2. Exhaustive signed Sidon set census in F_3^2 x Z_2 (18 elements) for sizes 0..5!
    group18 = [(p, s) for p in plane for s in (0, 1)]
    sidon_counts = Counter()
    eq_cases = Counter()
    eq_cover_ok = True
    for n in range(6):
        for pts in itertools.combinations(group18, n):
            pairs = {(p_add(p, q), i ^ j) for (p, i), (q, j) in itertools.combinations_with_replacement(pts, 2)}
            if len(pairs) != n * (n + 1) // 2:
                continue
            sidon_counts[n] += 1
            if n == 4:
                d0 = frozenset(p for p, i in pts if i == 0)
                d1 = frozenset(p for p, i in pts if i == 1)
                if (d0 & d1) or max(len(d0), len(d1)) > 3 or min(len(d0), len(d1)) > 1:
                    eq_cover_ok = False
                for s in caps4:
                    if s & (d0 | d1):
                        continue
                    g0 = plane_set - s - d0
                    g1 = plane_set - s - d1
                    if p_sums(g0, p_sums(g0, g0) | p_sums(g1, g1)) != plane_set:
                        eq_cover_ok = False
                    if len(g0) < 4 and p_sums(g0, p_sums(g1, g1)) != plane_set:
                        eq_cover_ok = False
                    eq_cases[(len(d0), len(d1))] += 1

    exp_sidon = {0: 1, 1: 18, 2: 144, 3: 576, 4: 432}
    passed = (
        len(caps4) == 54
        and size5_caps == 0
        and dict(sorted(sidon_counts.items())) == exp_sidon
        and eq_cover_ok
        and dict(sorted(eq_cases.items())) == {(1, 3): 216, (3, 1): 216}
    )
    return {
        "passed": passed,
        "four_point_caps": len(caps4),
        "five_point_caps": size5_caps,
        "signed_sidon_by_size": {str(k): v for k, v in sorted(sidon_counts.items())},
        "equality_cases_1_3_and_3_1": {"(1,3)": eq_cases[(1, 3)], "(3,1)": eq_cases[(3, 1)]},
    }, (size5_caps, sidon_counts[5])


# ============================================================================
# 6 STRICT ADVERSARIAL TRAPS T1..T6
# ============================================================================

def check_traps(c1_res, zoo, c2_res, c3_res, e7_data, phi_e8, fpp_caps_sidon):
    # T1: 2-WL is blind on non-isomorphic SRGs AND cyclic L_3(5) is isomorphic to Paley(25) (trap!)
    t1_caught = (
        c1_res["srg_16_6_2_2"]["2WL_indistinguishable"]
        and c1_res["srg_16_6_2_2"]["K4_L2_4"] != c1_res["srg_16_6_2_2"]["K4_Shrikhande"]
        and c1_res["srg_25_12_5_6"]["2WL_indistinguishable"]
        and c1_res["srg_25_12_5_6"]["L3_5_cyc_matches_Paley25"]
        and c1_res["srg_25_12_5_6"]["Paley25_per_v_tri"] != c1_res["srg_25_12_5_6"]["L3_5_nc_per_v_tri"]
    )

    # T2: 2-WL is blind on CFI(K_4) & CFI(K_{3,3}), naive gadget-root choice misses minimizing t(G)=2 (giving t=3!),
    #     while exact rooted canonicalizer splits CFI_0(K_4) != CFI_1(K_4)!
    t2_caught = (
        c2_res["CFI_K4"]["2WL_indistinguishable"]
        and c2_res["CFI_K33"]["2WL_indistinguishable"]
        and c2_res["CFI_K4"]["b_t_gadget_root"] == [3, 3]
        and c2_res["CFI_K4"]["b_t_all_roots"] == [3, 2]
        and c2_res["CFI_K4"]["canon_distinct"]
    )

    # T3: D_4 vs Q_8 conjugacy-class scheme & Bose-Mesner algebra are 100% blind, while squaring & directed Cayley split them!
    t3_caught = (
        c3_res["bose_mesner_p_ijk_identical"]
        and c3_res["conjugacy_class_schemes_isomorphic"]
        and (c3_res["D4_solutions_g2_eq_1"] != c3_res["Q8_solutions_g2_eq_1"])
        and c3_res["directed_2gen_Cayley_2WL_distinguished"]
    )

    # T4: Flipping one sign in E_7's zero-sum 28-transversal BREAKS regularity / srg(28,12,6,4),
    #     AND swapping spin(6, 1) -> spin(6, 0) BREAKS E_7 adjoint branching!
    all28, dot, e8, a1_part, d6_part, spin_vecs = e7_data
    pert28 = [tuple(-x for x in all28[0])] + all28[1:]
    a28_bad = [[1 if (i != j and dot(pert28[i], pert28[j]) == 2) else 0 for j in range(28)] for i in range(28)]
    wrong_adj = a1_part | d6_part | set(itertools.product((-1, 1), spin_vecs(6, 0)))
    true_adj = {((r[6] - r[7]) // 2, r[:6]) for r in e8 if r[6] + r[7] == 0}
    t4_caught = (srg_params(a28_bad) is None) and (wrong_adj != true_adj)

    # T5: Perturbing E_8 19/24 Bala-Carter diagram (00000001 -> 00000011) BREAKS centralizer-slope identity m*dim = 2*|Phi+|*a!
    bad_diag = (0, 0, 0, 0, 0, 0, 1, 1)
    bad_degs = Counter(sum(x * y for x, y in zip(v, bad_diag)) for v in phi_e8)
    bad_dim = 8 + 2 * bad_degs[0] + bad_degs[1]
    t5_caught = (bad_dim * 24 != 2 * len(phi_e8) * 19)

    # T6: Size-5 cap in AG(2, 3) and size-5 signed Sidon set in F_3^2 x Z_2 are BOTH exhaustively impossible (0)!
    size5_caps, size5_sidon = fpp_caps_sidon
    t6_caught = (size5_caps == 0) and (size5_sidon == 0)

    traps = {
        "T1_srg_2wl_blind_and_cyclic_latin_trap": {"caught": t1_caught},
        "T2_cfi_2wl_blind_and_root_orbit_sensitivity": {"caught": t2_caught},
        "T3_d4_q8_scheme_blind_vs_squaring_and_dir_cayley": {"caught": t3_caught},
        "T4_e7_sign_flip_and_wrong_spin_chirality_fail": {"caught": t4_caught},
        "T5_deligne_simpson_perturbed_e8_diagram_fails": {"caught": t5_caught, "bad_dim": bad_dim},
        "T6_fpp_size5_cap_and_size5_sidon_impossible": {"caught": t6_caught},
    }
    return {"passed": all(v["caught"] for v in traps.values()), "traps": traps}


def main():
    c1, zoo = check_c1_srg_and_ch24()
    c2 = check_c2_cfi_killers_and_canon()
    c3 = check_c3_d4_vs_q8_twins()
    c4, e7_data = check_c4_e7_serre2_and_schlafli_seidel()
    c5, phi_e8 = check_c5_langlands_deligne_simpson_18()
    c6, fpp_caps_sidon = check_c6_fake_projective_planes()
    traps = check_traps(c1, zoo, c2, c3, e7_data, phi_e8, fpp_caps_sidon)

    checks = {
        "C1_srg_2wl_and_ch24_ceiling": c1,
        "C2_cfi_2wl_killers_and_exact_canon": c2,
        "C3_d4_vs_q8_association_scheme_vs_cayley": c3,
        "C4_p08_e7_serre2_and_schlafli_seidel_bridge": c4,
        "C5_p09_langlands_deligne_simpson_18_cases": c5,
        "C6_p07_fake_projective_planes_sidon_caps": c6,
    }
    passed_checks = sum(1 for v in checks.values() if v["passed"])
    total_checks = len(checks)
    traps_caught = sum(1 for v in traps["traps"].values() if v["caught"])
    total_traps = len(traps["traps"])
    all_passed = (passed_checks == total_checks) and traps["passed"]

    payload = {
        "suite": "canonical_labeling_exceptional_collision",
        "all_passed": all_passed,
        "checks_passed": passed_checks,
        "checks_total": total_checks,
        "traps_caught": traps_caught,
        "traps_total": total_traps,
        "checks": checks,
        "traps": traps,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canon.encode("utf-8")).hexdigest()[:12]
    out = {
        "payload_sha256_12": digest,
        "summary": {
            "all_passed": all_passed,
            "checks": f"{passed_checks}/{total_checks}",
            "traps": f"{traps_caught}/{total_traps}",
        },
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))
    raise SystemExit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
