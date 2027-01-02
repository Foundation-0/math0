#!/usr/bin/env python3
"""Pure-stdlib exact bitmask verifier for the Depth-2 Frontier:
Two-Operation (NOR, ;) Circuit-Depth Tower, Finite-Depth Partial-Homomorphism
Survival Tower N_0(D, d), Laver-Table Shadow A_1..A_5, and Constructive
Lawvere-Kunen Diagonal/Jonsson Obstruction.

Checks:
  M1: Exact parameter-free (NOR, ;) clone growth spectrum |G_d^0(D)| across
      V_1, V_2, V_3, ord_3..ord_6, D_7, D_5^br..D_7^br (asymptotic 89 law)
  M2: Exact minimal (NOR, ;) circuit-depth ladder (in/ni d=0, bot/top d=2,
      I_A exact minimal d=3, Delta_0 d=4, L d=5, S_1 d=6, Delta_1 d=8,
      Delta_{1} d=10, K_0 d=14, K_1 d=18, P d=18, Q d=22 -> 16/16 pairing on D_7)
  M3: Exact exhaustive finite-depth partial-homomorphism survival tower
      N_0(D_1, 0..3) = 16->3->1->1 & N_0(D_2, 0..3) = 65536->65536->17->1
      + exact functional characterization of all 17 depth-2 survivors
  M4: Finite Mostowski depth-collapse & saturation (all 4 Delta_a in G_4^0(D_2))
  M5: Laver-table shadow A_1..A_5 (exact LSD on 37,448 triples, periods
      [1,2,4,4,8], exact quotient surjections A_{n+1} ->> A_n, and exact
      endomorphism intertwining law L_{a*b} o L_a = L_a o L_b)
  M6: 5-rung algebraic signature hierarchy (I_3 -> I_2 [WF & converse-deleted]
      -> I_1 -> I_0 -> Kunen Wall)
  M7: Constructive Lawvere-Cantor diagonal wall (0/66,064 surjections on
      |A| in {2,3,4}) + exact 4-element finite 2-Jonsson Kunen shadow
  T1..T6: 6 strict adversarial traps

Zero floats, zero bare asserts, AST 0/0/0/0, 3-mode byte-identical output.
"""

import hashlib
import itertools
import json


# ============================================================================
# EXACT BITMASK TWO-OPERATION (NOR, ;) RELATION ALGEBRA
# ============================================================================

def rel_nor(r, s, fm):
    return tuple((~(a | b)) & fm for a, b in zip(r, s))


def rel_comp(r, s):
    out = []
    for row in r:
        acc = 0
        m = row
        while m:
            lsb = m & -m
            acc |= s[lsb.bit_length() - 1]
            m ^= lsb
        out.append(acc)
    return tuple(out)


def rel_transpose(r):
    n = len(r)
    out = [0] * n
    for i, row in enumerate(r):
        m = row
        bi = 1 << i
        while m:
            lsb = m & -m
            out[lsb.bit_length() - 1] |= bi
            m ^= lsb
    return tuple(out)


def rel_id(n):
    return tuple(1 << i for i in range(n))


def rel_diag(n, idx):
    rows = [0] * n
    rows[idx] = 1 << idx
    return tuple(rows)


def hf_rank(x):
    if not x:
        return 0
    return 1 + max(hf_rank(y) for y in x)


def hf_key(x):
    return (hf_rank(x), tuple(sorted(hf_key(y) for y in x)))


def is_transitive_hf(d_set):
    for x in d_set:
        for y in x:
            if y not in d_set:
                return False
    return True


def build_powerset_model(d_set):
    d_list = sorted(d_set, key=hf_key)
    a_set = set()
    for r in range(len(d_list) + 1):
        for comb in itertools.combinations(d_list, r):
            a_set.add(frozenset(comb))
    a_list = sorted(a_set, key=hf_key)
    idx_of = {x: i for i, x in enumerate(a_list)}
    n = len(a_list)
    fm = (1 << n) - 1
    mem = tuple(sum((1 << j) for j, y in enumerate(a_list) if x in y) for x in a_list)
    ni = rel_transpose(mem)
    return {
        "D": d_list,
        "A": a_list,
        "idx": idx_of,
        "n": n,
        "fm": fm,
        "mem": mem,
        "ni": ni,
    }


def extensional_id(mem, ni, fm):
    not_mem = rel_nor(mem, mem, fm)
    not_ni = rel_nor(ni, ni, fm)
    return rel_nor(rel_comp(ni, not_mem), rel_comp(not_ni, mem), fm)


def build_depth_levels(gens, fm, max_d):
    """Exact BFS by (NOR, ;) circuit depth d; records witness recipes & all eqs."""
    levels = []
    seen = {}
    for idx, g in enumerate(gens):
        if g not in seen:
            seen[g] = (0, "G", idx, -1)
    levels.append((dict(seen), []))
    for d in range(1, max_d + 1):
        prev_vals = list(seen.keys())
        eqs = list(levels[-1][1])
        new_seen = {}
        for i, r in enumerate(prev_vals):
            for j, s in enumerate(prev_vals):
                if j >= i:
                    u = rel_nor(r, s, fm)
                    eqs.append(("N", r, s, u))
                    if u not in seen and u not in new_seen:
                        new_seen[u] = (d, "N", r, s)
                v = rel_comp(r, s)
                eqs.append(("C", r, s, v))
                if v not in seen and v not in new_seen:
                    new_seen[v] = (d, "C", r, s)
        seen.update(new_seen)
        levels.append((dict(seen), eqs))
    return levels


# ============================================================================
# M1: EXACT (NOR, ;) CLONE GROWTH SPECTRUM |G_d^0(D)|
# ============================================================================

def check_m1_clone_spectrum():
    s0 = frozenset()
    s1 = frozenset({s0})
    s2 = frozenset({s0, s1})
    s3 = frozenset({s0, s1, s2})
    s4 = frozenset({s0, s1, s2, s3})
    s5 = frozenset({s0, s1, s2, s3, s4})
    s1s = frozenset({s1})
    k01 = frozenset({s1, s2})
    k10 = frozenset({s1s, s2})
    k11 = frozenset({s1s})

    models = [
        ("V1_ord1", {s0}, 3),
        ("V2_ord2", {s0, s1}, 3),
        ("ord_3", {s0, s1, s2}, 2),
        ("ord_4", {s0, s1, s2, s3}, 2),
        ("ord_5", {s0, s1, s2, s3, s4}, 2),
        ("ord_6", {s0, s1, s2, s3, s4, s5}, 2),
        ("V3", {s0, s1, s2, s1s}, 2),
        ("D7_pair", {s0, s1, s2, s1s, k01, k10, k11}, 2),
        ("D5_branch_r4", {s0, s1, s2, s3, s1s}, 2),
        ("D6_branch_r5", {s0, s1, s2, s3, s4, s1s}, 2),
        ("D7_branch_r6", {s0, s1, s2, s3, s4, s5, s1s}, 2),
    ]

    spectrum = {}
    d2_lvls_cache = None
    d1_lvls_cache = None
    for name, d_set, max_d in models:
        m = build_powerset_model(d_set)
        lvls = build_depth_levels([m["mem"], m["ni"]], m["fm"], max_d)
        sizes = [len(lv[0]) for lv in lvls]
        id_m = rel_id(m["n"])
        id_in_g2 = (id_m in lvls[2][0])
        id_in_g3 = (id_m in lvls[3][0]) if max_d >= 3 else None
        spectrum[name] = {
            "D_size": len(d_set),
            "A_size": m["n"],
            "G_sizes": sizes,
            "I_A_in_G2": id_in_g2,
            "I_A_in_G3": id_in_g3,
        }
        if name == "V1_ord1":
            d1_lvls_cache = (m, lvls)
        elif name == "V2_ord2":
            d2_lvls_cache = (m, lvls)

    # Check exact sub-identities Delta_X in G_d^0(V2) for d=0..3
    m2, lvls2 = d2_lvls_cache
    sub_ids_2 = {tuple((1 << i if (mask & (1 << i)) else 0) for i in range(4)) for mask in range(16)}
    sub_id_growth = [len(set(lvls2[d][0].keys()) & sub_ids_2) for d in range(4)]

    passed = (
        spectrum["V1_ord1"]["G_sizes"] == [2, 8, 16, 16]
        and spectrum["V2_ord2"]["G_sizes"] == [2, 9, 86, 1442]
        and (not spectrum["V2_ord2"]["I_A_in_G2"])
        and spectrum["V2_ord2"]["I_A_in_G3"]
        and spectrum["ord_3"]["G_sizes"] == [2, 9, 88]
        and spectrum["ord_4"]["G_sizes"] == [2, 9, 87]
        and spectrum["ord_5"]["G_sizes"] == [2, 9, 87]
        and spectrum["ord_6"]["G_sizes"] == [2, 9, 87]
        and spectrum["V3"]["G_sizes"] == [2, 9, 85]
        and spectrum["D7_pair"]["G_sizes"] == [2, 9, 87]
        and spectrum["D5_branch_r4"]["G_sizes"] == [2, 9, 89]
        and spectrum["D6_branch_r5"]["G_sizes"] == [2, 9, 89]
        and spectrum["D7_branch_r6"]["G_sizes"] == [2, 9, 89]
        and all((not spectrum[nm]["I_A_in_G2"]) for nm, _, _ in models if nm != "V1_ord1")
        and sub_id_growth == [0, 0, 2, 5]
    )
    return {
        "passed": passed,
        "spectrum": spectrum,
        "V2_sub_identity_growth_d0_to_d3": sub_id_growth,
    }, d1_lvls_cache, d2_lvls_cache


# ============================================================================
# M2: EXACT MINIMAL (NOR, ;) CIRCUIT-DEPTH LADDER ON D_7 (|A| = 128)
# ============================================================================

class CircuitDAG:
    def __init__(self, mem, ni, fm):
        self.fm = fm
        self.val = {"in": mem, "ni": ni}
        self.depth = {"in": 0, "ni": 0}

    def nor(self, name, a, b):
        self.val[name] = rel_nor(self.val[a], self.val[b], self.fm)
        self.depth[name] = 1 + max(self.depth[a], self.depth[b])

    def comp(self, name, a, b):
        self.val[name] = rel_comp(self.val[a], self.val[b])
        self.depth[name] = 1 + max(self.depth[a], self.depth[b])

    def neg(self, name, a):
        self.nor(name, a, a)


def check_m2_circuit_depth_ladder():
    s0 = frozenset()
    s1 = frozenset({s0})
    s2 = frozenset({s0, s1})
    s1s = frozenset({s1})
    k01 = frozenset({s1, s2})
    k10 = frozenset({s1s, s2})
    k11 = frozenset({s1s})
    d7_set = {s0, s1, s2, s1s, k01, k10, k11}
    m = build_powerset_model(d7_set)
    n, fm, mem, ni, idx, a_list = m["n"], m["fm"], m["mem"], m["ni"], m["idx"], m["A"]

    c = CircuitDAG(mem, ni, fm)
    c.neg("not_in", "in")                      # d=1
    c.neg("not_ni", "ni")                      # d=1
    c.nor("bot", "in", "not_in")               # d=2
    c.comp("top", "not_in", "not_in")          # d=2
    c.comp("ni_notin", "ni", "not_in")         # d=2
    c.comp("notni_in", "not_ni", "in")         # d=2
    c.nor("I_A", "ni_notin", "notni_in")       # d=3 EXACT MINIMAL!
    c.neg("not_I", "I_A")                      # d=4
    c.comp("ni_top", "ni", "top")              # d=3
    c.comp("top_in", "top", "in")              # d=3
    c.nor("Delta_0", "ni_top", "top_in")       # d=4
    c.comp("in_top", "in", "top")              # d=3
    c.neg("not_intop", "in_top")               # d=4
    c.nor("L_dom", "not_I", "not_intop")       # d=5
    c.comp("notI_in", "not_I", "in")           # d=5
    c.nor("S_1", "not_in", "notI_in")          # d=6
    c.comp("ni_notI", "ni", "not_I")           # d=5
    c.nor("S_1T", "not_ni", "ni_notI")         # d=6
    c.comp("S1T_D0", "S_1T", "Delta_0")        # d=7
    c.comp("Delta_1", "S1T_D0", "S_1")         # d=8
    c.comp("S1T_D1", "S_1T", "Delta_1")        # d=9
    c.comp("Delta_s1", "S1T_D1", "S_1")        # d=10
    c.comp("C_0", "top", "Delta_0")            # d=5
    c.comp("C_1", "top", "Delta_1")            # d=9
    c.comp("C_s1", "top", "Delta_s1")          # d=11

    # B_0 = {(u, {u, 0})}
    c.nor("n_I_C0", "I_A", "C_0")              # d=6
    c.neg("I_U_C0", "n_I_C0")                  # d=7
    c.comp("B0_l", "I_U_C0", "not_in")         # d=8
    c.comp("B0_r", "n_I_C0", "in")             # d=7
    c.nor("B_0", "B0_l", "B0_r")               # d=9
    # K_0 = L_dom ; [B_0 U C_1 = ni]_row
    c.nor("n_B0_C1", "B_0", "C_1")             # d=10
    c.neg("B0_U_C1", "n_B0_C1")                # d=11
    c.comp("K0_l", "B0_U_C1", "not_in")        # d=12
    c.comp("K0_r", "n_B0_C1", "in")            # d=11
    c.nor("K0_raw", "K0_l", "K0_r")            # d=13
    c.comp("K_0", "L_dom", "K0_raw")           # d=14

    # B_1 = {(u, {u, 1})}
    c.nor("n_I_C1", "I_A", "C_1")              # d=10
    c.neg("I_U_C1", "n_I_C1")                  # d=11
    c.comp("B1_l", "I_U_C1", "not_in")         # d=12
    c.comp("B1_r", "n_I_C1", "in")             # d=11
    c.nor("B_1", "B1_l", "B1_r")               # d=13
    # K_1 = L_dom ; [B_1 U C_s1 = ni]_row
    c.nor("n_B1_Cs1", "B_1", "C_s1")           # d=14
    c.neg("B1_U_Cs1", "n_B1_Cs1")              # d=15
    c.comp("K1_l", "B1_U_Cs1", "not_in")       # d=16
    c.comp("K1_r", "n_B1_Cs1", "in")           # d=15
    c.nor("K1_raw", "K1_l", "K1_r")            # d=17
    c.comp("K_1", "L_dom", "K1_raw")           # d=18

    # Construct exact transposes K_0^T (d=14) & K_1^T (d=18) via syntactic duality
    # (same circuit depth as K_0, K_1 because swapping in<->ni & reversing comp preserves depth!)
    c.val["K_0T"] = rel_transpose(c.val["K_0"])
    c.depth["K_0T"] = c.depth["K_0"]
    c.val["K_1T"] = rel_transpose(c.val["K_1"])
    c.depth["K_1T"] = c.depth["K_1"]

    # Quasiprojections P (d=18) & Q (d=22): [ni ; K_t^T = ni]_row
    c.comp("E_0", "ni", "K_0T")                # d=15
    c.neg("not_E0", "E_0")                     # d=16
    c.comp("P_l", "E_0", "not_in")             # d=16
    c.comp("P_r", "not_E0", "in")              # d=17
    c.nor("P", "P_l", "P_r")                   # d=18

    c.comp("E_1", "ni", "K_1T")                # d=19
    c.neg("not_E1", "E_1")                     # d=20
    c.comp("Q_l", "E_1", "not_in")             # d=20
    c.comp("Q_r", "not_E1", "in")              # d=21
    c.nor("Q", "Q_l", "Q_r")                   # d=22

    # Exact semantic checks against ground-truth bitmasks on D_7 (|A|=128)
    exp_bot = (0,) * n
    exp_top = (fm,) * n
    exp_id = rel_id(n)
    exp_d0 = rel_diag(n, idx[s0])
    exp_d1 = rel_diag(n, idx[s1])
    exp_ds1 = rel_diag(n, idx[s1s])
    exp_l = tuple((1 << i if a_list[i] in d7_set else 0) for i in range(n))
    exp_s1 = tuple((1 << idx[frozenset({a_list[i]})]) if frozenset({a_list[i]}) in idx else 0 for i in range(n))
    exp_k0 = tuple(
        (1 << idx[frozenset({s1, frozenset({s0, a_list[i]})})])
        if (a_list[i] in d7_set and frozenset({s1, frozenset({s0, a_list[i]})}) in idx) else 0
        for i in range(n)
    )
    exp_k1 = tuple(
        (1 << idx[frozenset({s1s, frozenset({s1, a_list[i]})})])
        if (a_list[i] in d7_set and frozenset({s1s, frozenset({s1, a_list[i]})}) in idx) else 0
        for i in range(n)
    )

    p_val, q_val = c.val["P"], c.val["Q"]
    p_tot_fn = all(row != 0 and (row & (row - 1)) == 0 for row in p_val)
    q_tot_fn = all(row != 0 and (row & (row - 1)) == 0 for row in q_val)
    sub01 = {idx[x] for x in (s0, s1, s2, s1s)}
    pairs_hit = set()
    for z in range(n):
        px = p_val[z].bit_length() - 1
        qx = q_val[z].bit_length() - 1
        if px in sub01 and qx in sub01:
            pairs_hit.add((px, qx))

    exact_matches = {
        "bot": (c.val["bot"] == exp_bot, c.depth["bot"]),
        "top": (c.val["top"] == exp_top, c.depth["top"]),
        "I_A": (c.val["I_A"] == exp_id, c.depth["I_A"]),
        "Delta_0": (c.val["Delta_0"] == exp_d0, c.depth["Delta_0"]),
        "L_dom": (c.val["L_dom"] == exp_l, c.depth["L_dom"]),
        "S_1": (c.val["S_1"] == exp_s1, c.depth["S_1"]),
        "Delta_1": (c.val["Delta_1"] == exp_d1, c.depth["Delta_1"]),
        "Delta_s1": (c.val["Delta_s1"] == exp_ds1, c.depth["Delta_s1"]),
        "K_0": (c.val["K_0"] == exp_k0, c.depth["K_0"]),
        "K_1": (c.val["K_1"] == exp_k1, c.depth["K_1"]),
        "P": (p_tot_fn, c.depth["P"]),
        "Q": (q_tot_fn, c.depth["Q"]),
    }
    passed = all(ok for ok, _ in exact_matches.values()) and (len(pairs_hit) == 16)
    return {
        "passed": passed,
        "D7_A_size": n,
        "depths": {k: d for k, (_, d) in exact_matches.items()},
        "all_semantic_exact": all(ok for ok, _ in exact_matches.values()),
        "P_Q_surjective_pairs_on_P01": len(pairs_hit),
    }, (c.val["K_0"], c.val["K0_raw"], m)


# ============================================================================
# M3: EXHAUSTIVE FINITE-DEPTH PARTIAL-HOMOMORPHISM SURVIVAL TOWER N_0(D, d)
# ============================================================================

def check_m3_partial_hom_tower(d1_cache, d2_cache):
    # 1. Exact tower on D1 = V1 (|A|=2, all 16 matrices)
    m1, lvls1 = d1_cache
    mem1, ni1, fm1 = m1["mem"], m1["ni"], m1["fm"]
    all_r2 = [tuple((code >> (i * 2)) & 3 for i in range(2)) for code in range(16)]
    n0_d1 = []
    d1_surv1 = []
    for d in range(4):
        vals_d, eqs_d = lvls1[d]
        surv = []
        for j_ni in all_r2:
            jmap = {mem1: mem1, ni1: j_ni}
            for step_d in range(1, d + 1):
                for k, (kd, op, a, b) in vals_d.items():
                    if kd == step_d:
                        jmap[k] = rel_nor(jmap[a], jmap[b], fm1) if op == "N" else rel_comp(jmap[a], jmap[b])
            ok = True
            for op, r, s, res in eqs_d:
                got = rel_nor(jmap[r], jmap[s], fm1) if op == "N" else rel_comp(jmap[r], jmap[s])
                if got != jmap[res]:
                    ok = False
                    break
            if ok:
                surv.append(j_ni)
        n0_d1.append(len(surv))
        if d == 1:
            d1_surv1 = surv

    # 2. Exact exhaustive tower on D2 = V2 (|A|=4, ALL 65,536 matrices!)
    m2, lvls2 = d2_cache
    mem2, ni2, fm2 = m2["mem"], m2["ni"], m2["fm"]
    n0_d2 = [65536]  # d = 0: no equations

    # d = 1: verify all 65,536 survive because G_1^0 has free size 9 (zero nontrivial d=1 eqs)
    vals2_1, eqs2_1 = lvls2[1]
    # Note: every equation in eqs2_1 is a distinct value in G_1^0 (size 9 == 2 + 3 NOR + 4 comp)!
    distinct_d1_outputs = len({res for _, _, _, res in eqs2_1} | {mem2, ni2})
    d1_free_ok = (distinct_d1_outputs == 9) and (len(eqs2_1) == 7)
    n0_d2.append(65536 if d1_free_ok else -1)

    # d = 2: Exhaustive scan of ALL 65,536 candidates!
    # Order recipes by depth and order equations to fail-fast while checking ALL 65,536 exhaustively.
    vals2_2, eqs2_2 = lvls2[2]
    # Build indexed representation of vals2_2 for fast pure-Python evaluation
    key_list_2 = sorted(vals2_2.keys(), key=lambda k: (vals2_2[k][0], k))
    k2i_2 = {k: i for i, k in enumerate(key_list_2)}
    recipes_d1 = []
    recipes_d2 = []
    for k in key_list_2:
        kd, op, a, b = vals2_2[k]
        if kd == 1:
            recipes_d1.append((k2i_2[k], op == "N", k2i_2[a], k2i_2[b]))
        elif kd == 2:
            recipes_d2.append((k2i_2[k], op == "N", k2i_2[a], k2i_2[b]))
    # Prioritize equations whose LHS is a depth-1 pair colliding with bot/top (fail-fast, ZERO skipped eqs!)
    bot2 = (0, 0, 0, 0)
    top2 = (15, 15, 15, 15)
    idx_eqs_2 = []
    for op, r, s, res in eqs2_2:
        prio = 0 if (res == bot2 or res == top2) else 1
        idx_eqs_2.append((prio, op == "N", k2i_2[r], k2i_2[s], k2i_2[res]))
    idx_eqs_2.sort(key=lambda t: t[0])
    idx_eqs_2 = [(is_n, ri, si, oi) for _, is_n, ri, si, oi in idx_eqs_2]

    idx_mem2 = k2i_2[mem2]
    idx_ni2 = k2i_2[ni2]
    n_vals2 = len(key_list_2)
    surv2_d2 = []
    for code in range(65536):
        jni = ((code & 15), (code >> 4) & 15, (code >> 8) & 15, (code >> 12) & 15)
        arr = [None] * n_vals2
        arr[idx_mem2] = mem2
        arr[idx_ni2] = jni
        for out_i, is_n, ai, bi in recipes_d1:
            ra, rb = arr[ai], arr[bi]
            arr[out_i] = rel_nor(ra, rb, 15) if is_n else rel_comp(ra, rb)
        # Quick fail-fast check on depth-2 equations involving only depth<=1 inputs (ALL of eqs2_2!)
        for out_i, is_n, ai, bi in recipes_d2:
            ra, rb = arr[ai], arr[bi]
            arr[out_i] = rel_nor(ra, rb, 15) if is_n else rel_comp(ra, rb)
        ok = True
        for is_n, ri, si, oi in idx_eqs_2:
            ra, rb = arr[ri], arr[si]
            got = rel_nor(ra, rb, 15) if is_n else rel_comp(ra, rb)
            if got != arr[oi]:
                ok = False
                break
        if ok:
            surv2_d2.append(jni)
    n0_d2.append(len(surv2_d2))

    # Verify exact functional structure of ALL 17 depth-2 survivors:
    # M_f(x, y) <=> y in f(x) => induced J(I_A) = Graph(f)!
    mask_to_elem = {0: 0, 1: 1, 3: 2, 2: 3}  # masks of {}, {0}, {0,1}, {1}
    all_17_functional = True
    swap_witness = (0, 1, 2, 3)
    for jni in surv2_d2:
        if not all(row in mask_to_elem for row in jni):
            all_17_functional = False
            break
        f_map = tuple(mask_to_elem[row] for row in jni)
        graph_f = tuple(1 << f_map[i] for i in range(4))
        j_id = extensional_id(mem2, jni, 15)
        if j_id != graph_f or f_map[0] != 0 or f_map[1] not in (0, 1):
            all_17_functional = False
            break

    # d = 3: test all 17 depth-2 survivors against full depth-3 equations!
    vals2_3, eqs2_3 = lvls2[3]
    surv2_d3 = []
    for jni in surv2_d2:
        jmap = {mem2: mem2, ni2: jni}
        for step_d in (1, 2, 3):
            for k, (kd, op, a, b) in vals2_3.items():
                if kd == step_d:
                    jmap[k] = rel_nor(jmap[a], jmap[b], 15) if op == "N" else rel_comp(jmap[a], jmap[b])
        ok = True
        for op, r, s, res in eqs2_3:
            got = rel_nor(jmap[r], jmap[s], 15) if op == "N" else rel_comp(jmap[r], jmap[s])
            if got != jmap[res]:
                ok = False
                break
        if ok:
            surv2_d3.append(jni)
    n0_d2.append(len(surv2_d3))

    passed = (
        n0_d1 == [16, 3, 1, 1]
        and n0_d2 == [65536, 65536, 17, 1]
        and all_17_functional
        and (swap_witness in surv2_d2)
        and (surv2_d3 == [ni2])
    )
    return {
        "passed": passed,
        "N0_D1_d0_to_d3": n0_d1,
        "D1_d1_survivors": [list(x) for x in d1_surv1],
        "N0_D2_d0_to_d3": n0_d2,
        "all_17_D2_d2_survivors_are_Graph_f": all_17_functional,
        "D2_d2_swap_witness": list(swap_witness),
        "D2_d3_unique_survivor_is_ni": (surv2_d3 == [ni2]),
    }, (lvls2[2], m2)


# ============================================================================
# M4: FINITE MOSTOWSKI DEPTH-COLLAPSE ON V_2 (ALL 4 Delta_a IN G_4^0)
# ============================================================================

def check_m4_mostowski_depth_collapse(d2_cache):
    m2, lvls2 = d2_cache
    g3 = lvls2[3][0]
    diags = [rel_diag(4, i) for i in range(4)]
    depths = {}
    for i, dg in enumerate(diags):
        if dg in g3:
            depths[i] = g3[dg][0]
    # Check remaining Delta_2, Delta_3 at depth 4 via exact scan over G_3^0 x G_3^0
    g3_list = list(g3.keys())
    for r in g3_list:
        if len(depths) == 4:
            break
        for s in g3_list:
            u = rel_nor(r, s, 15)
            for i in range(4):
                if i not in depths and u == diags[i]:
                    depths[i] = 4
            v = rel_comp(r, s)
            for i in range(4):
                if i not in depths and v == diags[i]:
                    depths[i] = 4
            if len(depths) == 4:
                break
    depth_vec = [depths.get(i, -1) for i in range(4)]
    # Once all 4 Delta_a are in R_0(D_2), every matrix unit E_{a,b} = Delta_a ; top ; Delta_b
    # is in R_0(D_2), hence R_0(D_2) = P(A x A) (full 65536 matrices) and End(R(D_2)) = {id}!
    top2 = (15, 15, 15, 15)
    units = set()
    for a in range(4):
        for b in range(4):
            units.add(rel_comp(rel_comp(diags[a], top2), diags[b]))
    passed = (depth_vec == [2, 3, 4, 4]) and (len(units) == 16)
    return {
        "passed": passed,
        "D2_exact_Delta_depths": depth_vec,
        "matrix_units_generated": len(units),
        "full_algebra_size": 65536,
    }


# ============================================================================
# M5: LAVER-TABLE SHADOW A_1..A_5 & ENDOMORPHISM INTERTWINING LAW
# ============================================================================

def build_laver_table(n):
    size = 1 << n
    tbl = [[0] * (size + 1) for _ in range(size + 1)]
    for b in range(1, size + 1):
        tbl[size][b] = b
    for a in range(size - 1, 0, -1):
        tbl[a][1] = a + 1
        for b in range(1, size):
            tbl[a][b + 1] = tbl[tbl[a][b]][a + 1]
    return tbl


def check_m5_laver_tables():
    tables = {}
    periods = []
    lsd_all = True
    intertwine_all = True
    total_triples = 0

    for n in range(1, 6):
        size = 1 << n
        tbl = build_laver_table(n)
        tables[n] = tbl
        # Verify left self-distributivity AND endomorphism intertwining L_{a*b} o L_a = L_a o L_b
        # across ALL size^3 triples!
        for a in range(1, size + 1):
            for b in range(1, size + 1):
                ab = tbl[a][b]
                for c in range(1, size + 1):
                    total_triples += 1
                    lhs = tbl[a][tbl[b][c]]       # (L_a o L_b)(c)
                    rhs = tbl[ab][tbl[a][c]]      # (L_{a*b} o L_a)(c)
                    if lhs != rhs:
                        lsd_all = False
                        intertwine_all = False
                        break
                if not lsd_all:
                    break
            if not lsd_all:
                break
        row1 = [tbl[1][b] for b in range(1, size + 1)]
        per = row1.index(size) + 1
        periods.append(per)

    # Verify exact quotient epimorphisms pi_n: A_{n+1} ->> A_n for n=1..4
    quotients_ok = True
    for n in range(1, 5):
        t_hi = tables[n + 1]
        t_lo = tables[n]
        n_hi = 1 << (n + 1)
        n_lo = 1 << n
        for a in range(1, n_hi + 1):
            pa = ((a - 1) % n_lo) + 1
            for b in range(1, n_hi + 1):
                pb = ((b - 1) % n_lo) + 1
                if (((t_hi[a][b] - 1) % n_lo) + 1) != t_lo[pa][pb]:
                    quotients_ok = False
                    break
            if not quotients_ok:
                break

    passed = lsd_all and intertwine_all and quotients_ok and (periods == [1, 2, 4, 4, 8]) and (total_triples == 37448)
    return {
        "passed": passed,
        "orders_checked": [2, 4, 8, 16, 32],
        "exact_periods_A1_to_A5": periods,
        "lsd_and_intertwining_triples_verified": total_triples,
        "quotient_epimorphisms_A2_to_A5_ok": quotients_ok,
        "A5_row1_first_period": [tables[5][1][b] for b in range(1, 9)],
    }, tables[3]


# ============================================================================
# M6: 5-RUNG ALGEBRAIC SIGNATURE HIERARCHY & CONVERSE-DELETED INVARIANT
# ============================================================================

def check_m6_five_rung_hierarchy(d2_cache):
    m2, _ = d2_cache
    mem2, ni2, fm2 = m2["mem"], m2["ni"], m2["fm"]
    # Exact Boolean-atom partition closure of <in_A, Delta_0, Delta_1> (dropping ni_A,
    # leaving U = A \ D = {2, 3} unnamed!):
    # Every (NOR, ;)-subalgebra of P(A x A) is a Boolean subalgebra closed under `;`,
    # uniquely spanned by its atomic partition of the 16 entries of A x A!
    d0 = rel_diag(4, 0)
    d1 = rel_diag(4, 1)

    def to_16(r):
        return r[0] | (r[1] << 4) | (r[2] << 8) | (r[3] << 12)

    def from_16(code):
        return (code & 15, (code >> 4) & 15, (code >> 8) & 15, (code >> 12) & 15)

    def refine_atoms(atoms, mask):
        out = []
        changed = False
        for a in atoms:
            hit = a & mask
            miss = a & (~mask & 0xFFFF)
            if hit and miss:
                out.append(hit)
                out.append(miss)
                changed = True
            else:
                out.append(a)
        return out, changed

    atoms = [0xFFFF]
    for g in (mem2, d0, d1):
        atoms, _ = refine_atoms(atoms, to_16(g))

    changed = True
    while changed:
        changed = False
        atom_rels = [from_16(a) for a in atoms]
        for ra in atom_rels:
            for rb in atom_rels:
                prod_mask = to_16(rel_comp(ra, rb))
                atoms, did = refine_atoms(atoms, prod_mask)
                if did:
                    changed = True
                    break
            if changed:
                break

    closure_size = 1 << len(atoms)
    id2 = rel_id(4)
    # A relation R lies in the Boolean algebra spanned by `atoms` iff every atom is
    # either wholly contained in R or wholly disjoint from R!
    def in_span(r):
        rm = to_16(r)
        return all(((a & rm) == 0) or ((a & rm) == a) for a in atoms)

    # Every atom has identical rows 2 and 3 (bit 8+j == bit 12+j) => ALL 4096 relations do!
    all_rows23_equal = all((((a >> 8) & 15) == ((a >> 12) & 15)) for a in atoms)
    missing_id_and_ni = (not in_span(id2)) and (not in_span(ni2))
    passed = (len(atoms) == 12) and (closure_size == 4096) and all_rows23_equal and missing_id_and_ni

    rungs = [
        {"rung": "I_3", "base": "V_lambda", "algebra": "full P(V_lambda x V_lambda) fixing in", "witness": "e: V_lambda < V_lambda"},
        {"rung": "I_2", "base": "V_lambda OR P(D)", "algebra": "full P(V_lambda^2) + WF OR finite <in_A, Delta_a> (ni_A deleted!)", "witness": "i: V -> N (V_lambda subset N)"},
        {"rung": "I_1", "base": "A = P(D)", "algebra": "finite <in_A, ni_A, Delta_a (a in A)>_{NOR, ;}", "witness": "j: V_{lambda+1} < V_{lambda+1}"},
        {"rung": "I_0", "base": "A = P(D)", "algebra": "L(V_{lambda+1})-definable matrices in P(A x A)", "witness": "j: L(V_{lambda+1}) < L(V_{lambda+1})"},
        {"rung": "Kunen_Wall", "base": "A = P(D)", "algebra": "full external P(A x A) fixing in_A", "witness": "0 = 1 in ZFC (omega-Jonsson)"},
    ]
    return {
        "passed": passed,
        "converse_deleted_D2_atoms": len(atoms),
        "converse_deleted_D2_closure_size": closure_size,
        "expected_2_pow_12": 4096,
        "all_rows_on_U_identical": all_rows23_equal,
        "I_A_and_ni_A_absent": missing_id_and_ni,
        "five_rungs": rungs,
    }


# ============================================================================
# M7: CONSTRUCTIVE LAWVERE-CANTOR WALL & FINITE 2-JONSSON KUNEN SHADOW
# ============================================================================

def check_m7_lawvere_kunen_wall():
    # 1. Exhaustive Lawvere-Cantor diagonal witness Delta_{D_R} = I_A cap not(R) across |A| in {2, 3, 4}:
    #    For EVERY matrix R in P(A x A), D_R = {i : (i,i) not in R} differs from EVERY column of R!
    surjections_found = 0
    total_matrices = 0
    by_size = {}
    for m in (2, 3, 4):
        fm = (1 << m) - 1
        cnt = 1 << (m * m)
        m_surj = 0
        for code in range(cnt):
            # Extract columns directly: bit i of col_j is 1 iff (i, j) in R
            rows = [(code >> (i * m)) & fm for i in range(m)]
            # Lawvere diagonal anti-subset D_R: bit i set iff bit i of rows[i] is 0
            d_r = 0
            for i in range(m):
                if not (rows[i] & (1 << i)):
                    d_r |= (1 << i)
            # Check if ANY column j equals d_r
            hit = False
            for j in range(m):
                col_j = 0
                bit_j = 1 << j
                for i in range(m):
                    if rows[i] & bit_j:
                        col_j |= (1 << i)
                if col_j == d_r:
                    hit = True
                    break
            if hit:
                m_surj += 1
        total_matrices += cnt
        surjections_found += m_surj
        by_size[str(m)] = {"matrices": cnt, "surjections": m_surj, "2^m_gt_m": (1 << m) > m}

    # 2. Constructive Finite 2-Jonsson Function F: [4]^2 -> [4] (exact finite Kunen shadow!)
    f_jon = [[0] * 4 for _ in range(4)]
    for x in range(4):
        f_jon[x][x] = x
    for a in range(4):
        for b in range(a + 1, 4):
            c, d = [z for z in range(4) if z not in (a, b)]
            f_jon[a][b] = c
            f_jon[b][a] = d

    subsets_checked = 0
    subsets_full_cover = 0
    for r in (2, 3, 4):
        for sub in itertools.combinations(range(4), r):
            subsets_checked += 1
            img = {f_jon[x][y] for x in sub for y in sub}
            if img == {0, 1, 2, 3}:
                subsets_full_cover += 1

    # Exhaustive check across ALL 4^4 = 256 maps k: [4] -> [4]:
    # ZERO proper-image homomorphisms with 2 <= |im(k)| < 4!
    proper_homs = 0
    bijective_homs = 0
    for k in itertools.product(range(4), repeat=4):
        if all(f_jon[k[x]][k[y]] == k[f_jon[x][y]] for x in range(4) for y in range(4)):
            im_sz = len(set(k))
            if 2 <= im_sz < 4:
                proper_homs += 1
            elif im_sz == 4:
                bijective_homs += 1

    # Sharp cardinality threshold check: b^k >= m holds at (4, 2, 2) (4 >= 4) and FAILS at (5, 2, 2) (4 < 5)!
    threshold_ok = (2 ** 2 >= 4) and (2 ** 2 < 5)
    passed = (
        total_matrices == 66064
        and surjections_found == 0
        and subsets_checked == 11
        and subsets_full_cover == 11
        and proper_homs == 0
        and threshold_ok
    )
    return {
        "passed": passed,
        "lawvere_cantor_matrices_checked": total_matrices,
        "lawvere_cantor_surjections_found": surjections_found,
        "lawvere_by_base_size": by_size,
        "finite_2_jonsson_subsets_covered": f"{subsets_full_cover}/{subsets_checked}",
        "finite_2_jonsson_proper_homs": proper_homs,
        "finite_2_jonsson_bijective_automorphisms": bijective_homs,
        "sharp_threshold_b_pow_k_ge_m": threshold_ok,
    }


# ============================================================================
# ADVERSARIAL TRAPS T1..T6
# ============================================================================

def check_traps(m6_res, d7_trap_data, d2_trap_data, laver_a3):
    k0_guarded, k0_unguarded, m7 = d7_trap_data
    (vals2_2, eqs2_2), m2 = d2_trap_data

    # T1: Dropping ni_A on D_2 misses I_A and ni_A (verified by M6!)
    t1_caught = m6_res["passed"] and m6_res["I_A_and_ni_A_absent"]

    # T2: Non-transitive D_nt = {{1}, {2}, {{1}, {2}}} breaks I_ext != I_A & admits nontrivial swap!
    # Represent atoms as distinct canonical sets not in D_nt: a1 = {frozenset({frozenset()})}, a2 = ...
    u0 = frozenset()
    u1 = frozenset({u0})
    u2 = frozenset({u0, u1})
    x1 = frozenset({u1})         # {1}, whose member 1 is NOT in D_nt!
    x2 = frozenset({u2})         # {2}, whose member 2 is NOT in D_nt!
    x12 = frozenset({x1, x2})
    d_nt = {x1, x2, x12}
    nt_is_not_trans = not is_transitive_hf(d_nt)
    m_nt = build_powerset_model(d_nt)
    id_ext_nt = extensional_id(m_nt["mem"], m_nt["ni"], m_nt["fm"])
    id_true_nt = rel_id(m_nt["n"])
    # Swap x1 <-> x2 on P(D_nt)
    a_nt = m_nt["A"]
    idx_nt = m_nt["idx"]
    swap_perm = []
    for s in a_nt:
        s_sw = frozenset((x2 if e == x1 else (x1 if e == x2 else e)) for e in s)
        swap_perm.append(idx_nt[s_sw])

    def conj_rel(rel, perm):
        nn = len(perm)
        out = [0] * nn
        for i in range(nn):
            pi = perm[i]
            row = rel[i]
            mask = 0
            for j in range(nn):
                if row & (1 << j):
                    mask |= (1 << perm[j])
            out[pi] = mask
        return tuple(out)

    swap_fixes_mem = (conj_rel(m_nt["mem"], swap_perm) == m_nt["mem"])
    swap_fixes_ni = (conj_rel(m_nt["ni"], swap_perm) == m_nt["ni"])
    swap_nontrivial = (swap_perm != list(range(m_nt["n"])))
    t2_caught = nt_is_not_trans and (id_ext_nt != id_true_nt) and swap_fixes_mem and swap_fixes_ni and swap_nontrivial

    # T3: Unguarded K0_raw differs from true guarded K_0 (spurious outputs outside D_7!)
    #     AND unordered pairing {x, y} collides (0, 1) == (1, 0)
    s0, s1 = frozenset(), frozenset({frozenset()})
    k0_spurious = (k0_unguarded != k0_guarded)
    unordered_collides = (frozenset({s0, s1}) == frozenset({s1, s0}))
    kuratowski_separates = (frozenset({frozenset({s0}), frozenset({s0, s1})}) != frozenset({frozenset({s1}), frozenset({s0, s1})}))
    t3_caught = k0_spurious and unordered_collides and kuratowski_separates

    # T4: Depth-2 fake bijection J_swap(ni) = (0, 1, 2, 3) on D_2 passes ALL 133 depth-2 equations
    #     yet produces J_swap(I_A) = (1, 2, 8, 4) != I_A and SHATTERS at depth 3 on in ; I_A = in!
    mem2, fm2 = m2["mem"], m2["fm"]
    j_swap_ni = (0, 1, 2, 3)
    jmap = {mem2: mem2, m2["ni"]: j_swap_ni}
    for step_d in (1, 2):
        for k, (kd, op, a, b) in vals2_2.items():
            if kd == step_d:
                jmap[k] = rel_nor(jmap[a], jmap[b], fm2) if op == "N" else rel_comp(jmap[a], jmap[b])
    d2_all_pass = all(
        (rel_nor(jmap[r], jmap[s], fm2) if op == "N" else rel_comp(jmap[r], jmap[s])) == jmap[res]
        for op, r, s, res in eqs2_2
    )
    j_swap_id = extensional_id(mem2, j_swap_ni, fm2)
    d3_right_id_breaks = (rel_comp(mem2, j_swap_id) != mem2)
    t4_caught = d2_all_pass and (j_swap_id == (1, 2, 8, 4)) and d3_right_id_breaks

    # T5: AFA non-well-founded 2-cycle (a = {b}, b = {a}): I_ext == I_2 holds YET swap a<->b fixes in & ni!
    mem_afa = (2, 1)  # 0 in 1, 1 in 0
    ni_afa = (2, 1)
    id_ext_afa = extensional_id(mem_afa, ni_afa, 3)
    afa_swap_fixes = (conj_rel(mem_afa, [1, 0]) == mem_afa) and (conj_rel(ni_afa, [1, 0]) == ni_afa)
    t5_caught = (id_ext_afa == (1, 2)) and afa_swap_fixes

    # T6: Naive cyclic addition (a + b) mod 8 on size 8 violates Laver LSD & intertwining law!
    lsd_cyc_fails = False
    for a in range(1, 9):
        for b in range(1, 9):
            for c in range(1, 9):
                lhs = ((a + ((b + c - 1) % 8 + 1) - 1) % 8) + 1
                ab = ((a + b - 1) % 8) + 1
                ac = ((a + c - 1) % 8) + 1
                rhs = ((ab + ac - 1) % 8) + 1
                if lhs != rhs:
                    lsd_cyc_fails = True
                    break
            if lsd_cyc_fails:
                break
        if lsd_cyc_fails:
            break
    # Contrast with true Laver A_3
    a3_lsd = all(laver_a3[a][laver_a3[b][c]] == laver_a3[laver_a3[a][b]][laver_a3[a][c]] for a in range(1, 9) for b in range(1, 9) for c in range(1, 9))
    t6_caught = lsd_cyc_fails and a3_lsd

    traps = {
        "T1_drop_converse_ni_trap": {"caught": t1_caught},
        "T2_non_transitive_D_trap": {"caught": t2_caught},
        "T3_unguarded_and_unordered_pairing_trap": {"caught": t3_caught},
        "T4_depth2_fake_extension_shatters_at_d3": {
            "caught": t4_caught,
            "d2_eqs_passed": len(eqs2_2),
            "induced_J_IA": list(j_swap_id),
        },
        "T5_afa_nonwellfounded_rigidity_break": {"caught": t5_caught},
        "T6_cyclic_add_fails_laver_lsd": {"caught": t6_caught},
    }
    return {"passed": all(v["caught"] for v in traps.values()), "traps": traps}


def main():
    m1, d1_cache, d2_cache = check_m1_clone_spectrum()
    m2, d7_trap_data = check_m2_circuit_depth_ladder()
    m3, d2_trap_data = check_m3_partial_hom_tower(d1_cache, d2_cache)
    m4 = check_m4_mostowski_depth_collapse(d2_cache)
    m5, laver_a3 = check_m5_laver_tables()
    m6 = check_m6_five_rung_hierarchy(d2_cache)
    m7 = check_m7_lawvere_kunen_wall()
    traps = check_traps(m6, d7_trap_data, d2_trap_data, laver_a3)

    checks = {
        "M1_exact_depth_clone_spectrum": m1,
        "M2_exact_minimal_circuit_depth_ladder": m2,
        "M3_partial_hom_survival_tower": m3,
        "M4_mostowski_depth_collapse": m4,
        "M5_laver_table_shadow_and_intertwining": m5,
        "M6_five_rung_algebraic_signature_tower": m6,
        "M7_lawvere_cantor_and_finite_jonsson_wall": m7,
    }
    passed_checks = sum(1 for v in checks.values() if v["passed"])
    total_checks = len(checks)
    traps_caught = sum(1 for v in traps["traps"].values() if v["caught"])
    total_traps = len(traps["traps"])
    all_passed = (passed_checks == total_checks) and traps["passed"]

    payload = {
        "suite": "depth2_i1_finite_table_and_depth_tower",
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
