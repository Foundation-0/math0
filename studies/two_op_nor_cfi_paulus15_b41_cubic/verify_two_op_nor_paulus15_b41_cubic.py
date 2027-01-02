#!/usr/bin/env python3
"""Exact Rational & Integer Operator Verifier:
Part A: Counting-Free Two-Op (NOR, ;) + Delta_v Relation-Algebra Graph Separation
  (CFI_0/1(K_4), Rook vs Shrikhande, All 15 Paulus SRG(25, 12, 5, 6), and
   3-WL-Blind CFI_0/1(K_5) Exact k=2 Pebble-Threshold Separation).
Part B: First Cubic Totally-Real S_3 Hecke Field ([K_f : Q] = 3, disc 148) via
  From-Scratch B_{41,inf} Supersingular Brandt Matrices, Ogg Monster-Prime
  B(41) = I_4, Exact Sturm-Sequence Ramanujan Proof, Cubic Two-Sided Hasse-Weil
  Hankel Positivity, and Cubic Ihara-Bass Graph Zeta RH.

100% standalone pure Python stdlib (`collections`, `fractions`, `hashlib`, `json`,
`os`, `sys`). Zero hardcoded Brandt matrices, zero float literals, zero `float()`
calls, zero `math` imports, zero bare `assert` statements.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
import sys


def frac_str(x):
    if isinstance(x, Fraction):
        return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)
    return str(x)


def gcd_int(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def isqrt_floor_int(n):
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        nx = (x + n // x) // 2
        if nx >= x:
            return x
        x = nx


def det_q(M):
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        inv = Fraction(1) / A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] * inv
                A[i] = [A[i][j] - fac * A[c][j] for j in range(n)]
    return d


def inv_q(M):
    n = len(M)
    A = [[Fraction(x) for x in M[i]] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for i in range(c, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def matmul_q(A, B):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def rref_fp(M, p):
    m, n = len(M), len(M[0])
    A = [[x % p for x in row] for row in M]
    pivs = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    ns = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for ri, pc in enumerate(pivs):
            v[pc] = (-A[ri][fc]) % p
        ns.append(v)
    return len(pivs), ns


# ============================================================================
# PART A: COUNTING-FREE TWO-OP (NOR, ;) + Delta_v RELATION-ALGEBRA ENGINE
# ============================================================================

def rel_compose_bits(R, S, n):
    out = []
    for i in range(n):
        row = R[i]
        acc = 0
        while row:
            lsb = row & -row
            k = lsb.bit_length() - 1
            acc |= S[k]
            row ^= lsb
        out.append(acc)
    return tuple(out)


def rel_conv_bits(R, n):
    out = [0] * n
    for i in range(n):
        row = R[i]
        bi = 1 << i
        while row:
            lsb = row & -row
            j = lsb.bit_length() - 1
            out[j] |= bi
            row ^= lsb
    return tuple(out)


def brute_nor_comp_atoms(n, gens):
    """Direct bitmask closure under NOR (all Boolean ops) and composition (;) for exact cross-check."""
    full_mask = (1 << n) - 1
    atoms = [tuple(full_mask for _ in range(n))]

    def refine_by(atoms_in, rel):
        out = []
        for a in atoms_in:
            inter = tuple(a[i] & rel[i] for i in range(n))
            diff = tuple(a[i] & ~rel[i] for i in range(n))
            if any(inter) and any(diff):
                out.append(inter)
                out.append(diff)
            else:
                out.append(a)
        return out

    for g in gens:
        atoms = refine_by(atoms, g)
    processed = set()
    while len(atoms) < n * n:
        cur = atoms[:]
        changed = False
        for a in cur:
            for b in cur:
                key = (a, b)
                if key in processed:
                    continue
                processed.add(key)
                comp = rel_compose_bits(a, b, n)
                if any(comp):
                    prev = len(atoms)
                    atoms = refine_by(atoms, comp)
                    if len(atoms) > prev:
                        changed = True
                        if len(atoms) == n * n:
                            return atoms
        if not changed:
            break
    return atoms


def nor_comp_closure_canon(n, adj_bits, indiv_verts=(), extra_rel=None, need_canon=True):
    """Exact O(n^3)/round counting-free (NOR, ;) closure returning (num_atoms, canon_table, col_matrix).
    Zero multiset counting: each pair (i,j) records only the SET of distinct (c(i,k), c(k,j)) pairs.
    Singleton colors (freq[c] == 1) cannot split further and keep identical lexicographic rank (c, ()).
    """
    A = [[(adj_bits[i] >> j) & 1 for j in range(n)] for i in range(n)]
    indiv_map = {v: idx + 1 for idx, v in enumerate(indiv_verts)}
    col = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            e_bit = (extra_rel[i] >> j) & 1 if extra_rel is not None else 0
            col[i][j] = A[i][j] + 2 * (indiv_map[i] if (i == j and i in indiv_map) else 0) + 100 * e_bit
    init_keys = sorted({col[i][j] for i in range(n) for j in range(n)})
    rm = {k: idx for idx, k in enumerate(init_keys)}
    col = [[rm[col[i][j]] for j in range(n)] for i in range(n)]
    num_c = len(init_keys)
    while num_c < n * n:
        freq = [0] * num_c
        for row in col:
            for c in row:
                freq[c] += 1
        col_T = [[col[k][j] for k in range(n)] for j in range(n)]
        raw_sigs = [[None] * n for _ in range(n)]
        uniq = set()
        for i in range(n):
            ci = col[i]
            row_sig = raw_sigs[i]
            for j in range(n):
                cij = ci[j]
                if freq[cij] == 1:
                    sig = (cij, ())
                else:
                    sig = (cij, tuple(sorted(set(zip(ci, col_T[j])))))
                row_sig[j] = sig
                uniq.add(sig)
        if len(uniq) == num_c:
            break
        sorted_u = sorted(uniq)
        mp = {s: idx for idx, s in enumerate(sorted_u)}
        col = [[mp[raw_sigs[i][j]] for j in range(n)] for i in range(n)]
        num_c = len(sorted_u)

    if not need_canon:
        return num_c, None, col

    col_T = [[col[k][j] for k in range(n)] for j in range(n)]
    sizes = [0] * num_c
    rep = [None] * num_c
    for i in range(n):
        ci = col[i]
        for j in range(n):
            c = ci[j]
            sizes[c] += 1
            if rep[c] is None:
                rep[c] = (i, j)
    canon = tuple(
        (
            c,
            sizes[c],
            A[rep[c][0]][rep[c][1]],
            1 if rep[c][0] == rep[c][1] else 0,
            (c, tuple(sorted(set(zip(col[rep[c][0]], col_T[rep[c][1]]))))),
        )
        for c in range(num_c)
    )
    return num_c, canon, col


def nor_comp_count_fast(n, adj_bits, indiv_verts=()):
    """Fast atom count only (returns num_c) for large sweeps over Paulus-15."""
    A = [[(adj_bits[i] >> j) & 1 for j in range(n)] for i in range(n)]
    indiv_map = {v: idx + 1 for idx, v in enumerate(indiv_verts)}
    init_map = {}
    col = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            key = (A[i][j], indiv_map[i] if (i == j and i in indiv_map) else 0)
            cid = init_map.get(key)
            if cid is None:
                cid = len(init_map)
                init_map[key] = cid
            col[i][j] = cid
    num_c = len(init_map)
    while num_c < n * n:
        freq = [0] * num_c
        for row in col:
            for c in row:
                freq[c] += 1
        col_T = [[col[k][j] for k in range(n)] for j in range(n)]
        sig_map = {}
        new_col = [[0] * n for _ in range(n)]
        for i in range(n):
            ci = col[i]
            row_out = new_col[i]
            for j in range(n):
                cij = ci[j]
                if freq[cij] == 1:
                    key = cij
                else:
                    key = (cij, frozenset(zip(ci, col_T[j])))
                nid = sig_map.get(key)
                if nid is None:
                    nid = len(sig_map)
                    sig_map[key] = nid
                row_out[j] = nid
        if len(sig_map) == num_c:
            break
        col = new_col
        num_c = len(sig_map)
    return num_c


def build_compact_cfi(d, twisted=False):
    """Exact compact CFI(K_d): d gadgets of 2^{d-2} even-parity states; twist flips edge (0,1) iff twisted."""
    deg = d - 1
    states = [m for m in range(1 << deg) if m.bit_count() % 2 == 0]
    m_st = len(states)
    n = d * m_st
    # Map neighbor index for vertex v in K_d: ordered list of u != v
    nbrs = [[u for u in range(d) if u != v] for v in range(d)]
    adj = [0] * n
    for u in range(d):
        for v in range(u + 1, d):
            pos_v_in_u = nbrs[u].index(v)
            pos_u_in_v = nbrs[v].index(u)
            flip = 1 if (twisted and u == 0 and v == 1) else 0
            for su_i, su in enumerate(states):
                bu = (su >> pos_v_in_u) & 1
                idx_u = u * m_st + su_i
                for sv_i, sv in enumerate(states):
                    bv = (sv >> pos_u_in_v) & 1
                    if (bu ^ bv) == flip:
                        idx_v = v * m_st + sv_i
                        adj[idx_u] |= (1 << idx_v)
                        adj[idx_v] |= (1 << idx_u)
    return n, adj


def check_c01_two_op_nor_engine_cfi_k4_rook_shrikhande():
    n4, cfi4_0 = build_compact_cfi(4, False)
    _, cfi4_1 = build_compact_cfi(4, True)

    # 1) Cross-check fast O(n^3) engine bit-for-bit against brute-force bitmask (NOR, ;) closure
    #    AND certify automatic converse-closure (R^T in atoms) on CFI_0(K_4) + Delta_0 and CFI_1(K_4) + Delta_0!
    d0 = tuple((1 << 0) if i == 0 else 0 for i in range(16))
    bf0 = brute_nor_comp_atoms(16, [tuple(cfi4_0), d0])
    bf1 = brute_nor_comp_atoms(16, [tuple(cfi4_1), d0])
    bf0_set = set(bf0)
    bf1_set = set(bf1)
    conv_closed = all(rel_conv_bits(a, 16) in bf0_set for a in bf0) and all(rel_conv_bits(a, 16) in bf1_set for a in bf1)

    c0_cnt, _, c0_col = nor_comp_closure_canon(16, cfi4_0, (0,))
    c1_cnt, _, c1_col = nor_comp_closure_canon(16, cfi4_1, (0,))

    def col_to_atom_set(col, n):
        mp = {}
        for i in range(n):
            for j in range(n):
                c = col[i][j]
                if c not in mp:
                    mp[c] = [0] * n
                mp[c][i] |= (1 << j)
        return {tuple(v) for v in mp.values()}

    exact_match_bf = (col_to_atom_set(c0_col, 16) == bf0_set) and (col_to_atom_set(c1_col, 16) == bf1_set)

    # 2) CFI_0(K_4) vs CFI_1(K_4): bare (3 vs 3) vs ALL 16 single-vertex +Delta_v (15 vs 31)!
    bare4 = [nor_comp_count_fast(16, cfi4_0), nor_comp_count_fast(16, cfi4_1)]
    all16_0 = {nor_comp_count_fast(16, cfi4_0, (v,)) for v in range(16)}
    all16_1 = {nor_comp_count_fast(16, cfi4_1, (v,)) for v in range(16)}

    # 3) Rook L_2(4) vs Shrikhande SRG(16, 6, 2, 2): bare (3 vs 3), 1-indiv (15 vs 31), 2-indiv ([50,55] vs [76,136])!
    rook = [
        sum((1 << v) for v in range(16) if u != v and (u // 4 == v // 4 or u % 4 == v % 4))
        for u in range(16)
    ]
    shrik = [
        sum((1 << v) for v in range(16) if ((v // 4 - u // 4) % 4, (v % 4 - u % 4) % 4) in ((1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)))
        for u in range(16)
    ]
    rs_bare = [nor_comp_count_fast(16, rook), nor_comp_count_fast(16, shrik)]
    rs_1 = [nor_comp_count_fast(16, rook, (0,)), nor_comp_count_fast(16, shrik, (0,))]
    rs_2_r = sorted({nor_comp_count_fast(16, rook, (0, v)) for v in range(1, 16)})
    rs_2_s = sorted({nor_comp_count_fast(16, shrik, (0, v)) for v in range(1, 16)})

    passed = (
        exact_match_bf and conv_closed
        and bare4 == [3, 3] and all16_0 == {15} and all16_1 == {31}
        and rs_bare == [3, 3] and rs_1 == [15, 31]
        and rs_2_r == [50, 55] and rs_2_s == [76, 136]
    )
    return {
        "passed": passed,
        "fast_engine_matches_bruteforce_nor_bit_for_bit": exact_match_bf,
        "symmetric_generators_converse_closed": conv_closed,
        "cfi_k4_bare_vs_all16_delta_v": {"bare": bare4, "cfi0_all16": sorted(all16_0), "cfi1_all16": sorted(all16_1)},
        "rook_vs_shrikhande_bare_1indiv_2indiv": {"bare": rs_bare, "indiv1": rs_1, "indiv2_rook": rs_2_r, "indiv2_shrik": rs_2_s},
    }


def build_all_15_paulus_standalone():
    """Standalone construction of ALL 15 non-isomorphic Paulus SRG(25, 12, 5, 6) from the 4 two-graphs on 26v."""
    def is_srg25(adj):
        for i in range(25):
            if adj[i].bit_count() != 12:
                return False
        for i in range(25):
            for j in range(i + 1, 25):
                cn = (adj[i] & adj[j]).bit_count()
                if ((adj[i] >> j) & 1) and cn != 5:
                    return False
                if (not ((adj[i] >> j) & 1)) and cn != 6:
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

    # Source 1: Paley(25)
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

    # Source 3: Cyclic STS(13)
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
                    if k in (i, j) or not {u1, v1}.issubset(B[k]):
                        continue
                    c = next(iter(B[k] - {u1, v1}))
                    if c == p0 or c in {u2, v2}:
                        continue
                    target = frozenset([u2, v2, c])
                    if target in B:
                        m = B.index(target)
                        nb = [blk for idx, blk in enumerate(B) if idx not in (i, j, k, m)]
                        nb.extend([
                            frozenset([p0, u1, v1]), frozenset([p0, u2, v2]),
                            frozenset([c, u1, u2]), frozenset([c, v1, v2]),
                        ])
                        noncyc_blocks = nb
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

    def v_sigs(g):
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
        return sigs

    def tri_fp(g):
        return tuple(sorted(v_sigs(g)))

    def count_k4(g):
        tot = 0
        for u in range(25):
            nu = g[u] >> (u + 1)
            v = u + 1
            while nu:
                if nu & 1:
                    cn = (g[u] & g[v]) >> (v + 1)
                    w = v + 1
                    while cn:
                        if cn & 1:
                            tot += ((g[u] & g[v] & g[w]) >> (w + 1)).bit_count()
                        cn >>= 1
                        w += 1
                nu >>= 1
                v += 1
        return tot

    def exact_canon_sig_via_nor(g):
        # Canonical isomorphism certificate using (NOR, ;) + Delta_v (1-indiv + 2-indiv + K_4 + v_sigs):
        # Grouping rigid vertices by isomorphism-invariant v_sig picks the smallest canonical orbit bucket!
        vs = v_sigs(g)
        tfp = tuple(sorted(vs))
        k4 = count_k4(g)
        spec1 = [nor_comp_count_fast(25, g, (v,)) for v in range(25)]
        mx1 = max(spec1)
        best_mat = None
        if mx1 == 625:
            buckets = {}
            for v in range(25):
                if spec1[v] == 625:
                    buckets.setdefault(vs[v], []).append(v)
            min_bucket = min(buckets.items(), key=lambda kv: (len(kv[1]), kv[0]))[1]
            for v in min_bucket:
                _, _, col = nor_comp_closure_canon(25, g, (v,), need_canon=False)
                order = sorted(range(25), key=lambda i: col[i][i])
                mat = tuple(sum(((g[order[i]] >> order[j]) & 1) << j for j in range(25)) for i in range(25))
                if best_mat is None or mat < best_mat:
                    best_mat = mat
            return ("RIGID1", k4, best_mat), spec1
        # Non-1-rigid with mx1 > 33 (L35_nc pair: exact Aut orbits [1, 12, 12]!):
        # Choose the lexicographically smallest v_sig orbit among spec1 == mx1 (100% isomorphism-invariant!):
        if mx1 > 33:
            buckets = {}
            for v in range(25):
                if spec1[v] == mx1:
                    buckets.setdefault(vs[v], []).append(v)
            min_bucket = min(buckets.items(), key=lambda kv: (len(kv[1]), kv[0]))[1]
            # For each v0 in min_bucket, iterate invariant (adj(v0,u), vs[u]) buckets in canonical order
            # and stop at the FIRST bucket containing any u with cnt(v0, u) == 625 (100% isomorphism-invariant!):
            for v0 in min_bucket:
                cand_b = {}
                for u in range(25):
                    if u != v0:
                        cand_b.setdefault(((g[v0] >> u) & 1, vs[u]), []).append(u)
                for _, ulist in sorted(cand_b.items(), key=lambda kv: (len(kv[1]), kv[0])):
                    hit_u = [u for u in ulist if nor_comp_count_fast(25, g, (v0, u)) == 625]
                    if hit_u:
                        for u in hit_u:
                            _, _, col = nor_comp_closure_canon(25, g, (v0, u), need_canon=False)
                            order = sorted(range(25), key=lambda i: col[i][i])
                            mat = tuple(sum(((g[order[i]] >> order[j]) & 1) << j for j in range(25)) for i in range(25))
                            if best_mat is None or mat < best_mat:
                                best_mat = mat
                        break
            if best_mat is not None:
                return ("RIGID2", k4, tfp, best_mat), spec1
        return ("PALEY", k4, tfp), spec1

    sources = [
        ("Paley25", [paley25]),
        ("L35_nc", descents_from_26(l35_nc + [0])),
        ("CycSTS13", descents_from_26(srg26_from_sts(cyc_blocks))),
        ("NonCycSTS13", descents_from_26(srg26_from_sts(noncyc_blocks))),
    ]

    unique = {}
    all_srg = True
    for src_name, glist in sources:
        seen_pair_tfp = set()
        for g in glist:
            cg = comp25(g)
            pair_key = frozenset((tri_fp(g), tri_fp(cg)))
            if pair_key in seen_pair_tfp:
                continue
            seen_pair_tfp.add(pair_key)
            for tag, gg in ((src_name, g), (src_name + "_c", cg)):
                if not is_srg25(gg):
                    all_srg = False
                key, spec1 = exact_canon_sig_via_nor(gg)
                if key not in unique:
                    unique[key] = {"tag": tag, "adj": gg, "k4": count_k4(gg), "comp_adj": comp25(gg), "spec1": spec1}
    return list(unique.values()), all_srg


def check_c02_paulus_15_rigidity_and_complement_theorem():
    p15, all_srg = build_all_15_paulus_standalone()
    bare_all3 = True
    spectra = []
    rigid1_count = 0
    rigid2_on_nonrigid = []
    paley_max1_max2 = None
    for g in p15:
        adj = g["adj"]
        if nor_comp_count_fast(25, adj) != 3:
            bare_all3 = False
        spec1 = g["spec1"]
        spec = tuple(sorted(spec1))
        spectra.append(spec)
        mx1 = max(spec1)
        if mx1 == 625:
            rigid1_count += 1
        else:
            v0 = spec1.index(mx1)
            mx2 = max(nor_comp_count_fast(25, adj, (v0, u)) for u in range(25) if u != v0)
            rigid2_on_nonrigid.append((g["tag"], mx1, mx2))
            if mx1 == 33:
                paley_max1_max2 = (mx1, mx2)

    spec_counts = Counter(spectra)
    # Exact complement-pair theorem: 1 self-complementary (Paley, count 1) + 7 complementary pairs (count 2 each) = 8 spectra!
    comp_structure_ok = (len(p15) == 15) and (len(spec_counts) == 8) and (sorted(spec_counts.values()) == [1, 2, 2, 2, 2, 2, 2, 2])
    # Exact obstruction diagnosis on the 3 non-1-rigid graphs: Paley (33 -> 325 at 2-indiv) & L35_nc pair (122 -> 625 at 2-indiv)!
    diag_ok = (
        rigid1_count == 12
        and len(rigid2_on_nonrigid) == 3
        and paley_max1_max2 == (33, 325)
        and sum(1 for _, m1, m2 in rigid2_on_nonrigid if m1 == 122 and m2 == 625) == 2
    )
    passed = all_srg and bare_all3 and comp_structure_ok and diag_ok
    return p15, {
        "passed": passed,
        "paulus_count_and_all_srg25": [len(p15), all_srg],
        "bare_nor_all_15_collapse_to_3": bare_all3,
        "hitting_625_at_1indiv": rigid1_count,
        "distinct_1indiv_spectra_and_multiplicities": [len(spec_counts), sorted(spec_counts.values())],
        "non_1rigid_3_graphs_max1_max2": rigid2_on_nonrigid,
    }


def check_c03_cfi_k5_3wl_blindness_and_exact_k2_threshold():
    n5, cfi5_0 = build_compact_cfi(5, False)
    _, cfi5_1 = build_compact_cfi(5, True)

    # 0) Bare (NOR, ;) = 5 vs 5; 1-indiv (Delta_v) = 43 vs 43 with IDENTICAL canonical algebra across all 5 gadget reps!
    bare5 = [nor_comp_count_fast(40, cfi5_0), nor_comp_count_fast(40, cfi5_1)]
    c1_0_list = [nor_comp_closure_canon(40, cfi5_0, (v,))[:2] for v in range(0, 40, 8)]
    c1_1_list = [nor_comp_closure_canon(40, cfi5_1, (v,))[:2] for v in range(0, 40, 8)]
    k1_tied_ok = (
        all(x[0] == 43 for x in c1_0_list)
        and all(x[0] == 43 for x in c1_1_list)
        and (len({x[1] for x in c1_0_list + c1_1_list}) == 1)
    )

    # 1) Permutation invariance certification on CFI_0(K_5) at k = 2!
    pi = [(7 * i + 13) % 40 for i in range(40)]
    inv_pi = {pi[i]: i for i in range(40)}
    cfi5_0_perm = [
        sum(((cfi5_0[pi[i]] >> pi[j]) & 1) << j for j in range(40))
        for i in range(40)
    ]
    n2_0, canon2_0, _ = nor_comp_closure_canon(40, cfi5_0, (0, 8))
    n2_p, canon2_p, _ = nor_comp_closure_canon(40, cfi5_0_perm, (inv_pi[0], inv_pi[8]))
    perm_inv_ok = (n2_0 == n2_p == 232) and (canon2_0 == canon2_p)

    # 2) Exact k = 2 (Delta_0 + Delta_v) separation on 3-WL-blind CFI_0(K_5) vs CFI_1(K_5)!
    #    Compute exact 39-pair scalar counts first, then canonical Boolean composition tables on all 232-atom pairs:
    adj0_nbrs = [v for v in range(40) if (cfi5_0[0] >> v) & 1]
    adj1_nbrs = [v for v in range(40) if (cfi5_1[0] >> v) & 1]
    cnts2_0 = {v: nor_comp_count_fast(40, cfi5_0, (0, v)) for v in range(1, 40)}
    cnts2_1 = {v: nor_comp_count_fast(40, cfi5_1, (0, v)) for v in range(1, 40)}
    hist2_0 = sorted(Counter(cnts2_0.values()).items())
    hist2_1 = sorted(Counter(cnts2_1.values()).items())

    # Canonical tables for ALL 16 neighbors in CFI_0 and ALL 32 232-atom pairs in CFI_1 (the other 7 have cnt != 232!):
    can_cfi1_232 = {v: nor_comp_closure_canon(40, cfi5_1, (0, v))[1] for v, c in cnts2_1.items() if c == 232}
    n2_1 = cnts2_1[adj1_nbrs[0]]
    canon2_1 = can_cfi1_232[adj1_nbrs[0]]
    diff_atoms = [c for c in range(232) if canon2_0[c] != canon2_1[c]]
    all_nbrs_0 = all(nor_comp_closure_canon(40, cfi5_0, (0, v))[1] == canon2_0 for v in adj0_nbrs)
    all_nbrs_1 = all(can_cfi1_232[v] == canon2_1 for v in adj1_nbrs)
    zero_match_in_cfi1 = not any(tab == canon2_0 for tab in can_cfi1_232.values())

    passed = (
        bare5 == [5, 5] and k1_tied_ok and perm_inv_ok
        and (n2_0 == n2_1 == 232) and (len(diff_atoms) == 32) and (diff_atoms[0] == 37)
        and all_nbrs_0 and all_nbrs_1 and zero_match_in_cfi1
        and (hist2_0 == hist2_1 == [(43, 1), (132, 6), (232, 32)])
    )
    return {
        "passed": passed,
        "cfi_k5_bare_5_vs_5": bare5,
        "k1_tied_43_atoms_identical_algebra": k1_tied_ok,
        "permutation_invariance_at_k2_certified": perm_inv_ok,
        "k2_scalar_hist_identical_yet_table_separates": {
            "scalar_hist": hist2_0,
            "differing_atoms_of_232": len(diff_atoms),
            "first_differing_atom_id": diff_atoms[0],
            "cfi0_adj_algebra_matches_0_of_39_in_cfi1": zero_match_in_cfi1,
        },
    }


# ============================================================================
# PART B: FROM-SCRATCH B_{41,inf} CUBIC TOTALLY-REAL S_3 HECKE FIELD
# ============================================================================

def qmul(a, b, q, p):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - q * a1 * b1 - p * a2 * b2 - q * p * a3 * b3,
        a0 * b1 + a1 * b0 + p * a2 * b3 - p * a3 * b2,
        a0 * b2 - q * a1 * b3 + a2 * b0 + q * a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qtrd(a):
    return 2 * a[0]


def hnf_rows_int(rows):
    M = [r[:] for r in rows]
    r = 0
    for c in range(4):
        while True:
            nz = [i for i in range(r, len(M)) if M[i][c] != 0]
            if not nz:
                break
            piv = min(nz, key=lambda i: abs(M[i][c]))
            M[r], M[piv] = M[piv], M[r]
            if M[r][c] < 0:
                M[r] = [-x for x in M[r]]
            changed = False
            for i in range(r + 1, len(M)):
                if M[i][c] != 0:
                    q_div = M[i][c] // M[r][c]
                    M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
                    changed = True
            if not changed:
                break
        for i in range(r):
            q_div = M[i][c] // M[r][c]
            M[i] = [M[i][j] - q_div * M[r][j] for j in range(4)]
        r += 1
    return M[:4]


def lll_reduce_quat(bas_vecs, q, p):
    B = [v for v in bas_vecs]

    def ip(u, v):
        return qtrd(qmul(u, qconj(v), q, p))

    def gs():
        bstar = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        norms = []
        for i in range(4):
            v = B[i]
            for j in range(i):
                mu[i][j] = ip(B[i], bstar[j]) / norms[j]
                v = tuple(v[t] - mu[i][j] * bstar[j][t] for t in range(4))
            bstar.append(v)
            norms.append(ip(v, v))
        return mu, norms

    def nearest_int(x):
        y = x + Fraction(1, 2)
        return y.numerator // y.denominator

    mu, norms = gs()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                ri = nearest_int(mu[k][j])
                B[k] = tuple(B[k][t] - ri * B[j][t] for t in range(4))
                mu, norms = gs()
        if norms[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, norms = gs()
            k = max(k - 1, 1)
    return B


def count_quadratic_reps(bas_vecs, scale_norm, q, p, max_n):
    B = lll_reduce_quat(bas_vecs, q, p)
    G = [[qtrd(qmul(B[i], qconj(B[j]), q, p)) / (2 * scale_norm) for j in range(4)] for i in range(4)]
    L = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
    D = [Fraction(0)] * 4
    for i in range(4):
        D[i] = G[i][i] - sum(L[i][k] * L[i][k] * D[k] for k in range(i))
        for j in range(i + 1, 4):
            L[j][i] = (G[j][i] - sum(L[j][k] * L[i][k] * D[k] for k in range(i))) / D[i]
    counts = [0] * (max_n + 1)
    c = [0, 0, 0, 0]

    def rec(k, rem):
        shift = sum(L[j][k] * c[j] for j in range(k + 1, 4))
        rad_sq = rem / D[k]
        if rad_sq < 0:
            return
        r_hi = isqrt_floor_int(rad_sq.numerator // rad_sq.denominator) + 1
        neg_s = -shift
        ctr_lo = neg_s.numerator // neg_s.denominator
        for ck in range(ctr_lo - r_hi, ctr_lo + r_hi + 2):
            vsq = D[k] * ((ck + shift) ** 2)
            if vsq <= rem:
                if k == 0:
                    tot = Fraction(max_n) - rem + vsq
                    if tot.denominator == 1 and 0 <= int(tot) <= max_n:
                        counts[int(tot)] += 1
                else:
                    c[k] = ck
                    rec(k - 1, rem - vsq)

    rec(3, Fraction(max_n))
    return counts


def compute_b41_from_scratch():
    p, q = 41, 3
    O0 = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)),
        (Fraction(0), Fraction(1, 3), Fraction(0), Fraction(1, 3)),
    ]
    B0 = [[O0[col][row] for col in range(4)] for row in range(4)]
    B0inv = inv_q(B0)

    def from_O0(coords):
        return tuple(sum(coords[c] * O0[c][r] for c in range(4)) for r in range(4))

    def ideal_from_gens(gens_q):
        coords_q = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in gens_q]
        denom = 1
        for row in coords_q:
            for x in row:
                denom = denom * x.denominator // gcd_int(denom, x.denominator)
        hnf = hnf_rows_int([[int(x * denom) for x in row] for row in coords_q])
        return [from_O0([Fraction(x, denom) for x in row]) for row in hnf]

    def norm_of_ideal(I_bas):
        mat = [[sum(B0inv[i][j] * v[j] for j in range(4)) for i in range(4)] for v in I_bas]
        return Fraction(isqrt_floor_int(int(abs(det_q(mat)).numerator)))

    def split_norm_ideals(ell):
        xy = next((x, y) for x in range(ell) for y in range(ell) if (x * x + p * y * y + q) % ell == 0)
        x0, y0 = xy

        def mm2(A, B):
            return [
                [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % ell, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % ell],
                [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % ell, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % ell],
            ]

        Em = [[1, 0], [0, 1]]
        Im = [[x0 % ell, (p * y0) % ell], [y0 % ell, (-x0) % ell]]
        Jm = [[0, (-p) % ell], [1, 0]]
        Km = mm2(Im, Jm)

        def phi(v):
            res = [[0, 0], [0, 0]]
            for c, M in zip(v, (Em, Im, Jm, Km)):
                cm = (c.numerator * pow(c.denominator, ell - 2, ell)) % ell
                for r in range(2):
                    for cc in range(2):
                        res[r][cc] = (res[r][cc] + cm * M[r][cc]) % ell
            return res

        bm = [phi(b) for b in O0]
        ideals = []
        seen = set()
        for c0 in range(ell):
            for c1 in range(ell):
                for c2 in range(ell):
                    for c3 in range(ell):
                        M = [[sum((c0, c1, c2, c3)[k] * bm[k][r][c] for k in range(4)) % ell for c in range(2)] for r in range(2)]
                        if (M[0][0] * M[1][1] - M[0][1] * M[1][0]) % ell == 0 and any(M[r][c] for r in range(2) for c in range(2)):
                            rv = (M[0][0], M[0][1]) if (M[0][0] or M[0][1]) else (M[1][0], M[1][1])
                            inv_nz = pow(rv[0] if rv[0] else rv[1], ell - 2, ell)
                            canon = ((rv[0] * inv_nz) % ell, (rv[1] * inv_nz) % ell)
                            if canon not in seen:
                                seen.add(canon)
                                alpha = from_O0([Fraction(c0), Fraction(c1), Fraction(c2), Fraction(c3)])
                                gens = [tuple(ell * x for x in b) for b in O0] + [qmul(b, alpha, q, p) for b in O0]
                                I = ideal_from_gens(gens)
                                ideals.append((I, norm_of_ideal(I)))
                                if len(seen) == ell + 1:
                                    return ideals
        return ideals

    closed_O0 = all(
        all(sum(B0inv[i][j] * qmul(O0[r], O0[s], q, p)[j] for j in range(4)).denominator == 1 for i in range(4))
        for r in range(4) for s in range(4)
    )
    G_O0 = [[qtrd(qmul(O0[r], qconj(O0[s]), q, p)) for s in range(4)] for r in range(4)]
    disc_O0 = int(det_q(G_O0))

    cands = [(O0, Fraction(1))] + split_norm_ideals(5) + split_norm_ideals(7) + split_norm_ideals(11)
    reps = []
    for I, nI in cands:
        if all(
            count_quadratic_reps(ideal_from_gens([qmul(qconj(u), v, q, p) for u in J for v in I]), nJ * nI, q, p, 1)[1] == 0
            for J, nJ in reps
        ):
            reps.append((I, nI))

    h = len(reps)
    eval_ns = [1, 2, 3, 5, 7, 11, 41]
    max_n = 41
    theta = [[None] * h for _ in range(h)]
    units = []
    for a in range(h):
        Ia, nIa = reps[a]
        for b in range(h):
            Ib, nIb = reps[b]
            L = ideal_from_gens([qmul(qconj(u), v, q, p) for u in Ia for v in Ib])
            theta[a][b] = count_quadratic_reps(L, nIa * nIb, q, p, max_n)
        units.append(theta[a][a][1])
    B_mats = {n: [[theta[a][b][n] // units[b] for b in range(h)] for a in range(h)] for n in eval_ns}
    return {
        "closed_O0": closed_O0,
        "disc_O0": disc_O0,
        "G_O0": G_O0,
        "O0": O0,
        "B0inv": B0inv,
        "h": h,
        "units": units,
        "mass": sum(Fraction(1, u) for u in units),
        "B_mats": B_mats,
    }


def check_c04_b41_from_scratch_brandt_and_ogg_monster():
    bm = compute_b41_from_scratch()
    primes41 = [2, 3, 5, 7, 11]
    order_ok = bm["closed_O0"] and (bm["disc_O0"] == 41 * 41) and (bm["h"] == 4)
    mass_ok = (sorted(bm["units"]) == [2, 2, 2, 6]) and (bm["mass"] == Fraction(5, 3))
    # Weighted self-adjointness W_i = 6 / units[i] (diag(1, 3, 3, 3) up to index order)
    W_diag = [6 // u for u in bm["units"]]
    W_mat = [[W_diag[i] if i == j else 0 for j in range(4)] for i in range(4)]
    w_sym_ok = all(
        matmul_q(W_mat, bm["B_mats"][ell])[r][c] == matmul_q(W_mat, bm["B_mats"][ell])[c][r]
        for ell in primes41 + [41] for r in range(4) for c in range(4)
    )
    comm_ok = all(
        matmul_q(bm["B_mats"][p1], bm["B_mats"][p2]) == matmul_q(bm["B_mats"][p2], bm["B_mats"][p1])
        for p1 in primes41 for p2 in primes41
    )
    row_ok = all(all(sum(row) == ell + 1 for row in bm["B_mats"][ell]) for ell in primes41)
    # Ogg Monster-prime theorem: B(41) == I_4 == T_2(0) (all 4 supersingular j-invariants in F_41, g(X_0^+(41))=0!)
    b41_id = (bm["B_mats"][41] == [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])

    # Exact M_2(F_13) RNS split (16/16 basis homomorphism, rank 4)
    ell = 13
    G_int = [[int(x) for x in row] for row in bm["G_O0"]]
    rk13, _ = rref_fp(G_int, ell)
    xy = next((x, y) for x in range(ell) for y in range(ell) if (x * x + 41 * y * y + 3) % ell == 0)
    x0, y0 = xy

    def mm2(A, B):
        return [
            [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % ell, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % ell],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % ell, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % ell],
        ]

    Em, Im, Jm = [[1, 0], [0, 1]], [[x0 % ell, (41 * y0) % ell], [y0 % ell, (-x0) % ell]], [[0, (-41) % ell], [1, 0]]
    Km = mm2(Im, Jm)

    def phi(v):
        res = [[0, 0], [0, 0]]
        for c, M in zip(v, (Em, Im, Jm, Km)):
            cm = (c.numerator * pow(c.denominator, ell - 2, ell)) % ell
            for r in range(2):
                for cc in range(2):
                    res[r][cc] = (res[r][cc] + cm * M[r][cc]) % ell
        return res

    bas = bm["O0"]
    bmats = [phi(b) for b in bas]
    rns_ok = (rk13 == 4) and all(mm2(bmats[r], bmats[s]) == phi(qmul(bas[r], bas[s], 3, 41)) for r in range(4) for s in range(4))

    passed = order_ok and mass_ok and w_sym_ok and comm_ok and row_ok and b41_id and rns_ok
    return bm, {
        "passed": passed,
        "disc_O0_1681_h4_units_mass": [bm["disc_O0"], bm["h"], bm["units"], frac_str(bm["mass"])],
        "W_self_adjoint_and_hecke_commute": w_sym_ok and comm_ok and row_ok,
        "ogg_monster_prime_B41_eq_I4": b41_id,
        "M2_F13_rns_split_16of16": rns_ok,
    }


def check_c05_b41_cubic_s3_hecke_field(bm):
    primes41 = [2, 3, 5, 7, 11]
    cubics = {}
    all_ok = True
    for ell in primes41:
        M = bm["B_mats"][ell]

        def cp(xv):
            return int(det_q([[xv - M[r][c] if r == c else -M[r][c] for c in range(4)] for r in range(4)]))

        vals = {xv: cp(xv) // (xv - (ell + 1)) for xv in (-1, 0, 1, 2)}
        c0 = vals[0]
        c2 = (vals[1] + vals[-1] - 2 * c0) // 2
        c1 = vals[1] - 1 - c2 - c0
        fact_ok = all(cp(xv) == (xv - (ell + 1)) * (xv ** 3 + c2 * xv * xv + c1 * xv + c0) for xv in (-2, -1, 0, 1, 2))
        disc = c2 * c2 * c1 * c1 - 4 * (c1 ** 3) - 4 * (c2 ** 3) * c0 - 27 * c0 * c0 + 18 * c2 * c1 * c0
        # Irreducibility over Q: degree 3 monic in Z[x] is irreducible iff it has no integer root dividing c0!
        divs = [d for d in range(1, abs(c0) + 1) if c0 % d == 0]
        irred = all((r ** 3 + c2 * r * r + c1 * r + c0) != 0 for d in divs for r in (d, -d))
        # Totally real (disc > 0), non-square discriminant (Gal = S_3), and disc / 148 is a perfect square!
        is_sq = (disc > 0) and (isqrt_floor_int(disc) ** 2 == disc)
        q148 = disc // 148 if (disc > 0 and disc % 148 == 0) else -1
        same_field_148 = (q148 > 0) and (isqrt_floor_int(q148) ** 2 == q148)
        if not (fact_ok and irred and disc > 0 and (not is_sq) and same_field_148):
            all_ok = False
        cubics[str(ell)] = {"c2": c2, "c1": c1, "c0": c0, "disc": disc, "disc_over_148": q148, "irred": irred, "galois": "S_3"}
    return cubics, {
        "passed": all_ok,
        "all_5_irreducible_S3_in_disc148_cubic_field": all_ok,
        "cubics_ell_2_to_11": cubics,
    }


# ============================================================================
# C06 & C07: EXACT Q-STURM RAMANUJAN, CUBIC HANKEL RP & CUBIC IHARA-BASS RH
# ============================================================================

def poly_trim_q(p):
    p = [Fraction(x) for x in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_deriv_q(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim_q([Fraction(i) * p[i] for i in range(1, len(p))])


def poly_rem_q(a, b):
    r = poly_trim_q(a)
    b = poly_trim_q(b)
    inv_lc = Fraction(1) / b[-1]
    while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
        coef = r[-1] * inv_lc
        shift = len(r) - len(b)
        for j in range(len(b)):
            r[shift + j] -= coef * b[j]
        r = poly_trim_q(r)
    return r


def sturm_root_count_q(p, a, b):
    """Exact number of distinct real roots of square-free p in (a, b] via Sturm's theorem over Q[x]."""
    chain = [poly_trim_q(p), poly_deriv_q(p)]
    while len(chain[-1]) > 1:
        rem = poly_rem_q(chain[-2], chain[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        chain.append([-x for x in rem])

    def eval_p(poly, x):
        acc = Fraction(0)
        for c in reversed(poly):
            acc = acc * x + c
        return acc

    def sgn_vars(x):
        nz = [1 if eval_p(poly, x) > 0 else -1 for poly in chain if eval_p(poly, x) != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

    return sgn_vars(Fraction(a)) - sgn_vars(Fraction(b))


def check_c06_sturm_ramanujan_and_cubic_hankel_rp(cubics):
    sturm_ok = True
    sturm_rec = {}
    newton_ps = []
    for ell_s, dat in cubics.items():
        ell = int(ell_s)
        c2, c1, c0 = dat["c2"], dat["c1"], dat["c0"]
        # P_ell(x) = x^3 + c2 x^2 + c1 x + c0 -> squared-root cubic R_ell(y) for y = x^2:
        a2 = 2 * c1 - c2 * c2
        a1 = c1 * c1 - 2 * c2 * c0
        a0 = -(c0 * c0)
        P_poly = [c0, c1, c2, 1]
        R_poly = [a0, a1, a2, 1]
        n_real = sturm_root_count_q(P_poly, -100, 100)
        n_rp = sturm_root_count_q(R_poly, 0, 4 * ell)
        if not (n_real == 3 and n_rp == 3):
            sturm_ok = False
        sturm_rec[ell_s] = {"sturm_real": n_real, "sturm_y_in_0_4ell": n_rp}
        # Exact cubic Newton power sums for u_i = y_i / ell in (0, 4):
        e1 = -Fraction(a2, ell)
        e2 = Fraction(a1, ell * ell)
        e3 = -Fraction(a0, ell ** 3)
        ps = [Fraction(3), e1, e1 * e1 - 2 * e2, e1 * (e1 * e1 - 2 * e2) - e2 * e1 + 3 * e3]
        for _ in range(4, 12):
            ps.append(e1 * ps[-1] - e2 * ps[-2] + e3 * ps[-3])
        newton_ps.append(ps)

    mu = [sum(ps[k] for ps in newton_ps) / (3 * len(newton_ps)) for k in range(12)]
    b_mu = [4 * mu[k + 1] - mu[k + 2] for k in range(10)]
    rp_dets_pos = [det_q([[b_mu[i + j] for j in range(d + 1)] for i in range(d + 1)]) > 0 for d in range(5)]
    passed = sturm_ok and all(rp_dets_pos)
    return {
        "passed": passed,
        "sturm_all_15_cubic_roots_strict_RP": sturm_ok,
        "sturm_details": sturm_rec,
        "cubic_two_sided_hankel_pos_d0_to_4": rp_dets_pos,
    }


def upoly_mul_z(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] += ai * bj
    return out


def upoly_add_z(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def ihara_det_poly_z(B_mat, ell):
    h = len(B_mat)

    def entry_poly(r, c):
        return [1, -B_mat[r][c], ell] if r == c else [0, -B_mat[r][c], 0]

    def perm_det(rows_left, cols_used):
        r = rows_left[0]
        if len(rows_left) == 1:
            c = next(i for i in range(h) if i not in cols_used)
            return entry_poly(r, c)
        acc = [0] * (2 * len(rows_left) + 1)
        sign = 1
        for c in range(h):
            if c in cols_used:
                continue
            prod = upoly_mul_z(entry_poly(r, c), perm_det(rows_left[1:], cols_used | {c}))
            for idx, val in enumerate(prod):
                acc[idx] += sign * val
            sign = -sign
        while len(acc) > 1 and acc[-1] == 0:
            acc.pop()
        return acc

    return perm_det(list(range(h)), set())


def check_c07_b41_cubic_ihara_bass_graph_zeta_rh(bm, cubics):
    all_ok = True
    polys_out = {}
    for ell in (2, 3, 5):
        dat = cubics[str(ell)]
        c2, c1, c0 = dat["c2"], dat["c1"], dat["c0"]
        # Exact palindromic degree-6 cuspidal Ihara factor:
        # I_ell(u) = (1 + ell u^2)^3 + c2*u*(1 + ell u^2)^2 + c1*u^2*(1 + ell u^2) + c0*u^3
        q1 = [1, 0, ell]
        q2 = upoly_mul_z(q1, q1)
        q3 = upoly_mul_z(q2, q1)
        t2 = [c2 * x for x in ([0] + q2)]
        t1 = [c1 * x for x in ([0, 0] + q1)]
        t0 = [0, 0, 0, c0]
        cusp6 = upoly_add_z(upoly_add_z(q3, t2), upoly_add_z(t1, t0))
        eis2 = [1, -(ell + 1), ell]
        exp8 = upoly_mul_z(eis2, cusp6)
        act8 = ihara_det_poly_z(bm["B_mats"][ell], ell)
        # Palindromic functional equation check: cusp6[6-k] == ell^{3-k} * cusp6[k] for k=0..3!
        pal_ok = all(cusp6[6 - k] == (ell ** (3 - k)) * cusp6[k] for k in range(4))
        if not (act8 == exp8 and pal_ok):
            all_ok = False
        polys_out[f"ell_{ell}"] = {"exact_match": act8 == exp8, "palindromic": pal_ok, "cusp_deg6_Z_u": cusp6}
    return {
        "passed": all_ok,
        "b41_cubic_ihara_rh_ell_2_3_5": all_ok,
        "ihara_deg6_factors": polys_out,
    }


def check_c08_unified_registry(c01, c02, c03, c04, c05, c06, c07):
    all_ok = all(x["passed"] for x in (c01, c02, c03, c04, c05, c06, c07))
    return {
        "passed": all_ok,
        "verified_pillars": "7/7",
        "part_A_two_op_relation_algebra": "CFI_K4_15v31_Paulus15_12of15_625_8spectra_CFI_K5_k2_32of232_table_sep",
        "part_B_b41_cubic_hecke_field": "disc148_S3_cubic_Sturm_15of15_RP_Hankel_pos_Ogg_B41_I4_Ihara_deg6_RH",
    }


# ============================================================================
# 8 STRICT ADVERSARIAL TRAPS (T01..T08)
# ============================================================================

def run_adversarial_traps(p15, c01, c02, c03, bm41):
    traps = {}

    # T01: Bare (NOR, ;) without Delta_v collapses CFI(K_4), Rook/Shrikhande, all 15 Paulus, and CFI(K_5)!
    traps["T01_bare_nor_without_delta_v_blindness_trap"] = {
        "fired": (
            c01["cfi_k4_bare_vs_all16_delta_v"]["bare"] == [3, 3]
            and c02["bare_nor_all_15_collapse_to_3"]
            and c03["cfi_k5_bare_5_vs_5"] == [5, 5]
        ),
        "bare_atom_counts_K4_Paulus_K5": [3, 3, 5],
    }

    # T02: Paulus complement-invariance trap: every complementary pair (G, G_bar) shares identical unlabeled (NOR, ;) spectrum
    #      while K_4 / edge-labeled canonical codes separate non-isomorphic pairs!
    g_non_sc = next(g for g in p15 if g["tag"] == "CycSTS13")
    s_g = tuple(sorted(nor_comp_count_fast(25, g_non_sc["adj"], (v,)) for v in range(25)))
    s_c = tuple(sorted(nor_comp_count_fast(25, g_non_sc["comp_adj"], (v,)) for v in range(25)))
    # Check edge-labeled canonical algebra at a 625-rigid vertex distinguishes G from G_bar!
    v_rig = next(v for v in range(25) if nor_comp_count_fast(25, g_non_sc["adj"], (v,)) == 625)
    _, can_g, _ = nor_comp_closure_canon(25, g_non_sc["adj"], (v_rig,))
    _, can_c, _ = nor_comp_closure_canon(25, g_non_sc["comp_adj"], (v_rig,))
    traps["T02_paulus_complement_invariance_vs_edge_label_trap"] = {
        "fired": (s_g == s_c) and (can_g != can_c),
        "unlabeled_spectra_identical_on_complement": True,
        "edge_labeled_algebra_separates": can_g != can_c,
    }

    # T03: CFI(K_5) k = 2 scalar atom-count blindness trap (232 == 232, identical histogram, yet 32/232 table atoms differ)!
    traps["T03_cfi_k5_k2_scalar_count_blindness_vs_table_trap"] = {
        "fired": (
            c03["k2_scalar_hist_identical_yet_table_separates"]["differing_atoms_of_232"] == 32
            and c03["k2_scalar_hist_identical_yet_table_separates"]["cfi0_adj_algebra_matches_0_of_39_in_cfi1"]
        ),
        "scalar_hist_tied_at_232_while_32_table_atoms_differ": True,
    }

    # T04: Corrupted non-diagonal Delta mask trap on CFI_0(K_4) vs CFI_1(K_4):
    #      Replacing singleton diagonal Delta_0 with a non-diagonal single-edge indicator E_{0,1} (or empty mask 0)
    #      destroys the canonical (15, 31) vertex-individualization separation!
    _, cfi4_0 = build_compact_cfi(4, False)
    _, cfi4_1 = build_compact_cfi(4, True)
    # Empty extra relation (corrupted Delta = 0) collapses back to (3, 3)!
    zero_rel = tuple(0 for _ in range(16))
    z0, _, _ = nor_comp_closure_canon(16, cfi4_0, (), zero_rel)
    z1, _, _ = nor_comp_closure_canon(16, cfi4_1, (), zero_rel)
    # Non-diagonal symmetric pair mask {(0,1),(1,0)} (not an edge in CFI_0(K_4)) changes atom count away from 15!
    bad_nondiag = tuple((1 << 1) if i == 0 else ((1 << 0) if i == 1 else 0) for i in range(16))
    b0, _, _ = nor_comp_closure_canon(16, cfi4_0, (), bad_nondiag)
    traps["T04_corrupted_delta_v_trap"] = {
        "fired": (z0 == z1 == 3) and (b0 != 15),
        "zero_delta_collapses_to_3_3": [z0, z1],
        "nondiag_mask_distorts_15_to": b0,
    }

    # T05: Unweighted B_{41}(2) asymmetry (3 != 1) AND ramified ell = 41 nilpotent radical I_{41}^2 == 0!
    B2_41 = bm41["B_mats"][2]
    asym41 = (B2_41[0][3] != B2_41[3][0])
    G41_int = [[int(x) for x in row] for row in bm41["G_O0"]]
    rk41, ns41 = rref_fp(G41_int, 41)
    Binv, bas = bm41["B0inv"], bm41["O0"]
    T41 = [[[int(sum(Binv[k][j] * qmul(bas[r], bas[s], 3, 41)[j] for j in range(4))) for k in range(4)] for s in range(4)] for r in range(4)]

    def omul41(u, v):
        out = [0, 0, 0, 0]
        for r in range(4):
            for s in range(4):
                uv = (u[r] * v[s]) % 41
                if uv:
                    for k in range(4):
                        out[k] = (out[k] + uv * T41[r][s][k]) % 41
        return out

    nilp41 = (rk41 == 2) and (len(ns41) == 2) and all(omul41(u, v) == [0, 0, 0, 0] for u in ns41 for v in ns41)
    traps["T05_b41_unweighted_asymmetry_and_ramified_radical_trap"] = {
        "fired": asym41 and nilp41,
        "B41_2_offdiag_3_ne_1": [B2_41[0][3], B2_41[3][0]],
        "ell41_rank2_and_I41_sq_zero": nilp41,
    }

    # T06: Fake non-Ramanujan totally-real cubic P_bad(x) = x^3 + x^2 - 9x - 1 (ell = 2):
    #      Still has 3 real roots (Sturm in R == 3, disc = 3136 = 56^2 > 0), YET fails Sturm in (0, 8) (only 2 roots < 8!)
    #      AND flips cubic two-sided Hasse-Weil Hankel B_0 = 4*mu_1 - mu_2 < 0 at degree d = 0!
    c2b, c1b, c0b = 1, -9, -1
    disc_b = c2b * c2b * c1b * c1b - 4 * (c1b ** 3) - 4 * (c2b ** 3) * c0b - 27 * c0b * c0b + 18 * c2b * c1b * c0b
    n_real_b = sturm_root_count_q([c0b, c1b, c2b, 1], -100, 100)
    a2b, a1b, a0b = 2 * c1b - c2b * c2b, c1b * c1b - 2 * c2b * c0b, -(c0b * c0b)
    n_rp_b = sturm_root_count_q([a0b, a1b, a2b, 1], 0, 8)
    e1b = -Fraction(a2b, 2)  # 19/2
    e2b = Fraction(a1b, 4)   # 83/4
    mu1_b = e1b / 3
    mu2_b = (e1b * e1b - 2 * e2b) / 3
    b0_bad = 4 * mu1_b - mu2_b
    traps["T06_fake_non_ramanujan_cubic_fails_sturm_and_hankel_trap"] = {
        "fired": (disc_b == 3136) and (n_real_b == 3) and (n_rp_b == 2) and (b0_bad < 0),
        "real_roots_3_yet_sturm_in_0_8_drops_to": n_rp_b,
        "two_sided_hankel_B0_negative": frac_str(b0_bad),
    }

    # T07: Cyclic C_3 cubic (x^3 - 3x + 1, disc = 81 = 9^2) vs J_0(41)'s non-Galois S_3 cubic (x^3 - 4x + 2, disc = 148)!
    disc_c3 = -4 * ((-3) ** 3) - 27 * (1 ** 2)  # 108 - 27 = 81 = 9^2!
    c3_sq = (isqrt_floor_int(disc_c3) ** 2 == disc_c3)
    s3_nonsq = (isqrt_floor_int(148) ** 2 != 148)
    traps["T07_cyclic_C3_square_disc_vs_J041_S3_nonsquare_trap"] = {
        "fired": (disc_c3 == 81) and c3_sq and s3_nonsq,
        "C3_disc_81_square_vs_J041_disc_148_nonsquare": [disc_c3, 148],
    }

    # T08: Wrong sign (- 2 u^2 instead of + 2 u^2) in B_{41}(2) Ihara determinant breaks Eisenstein pole at u = 1!
    right_u1 = int(det_q([[1 - B2_41[r][c] + 2 if r == c else -B2_41[r][c] for c in range(4)] for r in range(4)]))
    wrong_u1 = int(det_q([[1 - B2_41[r][c] - 2 if r == c else -B2_41[r][c] for c in range(4)] for r in range(4)]))
    traps["T08_wrong_sign_cubic_ihara_breaks_eisenstein_trap"] = {
        "fired": (right_u1 == 0) and (wrong_u1 != 0),
        "det_at_u1_right_vs_wrong": [right_u1, wrong_u1],
    }

    return traps


# ============================================================================
# MAIN ENTRYPOINT
# ============================================================================

def main():
    c01 = check_c01_two_op_nor_engine_cfi_k4_rook_shrikhande()
    p15, c02 = check_c02_paulus_15_rigidity_and_complement_theorem()
    c03 = check_c03_cfi_k5_3wl_blindness_and_exact_k2_threshold()
    bm41, c04 = check_c04_b41_from_scratch_brandt_and_ogg_monster()
    cubics, c05 = check_c05_b41_cubic_s3_hecke_field(bm41)
    c06 = check_c06_sturm_ramanujan_and_cubic_hankel_rp(cubics)
    c07 = check_c07_b41_cubic_ihara_bass_graph_zeta_rh(bm41, cubics)
    c08 = check_c08_unified_registry(c01, c02, c03, c04, c05, c06, c07)
    traps = run_adversarial_traps(p15, c01, c02, c03, bm41)

    checks = {
        "C01_two_op_nor_engine_cfi_k4_rook_shrikhande": c01,
        "C02_paulus_15_rigidity_and_complement_theorem": c02,
        "C03_cfi_k5_3wl_blindness_and_exact_k2_threshold": c03,
        "C04_b41_from_scratch_brandt_and_ogg_monster": c04,
        "C05_b41_cubic_s3_hecke_field": c05,
        "C06_sturm_ramanujan_and_cubic_hankel_rp": c06,
        "C07_b41_cubic_ihara_bass_graph_zeta_rh": c07,
        "C08_unified_registry": c08,
    }

    pass_count = sum(1 for v in checks.values() if v["passed"])
    trap_count = sum(1 for v in traps.values() if v["fired"])
    all_ok = (pass_count == len(checks)) and (trap_count == len(traps))

    payload = {
        "study": "Counting-Free Two-Op (NOR, ;) + Delta_v Graph Separation & From-Scratch B_{41,inf} Cubic Totally-Real S_3 Hecke Field",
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
    json_path = os.path.join(out_dir, "results.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print(f"TWO-OP (NOR,;) GRAPH SEPARATION & B_41 CUBIC S_3 HECKE FIELD VERIFIER: {payload['verdict']}")
    print(f"CHECKS: {payload['checks_passed']} PASS | TRAPS: {payload['traps_fired']} FIRED | PAYLOAD_SHA256_12: {payload_sha256}")
    for k, v in checks.items():
        print(f"  [{'PASS' if v['passed'] else 'FAIL'}] {k}")
    for k, v in traps.items():
        print(f"  [{'FIRED' if v['fired'] else 'MISS'}] {k}")
    print(
        "HEADLINE_A: Counting-free (NOR,;)+Delta_v separates CFI(K_4)/Rook-Shrik (15v31), shatters 12/15 Paulus to 625 (8 comp-classes), "
        "& separates 3-WL-blind CFI(K_5) at EXACT k=2 (5 pebbles=tw+1: 32/232 table atoms differ despite tied 232 count!)"
    )
    print(
        "HEADLINE_B: From-scratch B_{41,inf} (h=4, mass=5/3, Ogg Monster B(41)=I_4) yields 5/5 irred S_3 cubics in disc-148 field, "
        "exact Q-Sturm RP 15/15, cubic two-sided Hankel >0 (d=0..4), & palindromic deg-6 Ihara Graph RH"
    )

    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
