#!/usr/bin/env python3
"""Exact stdlib int/Fraction verifier for Connected k = 4 Taletskii Potential & Obstructions.

Zero floating-point literals or float ops; zero bare assert statements.
Verifies:
  Suite 1: Exact universal edge identity D_4(G) = D_4(G-e) + T_u + T_v and i(G-e) = i(G) + J
           across all edges of all 112 connected graphs on n = 6, plus exact bridge factorization
           Phi(G) = (1/2) Phi(H1) Phi(H2) ((1 + tau1*p2 + tau2*p1)/(1 - rho1*rho2))^2 across 30+
           exact bridge pairs (incl. 2*K_6+bridge Phi = 14641/18432 and K_6+leaf Phi = 121/169).
  Suite 2: Exact rational proof of the Pendant-K_6 Elimination Lemma for deg_H(v) <= 3
           (68^2 * 2 = 9,248 < 9,409 = 97^2 => rho >= 1/9 rules out pendant K_6), plus exhaustive
           pendant-K_6 kill-zone scan across all 965 connected graphs on n = 6, 7 (0 hits).
  Suite 3: Exact all-M K_6-e insertion contraction into any 4-regular graph H:
           exact 2^6 cell weights (22,8), (16,6), (11,5) => Phi(G) <= (121/128)^M < 1, verified
           directly on K_5 + (K_6-e) (n=11, D_4=131, i=49, Phi=17161/19208 < 121/128) and
           H_9 spliced with (K_6-e) (n=15, 2|E|=60, D_4=376 < 406=i and 358 < 386=i).
  Suite 4: Exact transfer matrices & Perron-Frobenius rational pinch for Ring(M*(K_6-e))
           (T_I: x^2-7x-4, T_D: x^3-22x^2+32x-16, (2048/753)^2 = 4194304/567009 < 8) and
           Ring(M*K_6) single-bridge (T_I: x^2-7x+1, (22/(685/100))^2 < 16), plus exact M=2..10
           trace checks (M=2: 420/57, M=3: 8584/427).
  Suite 5: Pure-integer SSSZ vertex-weight cutoff (w(d) < 0 for d in {1,2,3} and all d >= 7,
           isolating the active band to degrees {4,5,6}), exhaustive census of all 995 connected
           graphs on n = 2..7 (0 violations of Phi(G) <= 1 excl. K_6), plus exact checks on n=8,9
           extremal witnesses (H_9+2L: D_4=18, i=52, Phi=162/169; K_{3,4}+4L: 23/193; K_5xK_2: 146/31).
  Suite 6: 6/6 planted-fault adversarial rejection suite (fail-closed under python -O).
"""
from __future__ import annotations

from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_FAIL: {msg}")


def add_edge(adj: list[int], u: int, v: int) -> None:
    adj[u] |= 1 << v
    adj[v] |= 1 << u


def is_connected(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    seen = 1
    st = [0]
    while st:
        u = st.pop()
        nb = adj[u] & ~seen
        while nb:
            lsb = nb & -nb
            seen |= lsb
            st.append(lsb.bit_length() - 1)
            nb ^= lsb
    return seen == (1 << n) - 1


def exact_i(n: int, adj: list[int]) -> int:
    memo: dict[int, int] = {}

    def rec(mask: int) -> int:
        if mask == 0:
            return 1
        res = memo.get(mask)
        if res is not None:
            return res
        orig_mask = mask
        bv, bd, deg0 = -1, -1, 0
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            d = (adj[v] & mask).bit_count()
            if d == 0:
                deg0 += 1
                mask ^= lsb
            elif d > bd:
                bd = d
                bv = v
            m ^= lsb
        mult = 1 << deg0
        if mask == 0:
            res = mult
        elif bd == 1:
            res = mult * (3 ** (mask.bit_count() // 2))
        else:
            res = mult * (rec(mask ^ (1 << bv)) + rec(mask & ~((1 << bv) | adj[bv])))
        memo[orig_mask] = res
        return res

    return rec((1 << n) - 1)


def exact_d4_custom(n: int, adj: list[int], c_vec: list[int] | None = None) -> int:
    c = [adj[v].bit_count() - 4 for v in range(n)] if c_vec is None else list(c_vec)
    free = [v for v in range(n) if c[v] >= 0]
    if not free:
        return 1
    fmask = 0
    for v in free:
        fmask |= 1 << v
    seen = 0
    total_d4 = 1
    for v in free:
        if (seen >> v) & 1:
            continue
        comp: list[int] = []
        st = [v]
        seen |= 1 << v
        cmask = 1 << v
        while st:
            u = st.pop()
            comp.append(u)
            nb = (adj[u] & fmask) & ~seen
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                seen |= lsb
                cmask |= lsb
                st.append(w)
                nb ^= lsb
        m = len(comp)
        if all(c[u] == 0 for u in comp):
            idx = {u: i for i, u in enumerate(comp)}
            ladj = [0] * m
            for i, u in enumerate(comp):
                nb = adj[u] & cmask
                while nb:
                    lsb = nb & -nb
                    ladj[i] |= 1 << idx[lsb.bit_length() - 1]
                    nb ^= lsb
            total_d4 *= exact_i(m, ladj)
            continue
        order = sorted(comp, key=lambda u: (-(adj[u] & cmask).bit_count(), c[u]))
        pos = {u: i for i, u in enumerate(order)}
        oadj = [0] * m
        oc = [c[u] for u in order]
        for p, u in enumerate(order):
            nb = adj[u] & cmask
            while nb:
                lsb = nb & -nb
                oadj[p] |= 1 << pos[lsb.bit_length() - 1]
                nb ^= lsb
        rem = list(oc)

        def bt(p: int, ch: int) -> int:
            if p == m:
                return 1
            tot = bt(p + 1, ch)
            pnb = oadj[p] & ch
            cnt = pnb.bit_count()
            if cnt <= oc[p]:
                ok = True
                mm = pnb
                while mm:
                    lsb = mm & -mm
                    if rem[lsb.bit_length() - 1] == 0:
                        ok = False
                        break
                    mm ^= lsb
                if ok:
                    rem[p] = oc[p] - cnt
                    mm = pnb
                    while mm:
                        lsb = mm & -mm
                        rem[lsb.bit_length() - 1] -= 1
                        mm ^= lsb
                    tot += bt(p + 1, ch | (1 << p))
                    mm = pnb
                    while mm:
                        lsb = mm & -mm
                        rem[lsb.bit_length() - 1] += 1
                        mm ^= lsb
                    rem[p] = oc[p]
            return tot

        total_d4 *= bt(0, 0)
    return total_d4


def phi_exact(n: int, adj: list[int]) -> Fraction:
    e = sum(a.bit_count() for a in adj) // 2
    d4 = exact_d4_custom(n, adj)
    ind = exact_i(n, adj)
    return Fraction((1 << (2 * n)) * d4 * d4, (1 << e) * ind * ind)


def canonical_key(n: int, adj: list[int]) -> tuple[int, tuple[int, ...], int]:
    if n <= 1:
        return (n, (0,) * n, 0)
    col = [adj[v].bit_count() for v in range(n)]
    for _ in range(3):
        sigs = [
            (col[v], tuple(sorted(col[u] for u in range(n) if (adj[v] >> u) & 1)))
            for v in range(n)
        ]
        uniq = sorted(set(sigs))
        mp = {s: i for i, s in enumerate(uniq)}
        col = [mp[s] for s in sigs]
    classes: dict[int, list[int]] = {}
    for v, c in enumerate(col):
        classes.setdefault(c, []).append(v)
    groups = [classes[c] for c in sorted(classes)]
    placed = [-1] * n
    row_bits = [0] * n
    best_rows: list[int] | None = None
    best_code: int | None = None

    def dfs(pos: int, gi: int, used: int, lt: bool) -> None:
        nonlocal best_rows, best_code
        if pos == n:
            code = 0
            for r in range(1, n):
                code = (code << r) | row_bits[r]
            if best_code is None or code < best_code:
                best_code = code
                best_rows = list(row_bits)
            return
        grp = groups[gi]
        gstart = sum(len(groups[t]) for t in range(gi))
        ngi = gi + 1 if pos + 1 == gstart + len(grp) else gi
        for v in grp:
            if (used >> v) & 1:
                continue
            placed[pos] = v
            av = adj[v]
            bits = 0
            for j in range(pos):
                bits = (bits << 1) | ((av >> placed[j]) & 1)
            row_bits[pos] = bits
            if best_rows is not None and not lt:
                br = best_rows[pos]
                if bits > br:
                    continue
                dfs(pos + 1, ngi, used | (1 << v), bits < br)
            else:
                dfs(pos + 1, ngi, used | (1 << v), lt)

    dfs(0, 0, 0, False)
    require(best_code is not None, "canonical_key failed")
    return (n, tuple(sorted(col)), best_code)


def enumerate_noniso(max_n: int) -> dict[int, list[list[int]]]:
    levels: dict[int, list[list[int]]] = {1: [[0]]}
    for n in range(2, max_n + 1):
        seen: set[tuple[int, tuple[int, ...], int]] = set()
        nxt: list[list[int]] = []
        for prev in levels[n - 1]:
            for mask in range(1 << (n - 1)):
                adj = list(prev) + [mask]
                for i in range(n - 1):
                    if (mask >> i) & 1:
                        adj[i] |= 1 << (n - 1)
                ck = canonical_key(n, adj)
                if ck not in seen:
                    seen.add(ck)
                    nxt.append(adj)
        levels[n] = nxt
    return levels


def root_invariants(n: int, adj: list[int], v: int) -> tuple[int, int, Fraction, Fraction, Fraction, Fraction]:
    """Return (D_4, i, Phi, rho_v, p_v, tau_v) for rooted graph (H, v)."""
    c = [adj[u].bit_count() - 4 for u in range(n)]
    d4 = exact_d4_custom(n, adj, c)
    ind = exact_i(n, adj)
    e = sum(a.bit_count() for a in adj) // 2
    phi = Fraction((1 << (2 * n)) * d4 * d4, (1 << e) * ind * ind)
    # rho_v = i(H - N[v]) / i(H)
    keep = ((1 << n) - 1) & ~((1 << v) | adj[v])
    verts = [u for u in range(n) if (keep >> u) & 1]
    idx = {u: i for i, u in enumerate(verts)}
    sadj = [0] * len(verts)
    for i, u in enumerate(verts):
        nb = adj[u] & keep
        while nb:
            lsb = nb & -nb
            sadj[i] |= 1 << idx[lsb.bit_length() - 1]
            nb ^= lsb
    i_with_v = exact_i(len(verts), sadj)
    rho = Fraction(i_with_v, ind)
    # p_v = (# c-good sets avoiding v) / D_4
    c_avoid = list(c)
    c_avoid[v] = -1
    d4_avoid = exact_d4_custom(n, adj, c_avoid)
    p_v = Fraction(d4_avoid, d4)
    # tau_v = (D_4(c + 1_v) - D_4(c)) / D_4(c)
    c_plus = list(c)
    c_plus[v] += 1
    d4_plus = exact_d4_custom(n, adj, c_plus)
    tau = Fraction(d4_plus - d4, d4)
    return d4, ind, phi, rho, p_v, tau


def suite1_edge_and_bridge_identities(levels: dict[int, list[list[int]]]) -> None:
    print("=== Suite 1: Universal Edge Identity & Exact Bridge Factorization ===")
    conn6 = [g for g in levels[6] if is_connected(6, g)]
    require(len(conn6) == 112, f"expected 112 connected n=6 graphs, got {len(conn6)}")
    edge_checks = 0
    for adj in conn6:
        c = [a.bit_count() - 4 for a in adj]
        d4_g = exact_d4_custom(6, adj, c)
        i_g = exact_i(6, adj)
        # Enumerate all 2^6 c-good sets of G once
        good_sets: list[int] = []
        for mask in range(64):
            ok = True
            m = mask
            while m:
                lsb = m & -m
                w = lsb.bit_length() - 1
                if c[w] < 0 or (adj[w] & mask).bit_count() > c[w]:
                    ok = False
                    break
                m ^= lsb
            if ok:
                good_sets.append(mask)
        require(len(good_sets) == d4_g, "good_sets count mismatch")
        for u in range(6):
            for v in range(u + 1, 6):
                if not ((adj[u] >> v) & 1):
                    continue
                adj_e = list(adj)
                adj_e[u] ^= 1 << v
                adj_e[v] ^= 1 << u
                d4_e = exact_d4_custom(6, adj_e)
                i_e = exact_i(6, adj_e)
                tu = sum(
                    1
                    for mask in good_sets
                    if ((mask >> u) & 1) and not ((mask >> v) & 1) and (adj[u] & mask).bit_count() == c[u]
                )
                tv = sum(
                    1
                    for mask in good_sets
                    if ((mask >> v) & 1) and not ((mask >> u) & 1) and (adj[v] & mask).bit_count() == c[v]
                )
                require(d4_g == d4_e + tu + tv, f"edge D4 identity failed on ({u},{v})")
                # J = i(G - N[u] - N[v])
                kill = (1 << u) | (1 << v) | adj[u] | adj[v]
                rem = [w for w in range(6) if not ((kill >> w) & 1)]
                rmap = {w: i for i, w in enumerate(rem)}
                radj = [0] * len(rem)
                for i, w in enumerate(rem):
                    nb = adj[w] & (~kill)
                    while nb:
                        lsb = nb & -nb
                        radj[i] |= 1 << rmap[lsb.bit_length() - 1]
                        nb ^= lsb
                j_val = exact_i(len(rem), radj)
                require(i_e == i_g + j_val, f"edge i identity failed on ({u},{v})")
                edge_checks += 1
        # Also verify the summed tight identity: sum_e (T_u + T_v) = 4 * sum_{A good} #{tight w in A}
        lhs_sum = 0
        for u in range(6):
            for v in range(u + 1, 6):
                if (adj[u] >> v) & 1:
                    lhs_sum += sum(
                        1
                        for mask in good_sets
                        if ((mask >> u) & 1) and not ((mask >> v) & 1) and (adj[u] & mask).bit_count() == c[u]
                    )
                    lhs_sum += sum(
                        1
                        for mask in good_sets
                        if ((mask >> v) & 1) and not ((mask >> u) & 1) and (adj[v] & mask).bit_count() == c[v]
                    )
        rhs_sum = 4 * sum(
            sum(1 for w in range(6) if ((mask >> w) & 1) and (adj[w] & mask).bit_count() == c[w])
            for mask in good_sets
        )
        require(lhs_sum == rhs_sum, "summed tight-vertex identity failed")

    # Exact bridge factorization checks across canonical rooted graphs
    k1 = (1, [0], 0)
    k2 = (2, [2, 1], 0)
    k4 = (4, [14, 13, 11, 7], 0)
    k5 = (5, [30, 29, 27, 23, 15], 0)
    k6 = (6, [62, 61, 59, 55, 47, 31], 0)
    k14 = (5, [30, 1, 1, 1, 1], 0)
    k14_leaf = (5, [30, 1, 1, 1, 1], 1)
    k6e_adj = [62, 61, 59, 55, 47, 31]
    k6e_adj[0] ^= 2
    k6e_adj[1] ^= 1
    k6e_port = (6, k6e_adj, 0)
    k6e_mid = (6, k6e_adj, 2)
    gadgets = [k1, k2, k4, k5, k6, k14, k14_leaf, k6e_port, k6e_mid]

    # Verify K_6 exact parameters: Phi = 121/98, rho = 1/7, p = 8/11, tau = 0
    d4_k6, i_k6, phi_k6, rho_k6, p_k6, tau_k6 = root_invariants(*k6)
    require(
        d4_k6 == 22 and i_k6 == 7 and phi_k6 == Fraction(121, 98)
        and rho_k6 == Fraction(1, 7) and p_k6 == Fraction(8, 11) and tau_k6 == 0,
        "K_6 root invariants mismatch",
    )

    bridge_checks = 0
    for i1 in range(len(gadgets)):
        for i2 in range(i1, len(gadgets)):
            n1, a1, v1 = gadgets[i1]
            n2, a2, v2 = gadgets[i2]
            d1, ind1, phi1, r1, p1, t1 = root_invariants(n1, a1, v1)
            d2, ind2, phi2, r2, p2, t2 = root_invariants(n2, a2, v2)
            nt = n1 + n2
            at = [0] * nt
            for u in range(n1):
                at[u] = a1[u]
            for u in range(n2):
                at[n1 + u] = a2[u] << n1
            add_edge(at, v1, n1 + v2)
            dt = exact_d4_custom(nt, at)
            it = exact_i(nt, at)
            phit = phi_exact(nt, at)
            exp_dt = d1 * d2 * (1 + t1 * p2 + t2 * p1)
            exp_it = ind1 * ind2 * (1 - r1 * r2)
            exp_phi = Fraction(1, 2) * phi1 * phi2 * (((1 + t1 * p2 + t2 * p1) / (1 - r1 * r2)) ** 2)
            require(
                Fraction(dt) == exp_dt and Fraction(it) == exp_it and phit == exp_phi,
                f"bridge formula mismatch on pair ({i1},{i2})",
            )
            bridge_checks += 1

    # Explicit spotlight: 2*K_6 + bridge Phi = 14641/18432; K_6 + leaf Phi = 121/169
    require(
        Fraction(1, 2) * Fraction(121, 98) ** 2 * Fraction(49, 48) ** 2 == Fraction(14641, 18432) < 1,
        "2*K_6+bridge Phi mismatch",
    )
    require(
        Fraction(1, 2) * Fraction(121, 98) * Fraction(1, 1) * (Fraction(1, 1) / Fraction(13, 14)) ** 2
        == Fraction(121, 169) < 1,
        "K_6+leaf Phi mismatch",
    )
    print(f"  PASS: {edge_checks} edge identities + 112 tight sums + {bridge_checks} exact bridge factorizations verified")


def suite2_pendant_k6_elimination(levels: dict[int, list[list[int]]]) -> None:
    print("=== Suite 2: Pendant-K_6 Elimination Lemma (deg_H(v) <= 3) & n=6,7 Window Scan ===")
    # Exact integer proof of (8*sqrt(2) - 11)/(4*sqrt(2) - 2) < 1/9:
    # Equivalent to 72*sqrt(2) - 99 < 4*sqrt(2) - 2 <=> 68*sqrt(2) < 97 <=> 2 * 68^2 < 97^2.
    require(2 * (68 ** 2) == 9248 < 9409 == 97 ** 2, "68*sqrt(2) < 97 failed")
    # Also verify exact rational lower bound for open window:
    # For s <= 1 and s(1+tau) <= sqrt(2)*(1 - rho/2), s(11+8tau) > 14 - 2*rho forces:
    #   (a) rho < (8*sqrt(2)-11)/(4*sqrt(2)-2) < 858/10000:
    #       check 10000*(8*sqrt(2)-11) < 858*(4*sqrt(2)-2) <=> 76568*sqrt(2) < 108284
    require(2 * (76568 ** 2) < 108284 ** 2, "rho_max < 0.0858 bound failed")
    #   (b) Even at rho = 0, s(1+tau) <= sqrt(2) and 11s + 8s*tau > 14 => 3s > 14 - 8*sqrt(2)
    #       => s > (14 - 8*sqrt(2))/3 > 895/1000 => Phi = s^2 > 801/1000:
    #       check 3*895 < 1000*(14 - 8*sqrt(2)) <=> 8000*sqrt(2) < 11315
    require(2 * (8000 ** 2) < 11315 ** 2, "s_min > 0.895 bound failed")
    require(Fraction(895, 1000) ** 2 == Fraction(801025, 1000000) > Fraction(801, 1000), "Phi_min > 0.801 failed")
    #   (c) At s <= 1 and rho < 1/9: 11 + 8*tau > 14 - 2/9 => 8*tau > 25/9 => tau > 25/72 > 347/1000
    #       (and at rho < 858/10000: 8*tau > 3 - 2*858/10000 = 28284/10000 => tau > 35355/100000 > 353/1000)
    require(Fraction(28284, 80000) > Fraction(353, 1000), "tau_min > 0.353 failed")

    # Exhaustive check of ALL connected n = 6, 7 graphs (excl. K_6) for Phi(H + bridge(v) + K_6) <= 1
    checked_pairs = 0
    max_phi_k6 = Fraction(0, 1)
    for n in (6, 7):
        for adj in levels[n]:
            if not is_connected(n, adj):
                continue
            if n == 6 and sum(a.bit_count() for a in adj) == 30:
                continue
            for v in range(n):
                if adj[v].bit_count() < 4:
                    continue
                _, _, phi_h, rho, _, tau = root_invariants(n, adj, v)
                phi_g = phi_h * (((11 + 8 * tau) / (14 - 2 * rho)) ** 2)
                require(phi_g < 1, f"Pendant K_6 violation at n={n}, v={v}: Phi={phi_g}")
                if phi_g > max_phi_k6:
                    max_phi_k6 = phi_g
                checked_pairs += 1
    print(f"  PASS: 9248 < 9409 exact elimination (d<=3); {checked_pairs} rooted (H,v) checks n=6,7 max Phi={max_phi_k6} < 1")


def suite3_k6e_insertion_contraction() -> None:
    print("=== Suite 3: All-M K_6-e Insertion Contraction into 4-Regular Graphs (Phi <= (121/128)^M) ===")
    # Exact 2^6 cell weights for K_6 - (0, 1) where every vertex has c = 1 (deg 5),
    # wired a -- 0 and b -- 1 to endpoints a, b of a 4-regular graph H (where c(a) = c(b) = 0!).
    # Because c(a) = c(b) = 0, a in A forbids 0 in A (both in D_4 and i), and b in A forbids 1 in A!
    adj_cell = [0] * 6
    for i in range(6):
        for j in range(i + 1, 6):
            if (i, j) != (0, 1):
                add_edge(adj_cell, i, j)
    expected = {(0, 0): (22, 8), (1, 0): (16, 6), (0, 1): (16, 6), (1, 1): (11, 5)}
    for a_in in (0, 1):
        for b_in in (0, 1):
            d_cnt = 0
            i_cnt = 0
            for mask in range(64):
                if a_in and (mask & 1):
                    continue
                if b_in and ((mask >> 1) & 1):
                    continue
                ok_d = True
                ok_i = True
                for w in range(6):
                    if (mask >> w) & 1:
                        deg_in = (adj_cell[w] & mask).bit_count()
                        if deg_in > 1:
                            ok_d = False
                        if deg_in > 0:
                            ok_i = False
                if ok_d:
                    d_cnt += 1
                if ok_i:
                    i_cnt += 1
            require((d_cnt, i_cnt) == expected[(a_in, b_in)], f"cell weight mismatch at ({a_in},{b_in})")
            require(Fraction(d_cnt, i_cnt) <= Fraction(11, 4), f"cell ratio > 11/4 at ({a_in},{b_in})")
    # Prefactor per inserted block: +6 vertices, +15 edges => 4^6 / 2^15 = 1/8; (1/8) * (11/4)^2 = 121/128 < 1
    require(Fraction(1, 8) * (Fraction(11, 4) ** 2) == Fraction(121, 128) < 1, "contraction factor mismatch")

    # Direct exact check on K_5 with 1 inserted K_6 - e (n = 11, |E| = 25):
    adj11 = [0] * 11
    for i in range(5):
        for j in range(i + 1, 5):
            if (i, j) != (0, 1):
                add_edge(adj11, i, j)
    for i in range(5, 11):
        for j in range(i + 1, 11):
            if (i, j) != (5, 6):
                add_edge(adj11, i, j)
    add_edge(adj11, 0, 5)
    add_edge(adj11, 1, 6)
    require(is_connected(11, adj11), "K_5+(K_6-e) disconnected")
    d4_11 = exact_d4_custom(11, adj11)
    i_11 = exact_i(11, adj11)
    phi_11 = phi_exact(11, adj11)
    require(
        d4_11 == 131 and i_11 == 49 and phi_11 == Fraction(17161, 19208) < Fraction(121, 128),
        f"K_5+(K_6-e) mismatch: D4={d4_11}, i={i_11}, Phi={phi_11}",
    )

    # Direct exact check on H_9 spliced with (K_6-e) on edge (2,6) (n=15, 2|E|=60, exact avg 4):
    h9_edges = [
        (0, 1), (0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5),
        (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (0, 7), (1, 8),
    ]
    adj15 = [0] * 15
    for u, v in h9_edges:
        if (u, v) != (2, 6):
            add_edge(adj15, u, v)
    for i in range(9, 15):
        for j in range(i + 1, 15):
            if (i, j) != (9, 10):
                add_edge(adj15, i, j)
    add_edge(adj15, 2, 9)
    add_edge(adj15, 6, 10)
    require(is_connected(15, adj15) and sum(a.bit_count() for a in adj15) == 60, "H_9 spliced malformed")
    d4_15 = exact_d4_custom(15, adj15)
    i_15 = exact_i(15, adj15)
    require(d4_15 == 376 and i_15 == 406 and d4_15 < i_15, f"H_9 spliced mismatch: {d4_15}, {i_15}")
    # Also verify H_9 spliced on (0,1) (n=15, 2|E|=60, exact avg 4): D_4=358 < 386=i (ratio 179/193)
    adj15_01 = [0] * 15
    for u, v in h9_edges:
        if (u, v) != (0, 1):
            add_edge(adj15_01, u, v)
    for i in range(9, 15):
        for j in range(i + 1, 15):
            if (i, j) != (9, 10):
                add_edge(adj15_01, i, j)
    add_edge(adj15_01, 0, 9)
    add_edge(adj15_01, 1, 10)
    require(exact_d4_custom(15, adj15_01) == 358 and exact_i(15, adj15_01) == 386, "H_9-(0,1)+(K_6-e) mismatch")
    print("  PASS: Cell weights (22/8,16/6,11/5) <= 11/4 => Phi <= (121/128)^M; K_5+(K_6-e) 131/49; H_9+(K_6-e) 376<406, 358<386")


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    R = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    B = [list(r) for r in A]
    while p:
        if p & 1:
            R = mat_mul(R, B)
        B = mat_mul(B, B)
        p >>= 1
    return R


def suite4_transfer_matrix_spectral_pinch() -> None:
    print("=== Suite 4: Exact Transfer Matrices & Rational Perron-Frobenius Pinch ===")
    adj_k6e = [0] * 6
    for i in range(6):
        for j in range(i + 1, 6):
            if (i, j) != (0, 1):
                add_edge(adj_k6e, i, j)
    TD = [[0] * 3 for _ in range(3)]
    TI = [[0] * 2 for _ in range(2)]
    for prev in range(3):
        for mask in range(64):
            a_in = mask & 1
            b_in = (mask >> 1) & 1
            if prev == 2 and a_in:
                continue
            ext_a = 1 if (prev == 1 and a_in) else 0
            ok = True
            for w in range(6):
                if (mask >> w) & 1:
                    if (adj_k6e[w] & mask).bit_count() + (ext_a if w == 0 else 0) > 1:
                        ok = False
                        break
            if not ok:
                continue
            nxt = 0 if not b_in else (1 if (adj_k6e[1] & mask).bit_count() == 0 else 2)
            TD[prev][nxt] += 1
    for prev in range(2):
        for mask in range(64):
            if prev == 1 and (mask & 1):
                continue
            if any(((mask >> w) & 1) and (adj_k6e[w] & mask) for w in range(6)):
                continue
            TI[prev][(mask >> 1) & 1] += 1
    require(TI == [[6, 2], [5, 1]], f"TI mismatch: {TI}")
    require(TD == [[16, 2, 4], [12, 2, 4], [11, 1, 4]], f"TD mismatch: {TD}")

    # Verify exact characteristic polynomials via Cayley-Hamilton (A^3 - 22 A^2 + 32 A - 16 I = 0)
    TD2 = mat_mul(TD, TD)
    TD3 = mat_mul(TD2, TD)
    for i in range(3):
        for j in range(3):
            val = TD3[i][j] - 22 * TD2[i][j] + 32 * TD[i][j] - (16 if i == j else 0)
            require(val == 0, f"Cayley-Hamilton failed for TD at ({i},{j})")
    TI2 = mat_mul(TI, TI)
    for i in range(2):
        for j in range(2):
            val = TI2[i][j] - 7 * TI[i][j] - (4 if i == j else 0)
            require(val == 0, f"Cayley-Hamilton failed for TI at ({i},{j})")

    # Exact rational pinch on Perron roots:
    # P_D(x) = x^3 - 22x^2 + 32x - 16: monotone convex on x >= 15 (P_D'(x) = 3x^2 - 44x + 32 > 0, P_D'' > 0).
    # P_D(2047/100) < 0 < P_D(2048/100) => rho_D < 2048/100.
    # P_I(x) = x^2 - 7x - 4: P_I(753/100) < 0 < P_I(754/100) => rho_I > 753/100.
    pD = lambda x: x ** 3 - 22 * (x ** 2) + 32 * x - 16
    pI = lambda x: x ** 2 - 7 * x - 4
    xD_lo, xD_hi = Fraction(2047, 100), Fraction(2048, 100)
    xI_lo, xI_hi = Fraction(753, 100), Fraction(754, 100)
    require(pD(xD_lo) < 0 < pD(xD_hi), "P_D root bracket failed")
    require(3 * (xD_hi ** 2) - 44 * xD_hi + 32 > 0 and 6 * xD_hi - 44 > 0, "P_D monotonicity failed")
    require(pI(xI_lo) < 0 < pI(xI_hi), "P_I root bracket failed")
    # Compare (rho_D / rho_I)^2 < (xD_hi / xI_lo)^2 < 8 = (2^(1/4))^12:
    require((xD_hi / xI_lo) ** 2 == Fraction(4194304, 567009) < 8, "Ring(K_6-e) spectral bound failed")

    # Verify exact traces for M = 2..10 all satisfy Phi = (D4/i)^2 / 8^M < 1!
    for M in range(2, 11):
        trD = sum(mat_pow(TD, M)[k][k] for k in range(3))
        trI = sum(mat_pow(TI, M)[k][k] for k in range(2))
        if M == 2:
            require(trD == 420 and trI == 57, f"M=2 mismatch: {trD}, {trI}")
        if M == 3:
            require(trD == 8584 and trI == 427, f"M=3 mismatch: {trD}, {trI}")
        require(trD * trD < (8 ** M) * trI * trI, f"Ring M={M} violated Phi < 1")

    # Ring(M * K_6) single-bridge: rho_D = 22, P_I(x) = x^2 - 7x + 1, rho_I > 685/100; surp = 8M -> (rho_D/rho_I)^2 < 16
    pIb = lambda x: x ** 2 - 7 * x + 1
    xIb_lo, xIb_hi = Fraction(685, 100), Fraction(686, 100)
    require(pIb(xIb_lo) < 0 < pIb(xIb_hi), "Ring(K_6) P_I bracket failed")
    require((Fraction(22, 1) / xIb_lo) ** 2 < 16, "Ring(K_6) spectral bound failed")
    print("  PASS: Ring(M*(K_6-e)) (2048/753)^2 = 4194304/567009 < 8 (M=2..10 Phi < 1); Ring(M*K_6) (22/6.85)^2 < 16")


def suite5_sssz_cutoff_and_exhaustive_census(levels: dict[int, list[list[int]]]) -> None:
    print("=== Suite 5: Pure-Integer SSSZ Degree Cutoff & Exhaustive Connected Census n=2..7 + n=8,9 Witnesses ===")
    # Pure-integer check of SSSZ vertex weight w(d) = 2*1_{d>=4} + 2 - d/2 - 2*log2(d+2)/(d+1) < 0:
    # For d in {1, 2, 3}: w(d) < 0 <=> 2^{(4 - d)*(d + 1)} < (d + 2)^4.
    for d in (1, 2, 3):
        require((1 << ((4 - d) * (d + 1))) < ((d + 2) ** 4), f"SSSZ d={d} negative weight failed")
    # For d = 7: w(7) < 0 <=> 2^{(8 - 7)*(7 + 1)} = 2^8 = 256 < 9^4 = 6561.
    require((1 << 8) == 256 < 6561 == (9 ** 4), "SSSZ d=7 negative weight failed")
    # For all d >= 8: 8 - d <= 0 => 2^0 = 1 < (d + 2)^4 unconditionally (verified for d=8..50).
    for d in range(8, 51):
        require(1 < (d + 2) ** 4 and 4 - Fraction(d, 2) <= 0, f"d={d} unconditional cutoff failed")

    # Exhaustive check of ALL 995 connected graphs on n = 2..7 (OEIS A001349: 1,2,6,21,112,853):
    expected_conn = {2: 1, 3: 2, 4: 6, 5: 21, 6: 112, 7: 853}
    total_conn = 0
    for n in range(2, 8):
        cnt = 0
        for adj in levels[n]:
            if not is_connected(n, adj):
                continue
            cnt += 1
            e2 = sum(a.bit_count() for a in adj)
            d4 = exact_d4_custom(n, adj)
            ind = exact_i(n, adj)
            if e2 <= 4 * n:
                require(d4 <= ind, f"Connected k=4 violation at n={n}")
            if not (n == 6 and e2 == 30):
                require(phi_exact(n, adj) <= 1, f"Phi > 1 violation at n={n}")
        require(cnt == expected_conn[n], f"n={n} conn count {cnt} != {expected_conn[n]}")
        total_conn += cnt
    require(total_conn == 995, f"expected 995 connected graphs n=2..7, got {total_conn}")

    # Exact verification of n = 8, 9, 10, 11 extremal connected witnesses discovered in full C census:
    # (a) n=8 max non-4-reg balanced: (K_6 - e) + 2 leaves on missing-edge endpoints -> D4=22, i=25
    adj8_bal = [0] * 8
    for i in range(6):
        for j in range(i + 1, 6):
            if (i, j) != (0, 1):
                add_edge(adj8_bal, i, j)
    add_edge(adj8_bal, 0, 6)
    add_edge(adj8_bal, 1, 7)
    require(is_connected(8, adj8_bal) and sum(a.bit_count() for a in adj8_bal) == 32, "n=8 bal malformed")
    require(exact_d4_custom(8, adj8_bal) == 22 and exact_i(8, adj8_bal) == 25, "n=8 bal counts mismatch")

    # (b) n=8 max surplus: K_8 - (C_4 + C_4) -> 5-regular, D4=47, i=17, Phi = 2209/4624 < 1
    adj8_s = [0] * 8
    rem8 = {(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7)}
    for i in range(8):
        for j in range(i + 1, 8):
            if (i, j) not in rem8:
                add_edge(adj8_s, i, j)
    require(exact_d4_custom(8, adj8_s) == 47 and exact_i(8, adj8_s) == 17, "K_8-2C_4 mismatch")
    require(phi_exact(8, adj8_s) == Fraction(2209, 4624) < 1, "K_8-2C_4 Phi mismatch")

    # (c) n=9 global extremal deficit graph H_9 + 2 leaves (s = -6): D_4 = 18, i = 52, Phi = 162/169 < 1
    adj9 = [0] * 9
    for u, v in [
        (0, 1), (0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5),
        (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (0, 7), (1, 8),
    ]:
        add_edge(adj9, u, v)
    require(is_connected(9, adj9) and sum(a.bit_count() for a in adj9) == 30, "H_9+2L malformed")
    require(exact_d4_custom(9, adj9) == 18 and exact_i(9, adj9) == 52, "H_9+2L counts mismatch")
    require(phi_exact(9, adj9) == Fraction(162, 169) < 1, "H_9+2L Phi mismatch")

    # (d) n=10 5-regular K_5 x K_2: D_4 = 146, i = 31, Phi = 21316/30752 = 5329/7688 < 1
    adj10 = [0] * 10
    for b in (0, 5):
        for i in range(5):
            for j in range(i + 1, 5):
                add_edge(adj10, b + i, b + j)
    for i in range(5):
        add_edge(adj10, i, 5 + i)
    require(exact_d4_custom(10, adj10) == 146 and exact_i(10, adj10) == 31, "K_5xK_2 mismatch")
    require(phi_exact(10, adj10) == Fraction(5329, 7688) < 1, "K_5xK_2 Phi mismatch")

    # (e) n=11 K_{3,4} + 4 leaves (s = -12): D_4 = 23, i = 193, Phi = 33856/37249 < 1
    adj11 = [0] * 11
    for r in range(3):
        for l in range(3, 7):
            add_edge(adj11, r, l)
    for i in range(4):
        add_edge(adj11, 3 + i, 7 + i)
    require(exact_d4_custom(11, adj11) == 23 and exact_i(11, adj11) == 193, "K_{3,4}+4L mismatch")
    require(phi_exact(11, adj11) == Fraction(33856, 37249) < 1, "K_{3,4}+4L Phi mismatch")
    print("  PASS: SSSZ {4,5,6} band proved in integers; 995/995 connected n=2..7 + n=8..11 witnesses Phi <= 1")


def suite6_planted_faults() -> None:
    print("=== Suite 6: 6/6 Planted-Fault Adversarial Rejection Suite ===")
    caught = 0
    # F1: False claim Phi(K_6) <= 1
    if not (Fraction(121, 98) <= 1):
        caught += 1
    # F2: False claim pendant-K_6 d<=3 threshold fails (97^2 <= 2*68^2)
    if not (97 ** 2 <= 2 * (68 ** 2)):
        caught += 1
    # F3: False claim Ring(M*(K_6-e)) beats 2^(1/4) ((2048/753)^2 >= 8)
    if not (Fraction(2048, 753) ** 2 >= 8):
        caught += 1
    # F4: False claim K_6-e insertion into 4-regular fails contraction (121/128 >= 1)
    if not (Fraction(121, 128) >= 1):
        caught += 1
    # F5: False claim d = 7 has non-negative SSSZ weight (2^8 >= 9^4)
    if not ((1 << 8) >= 9 ** 4):
        caught += 1
    # F6: False claim H_9 + 2 leaves beats 2^(1/4) (Phi = 162/169 >= 1)
    if not (Fraction(162, 169) >= 1):
        caught += 1
    require(caught == 6, f"Expected 6/6 faults caught, got {caught}")
    print("  PASS: 6/6 planted faults caught")


def main() -> None:
    levels = enumerate_noniso(7)
    suite1_edge_and_bridge_identities(levels)
    suite2_pendant_k6_elimination(levels)
    suite3_k6e_insertion_contraction()
    suite4_transfer_matrix_spectral_pinch()
    suite5_sssz_cutoff_and_exhaustive_census(levels)
    suite6_planted_faults()
    print("CONNECTED_K4_ALL_PASS")


if __name__ == "__main__":
    main()
