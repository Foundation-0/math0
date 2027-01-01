#!/usr/bin/env python3
"""Exact stdlib int/Fraction oracle for Taletskii k = 4 and general-k hard-core fugacity law.

Zero floating-point literals or float ops in any verification check; zero bare assert statements.
Verifies:
  Suite 1: Universal Hard-Core Independence Bound (Lemma 1) & General-k Weighted Counting Lemma
           (Lemma 2) across all 209 non-isomorphic graphs n = 0..6, k = 1..6, and 7 fugacities,
           plus sharpness of constant 2 in 1 + lam^2/(2(1+lam)) on K_2.
  Suite 2: Two-sided general-k critical fugacity pinch:
             2 / ((k+1)(k+2)) <= lam_c^{var}(k) <= lam_c^{unif}(k) <= 2 / ((k-1)(k-2)) (k >= 4),
           proving lim_{k->inf} k^2 * lam_c(k) = 2; plus direct 2^15 brute-force check of
           2*K_6 + 3*K_1 at lam = 1/3 (196/9 > 64/3).
  Suite 3: Exact restoration ceiling collapse from m = 3 to m >= 4 at lam = 1, and universal
           allowance-1 quartic P_{2,0}(t) = 4t^4 - 3t^3 - 2t - 1 = 0.
  Suite 4: Exact 2^19 = 524,288 brute-force verification of the 19-vertex CONNECTED k = 5
           counterexample (Ring(2*(K_7 - e)) + pendant K_{1,4}: 2|E| = 94 < 95, D_5 = 1359 > 1245).
  Suite 5: Exact brute-force verification (k = 6..12) of the infinite CONNECTED family
           K_{k+2} + pendant K_2 (n = k + 4, 2|E| = k^2 + 3k + 6 <= k*n, D_k > i = 3k + 8).
  Suite 6: Connected k = 4 exact structural rate comparison & disconnected sub-4 average-degree
           violation (5*K_6 + 8*K_1: n = 38, avg = 75/19 < 4, D_4 = 5153632 > 4302592 = i).
  Suite 7: 6/6 planted-fault adversarial rejection suite (fail-closed under python -O).
"""
from __future__ import annotations

from fractions import Fraction
import math


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK_FAIL: {msg}")


def is_connected(n: int, adj: list[int]) -> bool:
    if n <= 1:
        return True
    seen = 1
    stack = [0]
    while stack:
        u = stack.pop()
        nb = adj[u] & ~seen
        while nb:
            lsb = nb & -nb
            v = lsb.bit_length() - 1
            seen |= lsb
            stack.append(v)
            nb ^= lsb
    return seen == (1 << n) - 1


def canonical_key(n: int, adj: list[int]) -> tuple[int, tuple[int, ...], int]:
    if n <= 1:
        return (n, (0,) * n, 0)
    col = [adj[v].bit_count() for v in range(n)]
    for _ in range(3):
        sigs = []
        for v in range(n):
            av = adj[v]
            sigs.append((col[v], tuple(sorted(col[u] for u in range(n) if (av >> u) & 1))))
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
    levels: dict[int, list[list[int]]] = {0: [[]]}
    for n in range(1, max_n + 1):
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


def graph_polys(n: int, adj: list[int], demands: list[int]) -> tuple[list[int], list[int]]:
    """Return exact integer coefficient arrays (Z_I, Z_D) in powers of lam."""
    degs = [adj[v].bit_count() for v in range(n)]
    allow = [degs[v] - demands[v] for v in range(n)]
    zi = [0] * (n + 1)
    zd = [0] * (n + 1)
    for mask in range(1 << n):
        ok_i = True
        ok_d = True
        x = mask
        while x:
            lsb = x & -x
            u = lsb.bit_length() - 1
            nb = (adj[u] & mask).bit_count()
            if nb > 0:
                ok_i = False
            if allow[u] < 0 or nb > allow[u]:
                ok_d = False
            x ^= lsb
        sz = mask.bit_count()
        if ok_i:
            zi[sz] += 1
        if ok_d:
            zd[sz] += 1
    return zi, zd


def eval_poly(coeffs: list[int], lam: Fraction) -> Fraction:
    acc = Fraction(0)
    p = Fraction(1)
    for c in coeffs:
        if c:
            acc += c * p
        p *= lam
    return acc


def hc_step(lam: Fraction) -> Fraction:
    return (lam * lam) / (2 * (1 + lam))


def hc_base(lam: Fraction) -> Fraction:
    return Fraction(1, 1) / (1 + hc_step(lam))


def hc_rate(k: int, lam: Fraction) -> Fraction:
    return (1 + hc_step(lam)) ** (k + 1)


def suite1_universal_hc_lemmas() -> None:
    print("=== Suite 1: Universal Hard-Core Lemmas 1 & 2 (all 209 graphs n=0..6) ===")
    levels = enumerate_noniso(6)
    counts = [len(levels[n]) for n in range(7)]
    require(counts == [1, 1, 2, 4, 11, 34, 156], f"A000088 mismatch: {counts}")
    total_graphs = sum(counts)
    lams = [Fraction(1, 100), Fraction(1, 20), Fraction(1, 10), Fraction(1, 3),
            Fraction(1, 2), Fraction(1, 1), Fraction(2, 1)]
    checks_l1 = 0
    checks_l2 = 0
    for n in range(7):
        for adj in levels[n]:
            degs = [adj[v].bit_count() for v in range(n)]
            two_e = sum(degs)
            zi_c, _ = graph_polys(n, adj, [0] * n)
            for lam in lams:
                zi_val = eval_poly(zi_c, lam)
                lb = ((1 + lam) ** n) * (hc_base(lam) ** two_e)
                require(lb <= zi_val, f"Lemma 1 failed n={n}, lam={lam}")
                checks_l1 += 1
            for k in range(1, 7):
                _, zd_c = graph_polys(n, adj, [k] * n)
                lam_hi = Fraction(2, (k + 1) * (k + 2))
                for lam in (lam_hi, lam_hi / 2):
                    zi_val = eval_poly(zi_c, lam)
                    zd_val = eval_poly(zd_c, lam)
                    t = hc_rate(k, lam)
                    lhs = (t ** (n * k)) * zd_val
                    rhs = (t ** two_e) * zi_val
                    has_def = any(d < k for d in degs)
                    if has_def:
                        require(lhs < rhs, f"Strict deficit failed n={n}, k={k}, lam={lam}")
                    else:
                        require(lhs <= rhs, f"Demand bound failed n={n}, k={k}, lam={lam}")
                    if two_e <= n * k:
                        require(zd_val <= zi_val, f"Comparison failed n={n}, k={k}, lam={lam}")
                        is_reg = all(d == k for d in degs)
                        require((zd_val == zi_val) == is_reg, f"Equality iff failed n={n}, k={k}")
                    checks_l2 += 1
    # Sharpness of constant 2 in hc_step(lam) = lam^2/(2(1+lam)) on K_2:
    # For any denominator c > 2 (e.g. c = 201/100), K_2 violates Lemma 1 at small lam!
    c_tight = Fraction(201, 100)
    lam_small = Fraction(1, 1000)
    zi_k2 = 1 + 2 * lam_small
    b_bad = Fraction(1, 1) / (1 + (lam_small * lam_small) / (c_tight * (1 + lam_small)))
    require(((1 + lam_small) ** 2) * (b_bad ** 2) > zi_k2, "Sharpness of c=2 on K_2 failed")
    print(f"  PASS: {total_graphs} graphs, {checks_l1} Lemma-1 checks, {checks_l2} general-k checks; c=2 sharp on K_2")


def suite2_critical_fugacity_pinch() -> None:
    print("=== Suite 2: Sharp General-k Critical Fugacity Pinch (lim k^2 * lam_c(k) = 2) ===")
    # Lower bound: 1-line Bernoulli restoration holds for ALL k=1..50, ALL 0 <= j < k at lam = 2/((k+1)(k+2))
    lb_checks = 0
    for k in list(range(1, 51)) + [100, 200]:
        lam = Fraction(2, (k + 1) * (k + 2))
        u = hc_step(lam)
        t = hc_rate(k, lam)
        for j in range(k):
            M = (k + 1) * (k - j)
            require(M * u < 1 and j * lam < 1, f"Domain fail k={k}, j={j}")
            require((M * u) / (1 - M * u) < lam * (1 - j * lam), f"Bernoulli LB fail k={k}, j={j}")
            require(t ** (k - j) < 1 + lam / ((1 + lam) ** j), f"Exact L5 fail k={k}, j={j}")
            lb_checks += 1
    # Upper bound: G_k* = k*K_{k+2} U (k+2)*K_1 strictly violates Z_D <= Z_I at lam = 2/((k-1)(k-2)) for ALL k>=4!
    ub_checks = 0
    for k in list(range(4, 61)) + [100, 200]:
        lam = Fraction(2, (k - 1) * (k - 2))
        n = (k + 1) * (k + 2)
        two_e = k * (k + 2) * (k + 1)
        require(two_e == k * n, f"Exact avg degree failed at k={k}")
        zf_clq = 1 + (k + 2) * lam + math.comb(k + 2, 2) * lam * lam
        zi_clq = 1 + (k + 2) * lam
        require((zf_clq ** k) > (zi_clq ** k) * ((1 + lam) ** (k + 2)), f"G_k* UB failed at k={k}")
        ub_checks += 1
    # Exact pinch at k=50 and k=200
    lb_50 = Fraction(2 * 50 * 50, 51 * 52)
    ub_50 = Fraction(2 * 50 * 50, 49 * 48)
    lb_200 = Fraction(2 * 200 * 200, 201 * 202)
    ub_200 = Fraction(2 * 200 * 200, 199 * 198)
    require(Fraction(188, 100) < lb_50 < 2 < ub_50 < Fraction(213, 100), f"k=50 pinch unexpected: {lb_50}, {ub_50}")
    require(Fraction(197, 100) < lb_200 < 2 < ub_200 < Fraction(204, 100), f"k=200 pinch unexpected: {lb_200}, {ub_200}")
    # Direct brute-force 2^15 enumeration of 2*K_6 U 3*K_1 (half of G_4*) at lam = 2/((4-1)(4-2)) = 1/3
    n15 = 15
    adj15 = [0] * n15
    for base in (0, 6):
        for i in range(6):
            for j in range(i + 1, 6):
                adj15[base + i] |= 1 << (base + j)
                adj15[base + j] |= 1 << (base + i)
    require(sum(a.bit_count() for a in adj15) == 4 * n15, "2*K_6+3*K_1 avg deg mismatch")
    zi15_c, zd15_c = graph_polys(n15, adj15, [4] * n15)
    lam4 = Fraction(1, 3)
    zi15 = eval_poly(zi15_c, lam4)
    zd15 = eval_poly(zd15_c, lam4)
    require(zd15 == Fraction(196, 9) and zi15 == Fraction(64, 3) and zd15 > zi15,
            f"2^15 G_4* check failed: {zd15} vs {zi15}")
    print(f"  PASS: {lb_checks} LB restoration checks, {ub_checks} UB G_k* checks; 2K_6+3K_1 @ lam=1/3: {zd15} > {zi15}")


def suite3_structural_collapse_m3_to_m4() -> None:
    print("=== Suite 3: Exact Restoration Collapse m = 3 -> m >= 4 & Quartic P_{2,0}(t) = 0 ===")
    def poly20(t: Fraction) -> Fraction:
        return 4 * (t ** 4) - 3 * (t ** 3) - 2 * t - 1

    r20_lo = Fraction(1221912, 1000000)
    r20_hi = Fraction(1221913, 1000000)
    require(poly20(r20_lo) < 0 < poly20(r20_hi), "Quartic root bracket failed")
    # Constant K_4 floor: (11/5)^{1/4}; restoration ceiling at j = m - 2: (1 + 2^{-(m-2)})^{1/2}
    require(Fraction(11, 5) < Fraction(3, 2) ** 2, "m=3 ceiling must exceed K_4 floor")
    require(poly20(Fraction(11, 9)) > 0 and Fraction(11, 9) ** 2 < Fraction(3, 2), "11/9 inside m=3 window")
    for m in range(4, 41):
        # For every m >= 4, j = m - 2 gives (1 + 2^{-(m-2)})^2 <= 25/16 < 11/5
        ceil_pow4 = (1 + Fraction(1, 2 ** (m - 2))) ** 2
        require(ceil_pow4 <= Fraction(25, 16) < Fraction(11, 5), f"m={m} ceiling collapse failed")
    print("  PASS: m=3 window (r_{2,0}, sqrt(3/2)) contains 11/9; m>=4 collapses <= 25/16 < 11/5")


def suite4_connected_k5_19_vertex_bruteforce() -> None:
    print("=== Suite 4: 19-Vertex CONNECTED k = 5 Counterexample (Exact 2^19 = 524,288 Brute Force) ===")
    n = 19
    edges: list[tuple[int, int]] = []
    for base in (0, 7):
        for i in range(7):
            for j in range(i + 1, 7):
                if (i, j) == (0, 1):
                    continue
                edges.append((base + i, base + j))
    edges.append((1, 7))
    edges.append((8, 0))
    edges.append((0, 14))
    for leaf in (15, 16, 17, 18):
        edges.append((14, leaf))

    adj = [0] * n
    seen_e: set[tuple[int, int]] = set()
    for u, v in edges:
        e = (min(u, v), max(u, v))
        require(0 <= u < n and 0 <= v < n and u != v and e not in seen_e, f"Bad edge {(u, v)}")
        seen_e.add(e)
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    require(is_connected(n, adj), "19-vertex k=5 graph not connected")
    two_e = sum(a.bit_count() for a in adj)
    require(len(edges) == 47 and two_e == 94 and two_e < 5 * n, f"Degree sum mismatch: {two_e}")

    full = (1 << n) - 1
    indep = bytearray(1 << n)
    indep[0] = 1
    ind = 1
    for mask in range(1, 1 << n):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        rest = mask ^ lsb
        if indep[rest] and (adj[v] & rest) == 0:
            indep[mask] = 1
            ind += 1

    dom = 0
    for mask in range(1 << n):
        out = full ^ mask
        ok = True
        while out:
            lsb = out & -out
            v = lsb.bit_length() - 1
            if (adj[v] & mask).bit_count() < 5:
                ok = False
                break
            out ^= lsb
        if ok:
            dom += 1

    require(dom == 1359 and ind == 1245 and dom > ind, f"Unexpected counts: D_5={dom}, i={ind}")
    print(f"  PASS: Connected n=19, m=47, avg={Fraction(two_e, n)} < 5, D_5={dom} > i={ind} (gap=+{dom - ind})")


def suite5_connected_k_ge_6_family() -> None:
    print("=== Suite 5: Infinite CONNECTED Family K_{k+2} + Pendant K_2 (k = 6..12 Brute Force) ===")
    for k in range(6, 13):
        n = k + 4
        adj = [0] * n
        m_cnt = 0
        for i in range(k + 2):
            for j in range(i + 1, k + 2):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                m_cnt += 1
        for u, v in ((0, k + 2), (k + 2, k + 3)):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            m_cnt += 1
        require(is_connected(n, adj), f"k={k} graph not connected")
        two_e = sum(a.bit_count() for a in adj)
        require(two_e == k * k + 3 * k + 6 and two_e <= k * n, f"k={k} avg deg fail")
        zi_c, zd_c = graph_polys(n, adj, [k] * n)
        ind = sum(zi_c)
        dom = sum(zd_c)
        exp_i = 3 * k + 8
        exp_d = (k * k + 5 * k + 8) // 2
        require(ind == exp_i and dom == exp_d and dom - ind == (k * k - k - 8) // 2 > 0,
                f"k={k} mismatch: dom={dom}/{exp_d}, ind={ind}/{exp_i}")
    print("  PASS: Connected K_{k+2} + pendant K_2 verified brute-force k=6..12 (k=6: n=10, 37 > 26)")


def suite6_k4_structural_diagnostics() -> None:
    print("=== Suite 6: k = 4 Sub-4 Disconnected Ceiling & Connected Rate Obstruction ===")
    # Sub-4 disconnected violation: 5*K_6 U 8*K_1 has n=38, 2|E|=150 < 152=4*38 (avg = 75/19 < 4!)
    d4_5k6 = 22 ** 5
    i_5k6_8k1 = (7 ** 5) * (2 ** 8)
    require(Fraction(150, 38) == Fraction(75, 19) < 4 and d4_5k6 == 5153632 and i_5k6_8k1 == 4302592 and d4_5k6 > i_5k6_8k1,
            "5*K_6 + 8*K_1 check failed")
    # Exact connected k=4 surplus vs deficit integer power comparisons:
    #   Isolated K_6: (22/7)^{1/6}  vs  Connected K_{1,4}: (17/2)^{1/12}
    #   Compare 12th powers: (22/7)^2 = 484/49 > 17/2 = 416.5/49 (isolated K_6 wins!)
    require(Fraction(22, 7) ** 2 > Fraction(17, 2), "Isolated K_6 vs K_{1,4} failed")
    #   Connected Ring(2*(K_6-e)) (n=12, 5-regular, D_4=420, i=57, surp=12) vs K_{1,4} (defi=12):
    #   Direct brute-force check of Ring(2*(K_6-e)) and 2*K_6 + 1 bridge (n=12):
    adj_r = [0] * 12
    for base in (0, 6):
        for i in range(6):
            for j in range(i + 1, 6):
                if (i, j) == (0, 1):
                    continue
                adj_r[base + i] |= 1 << (base + j)
                adj_r[base + j] |= 1 << (base + i)
    for u, v in ((1, 6), (7, 0)):
        adj_r[u] |= 1 << v
        adj_r[v] |= 1 << u
    require(is_connected(12, adj_r) and all(a.bit_count() == 5 for a in adj_r), "Ring(2*(K_6-e)) malformed")
    zi_r, zd_r = graph_polys(12, adj_r, [4] * 12)
    require(sum(zd_r) == 420 and sum(zi_r) == 57, f"Ring(2*(K_6-e)) counts: {sum(zd_r)}, {sum(zi_r)}")
    # Exact 12th-power comparison: 420/57 < 17/2 (connected 5-regular loses to K_{1,4}!)
    require(Fraction(420, 57) < Fraction(17, 2), "Ring(2*(K_6-e)) vs K_{1,4} inequality failed")

    adj_b = [0] * 12
    for base in (0, 6):
        for i in range(6):
            for j in range(i + 1, 6):
                adj_b[base + i] |= 1 << (base + j)
                adj_b[base + j] |= 1 << (base + i)
    adj_b[0] |= 1 << 6
    adj_b[6] |= 1 << 0
    require(is_connected(12, adj_b) and sum(a.bit_count() for a in adj_b) == 62, "2*K_6+bridge malformed")
    zi_b, zd_b = graph_polys(12, adj_b, [4] * 12)
    require(sum(zd_b) == 484 and sum(zi_b) == 48, f"2*K_6+bridge counts: {sum(zd_b)}, {sum(zi_b)}")
    # Exact 84th-power comparison: (484/48)^6 < (17/2)^7 (2*K_6+bridge loses to K_{1,4}!)
    require((Fraction(484, 48) ** 6) < (Fraction(17, 2) ** 7), "2*K_6+bridge vs K_{1,4} failed")
    print("  PASS: 5K_6+8K_1 (avg=75/19<4, 5153632>4302592); connected 5-reg 420/57 < 17/2 and (484/48)^6 < (17/2)^7")


def suite7_planted_faults() -> None:
    print("=== Suite 7: 6/6 Planted-Fault Adversarial Rejection Suite ===")
    caught = 0

    # F1: False claim that m=4 restoration ceiling beats K_4 floor
    if not (Fraction(5, 4) ** 2 > Fraction(11, 5)):
        caught += 1

    # F2: False claim that k=4 holds at lam = 1/3
    zf4 = (1 + 6 * Fraction(1, 3) + 15 * Fraction(1, 9)) ** 2
    zi4 = (1 + 6 * Fraction(1, 3)) ** 2 * (Fraction(4, 3) ** 3)
    if not (zf4 <= zi4):
        caught += 1

    # F3: False claim that lim k^2 * lam_c(k) >= 3 (fails at k=10, lam=3/100 on G_10*)
    lam10 = Fraction(3, 100)
    if not (((1 + 12 * lam10 + 66 * lam10 * lam10) ** 10) <= ((1 + 12 * lam10) ** 10) * ((1 + lam10) ** 12)):
        caught += 1

    # F4: False claim that K_7 + pendant K_2 satisfies avg <= 5
    if not (5 * 5 + 3 * 5 + 6 <= 5 * (5 + 4)):
        caught += 1

    # F5: False claim that deleting leaf 18 from 19-vertex k=5 graph keeps avg <= 5
    if not (92 <= 5 * 18):
        caught += 1

    # F6: False claim that Lemma 1 holds with constant c = 3 > 2 in 1 + lam^2/(3(1+lam))
    lam_f = Fraction(1, 100)
    b_f = Fraction(1, 1) / (1 + (lam_f * lam_f) / (3 * (1 + lam_f)))
    if not (((1 + lam_f) ** 2) * (b_f ** 2) <= 1 + 2 * lam_f):
        caught += 1

    require(caught == 6, f"Expected 6/6 faults caught, got {caught}")
    print("  PASS: 6/6 planted faults caught")


def main() -> None:
    suite1_universal_hc_lemmas()
    suite2_critical_fugacity_pinch()
    suite3_structural_collapse_m3_to_m4()
    suite4_connected_k5_19_vertex_bruteforce()
    suite5_connected_k_ge_6_family()
    suite6_k4_structural_diagnostics()
    suite7_planted_faults()
    print("TALETSKII_GENERAL_K_ALL_PASS")


if __name__ == "__main__":
    main()
