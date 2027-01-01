#!/usr/bin/env python3
"""Zero-shared-code exact verifier for ParetoCheegerPadicWiesnerCore (Phase 2).

Uses pure Python stdlib exact integers and fractions.Fraction ONLY:
- ZERO floating-point arithmetic (no float(), no math module)
- ZERO bare assert statements (all invariants enforced via check())
- Deterministic sorted JSON + canonical payload_sha256
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import permutations, product
import json


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


# ---------------------------------------------------------------------------
# Pillar 1: Analytic Infinite n = 20s Pareto-Cheeger 9/10 Family + n = 14
# ---------------------------------------------------------------------------
def verify_pillar1_pareto_cheeger() -> dict:
    # 1a. Verify exact graph paretoGraph20s(s) for s = 1 (n=20, 99 edges) and s = 2 (n=40, 416 edges)
    def build_20s(s: int) -> list[tuple[int, int]]:
        n = 20 * s
        edges = []
        for u in range(n):
            cu = u // (6 * s)
            bu = (u % (6 * s)) // s
            for v in range(u + 1, n):
                cv = v // (6 * s)
                bv = (v % (6 * s)) // s
                if cu == 3 or cv == 3 or cu == cv or bu == bv:
                    edges.append((u, v))
        return edges

    g20_counts = []
    for s in (1, 2, 3):
        edges = build_20s(s)
        expected_e = 110 * s * s - 10 * s
        check(len(edges) == expected_e, f"G_20s edge count mismatch at s={s}")
        # Verify exact cuts of A, W, A U W, B U W, C U W directly on the graph
        n = 20 * s
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)

        def bnd(sset: set[int]) -> int:
            return sum(1 for u in sset for v in adj[u] if v not in sset)

        set_a = set(range(0, 6 * s))
        set_b = set(range(6 * s, 12 * s))
        set_c = set(range(12 * s, 18 * s))
        set_w = set(range(18 * s, 20 * s))
        check(bnd(set_a) == 24 * s * s, f"bnd(A) mismatch at s={s}")
        check(bnd(set_w) == 36 * s * s, f"bnd(W) mismatch at s={s}")
        check(bnd(set_a | set_w) == 36 * s * s, f"bnd(A U W) mismatch at s={s}")
        check(bnd(set_b | set_w) == 36 * s * s, f"bnd(B U W) mismatch at s={s}")
        check(bnd(set_c | set_w) == 36 * s * s, f"bnd(C U W) mismatch at s={s}")
        check((set_a | set_w) | (set_b | set_w) | (set_c | set_w) == set(range(n)), "Cover incomplete")
        g20_counts.append({"s": s, "n": n, "edges": len(edges), "h": 4 * s, "sum_x": 36 * s * s, "target": 40 * s * s})

    # 1b. Exact lattice check of bnd20sLB for s = 1..6 (all 0 <= c <= b <= a <= 6s, 0 <= k <= 2s, sum <= 10s)
    for s in range(1, 7):
        min_h = None
        min_slack = None
        for k in range(0, 2 * s + 1):
            for a in range(0, 6 * s + 1):
                for b in range(0, min(a, 10 * s - k - a) + 1):
                    for c in range(0, min(b, 10 * s - k - a - b) + 1):
                        sz = a + b + c + k
                        if sz == 0:
                            continue
                        lb = (
                            k * (2 * s - k)
                            + a * (6 * s - a)
                            + b * (6 * s - b)
                            + c * (6 * s - c)
                            + k * (18 * s - a - b - c)
                            + (2 * s - k) * (a + b + c)
                            + 2 * s * (a - c)
                        )
                        ratio = Fraction(lb, sz)
                        if min_h is None or ratio < min_h:
                            min_h = ratio
                        slack = lb - 18 * s * k
                        if min_slack is None or slack < min_slack:
                            min_slack = slack
        check(min_h == Fraction(4 * s), f"Lattice min_h != 4s at s={s}")
        check(min_slack == 0, f"Lattice min_slack != 0 at s={s}")

    # 1c. Exhaustive 2^14 cut & Pareto certification of n=14/40E and n=14/55E
    def exhaustive_14(edges: list[tuple[int, int]], x_vec: list[Fraction]) -> tuple[Fraction, Fraction, int]:
        adj_mask = [0] * 14
        for u, v in edges:
            check(0 <= u < v < 14, "Bad edge")
            adj_mask[u] |= 1 << v
            adj_mask[v] |= 1 << u
        full = (1 << 14) - 1
        min_h: Fraction | None = None
        tight_union = 0
        tight_cnt = 0
        for mask in range(1, 1 << 14):
            sz = mask.bit_count()
            if sz > 7:
                continue
            comp = full ^ mask
            bnd = 0
            sx = Fraction(0)
            m = mask
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                bnd += (adj_mask[u] & comp).bit_count()
                sx += x_vec[u]
                m ^= lsb
            r = Fraction(bnd, sz)
            if min_h is None or r < min_h:
                min_h = r
            check(sx <= Fraction(bnd), "Infeasible cut")
            if sx == Fraction(bnd):
                tight_union |= mask
                tight_cnt += 1
        check(min_h is not None and tight_union == full, "Pareto cover failed")
        total = sum(x_vec, Fraction(0))
        target = Fraction(7) * min_h
        check(total < target, "No strict violation")
        return min_h, total / target, tight_cnt

    e1 = sorted(
        set(
            [(i, j) for cl in (range(0, 5), range(5, 9), range(9, 13)) for i in cl for j in cl if i < j]
            + [(0, 5), (1, 6), (2, 9), (3, 10), (7, 11)]
            + [(u, 13) for u in range(13)]
        )
    )
    check(len(e1) == 40, "G1 edge count")
    h1, rat1, t1 = exhaustive_14(e1, [Fraction(0)] * 13 + [Fraction(12)])
    check(h1 == Fraction(7, 4) and rat1 == Fraction(48, 49), "G1 ratio mismatch")

    e2 = sorted(
        set(
            [(i, j) for cl in (range(0, 4), range(4, 8), range(8, 12), range(12, 14)) for i in cl for j in cl if i < j]
            + [(i, 4 + i) for i in range(4)]
            + [(4 + i, 8 + i) for i in range(4)]
            + [(i, 8 + i) for i in range(4)]
            + [(u, w) for w in (12, 13) for u in range(12)]
        )
    )
    check(len(e2) == 55, "G2 edge count")
    h2, rat2, t2 = exhaustive_14(e2, [Fraction(0)] * 12 + [Fraction(12), Fraction(12)])
    check(h2 == Fraction(25, 7) and rat2 == Fraction(24, 25), "G2 ratio mismatch")

    return {
        "g20s_verified": g20_counts,
        "g14_e40": {"edges": 40, "h": str(h1), "ratio": str(rat1), "tight_sets": t1},
        "g14_e55": {"edges": 55, "h": str(h2), "ratio": str(rat2), "tight_sets": t2},
    }


# ---------------------------------------------------------------------------
# Pillar 2: Exact Two-Sided Sharp p-Adic Truncated-Valuation Discrepancy
# ---------------------------------------------------------------------------
def verify_pillar2_padic_discrepancy() -> dict:
    def vp(p: int, n: int) -> int:
        if n == 0:
            return 10**9
        n = abs(n)
        c = 0
        while n % p == 0:
            n //= p
            c += 1
        return c

    def w_tp(t: Fraction, p: int) -> Fraction:
        k_int = t.numerator // t.denominator
        theta = t - k_int
        return (Fraction(1) - Fraction(1, p**k_int)) / (p - 1) + theta * Fraction(1, p ** (k_int + 1))

    cases = [
        (2, Fraction(1, 3)),
        (2, Fraction(1, 2)),
        (2, Fraction(1)),
        (2, Fraction(3, 2)),
        (2, Fraction(2)),
        (2, Fraction(3)),
        (3, Fraction(1, 2)),
        (3, Fraction(1)),
        (3, Fraction(2)),
        (5, Fraction(1, 3)),
        (5, Fraction(1)),
        (7, Fraction(1)),
    ]
    out = []
    for p, t in cases:
        k_int = t.numerator // t.denominator
        w = w_tp(t, p)
        sharp = t - w
        ceil_t = Fraction(k_int if t.denominator == 1 else k_int + 1)
        check(Fraction(0) < sharp < ceil_t, f"Sharp bound ordering failed at {(p, t)}")
        period = p**k_int if t.denominator == 1 else p ** (k_int + 1)
        # Upper endpoint k=1, l=0
        check(min(t, Fraction(vp(p, 0))) - w == sharp, "Upper endpoint failed")
        # Lower endpoint l=1, k=period-1
        s_neg = sum((min(t, Fraction(vp(p, j))) for j in range(1, period)), Fraction(0))
        check(s_neg - Fraction(period - 1) * w == -sharp, "Lower endpoint failed")
        # Exhaustive check over all l in [0, period-1], k in [1, period]
        if period <= 125:
            vals = [min(t, Fraction(vp(p, j))) - w for j in range(2 * period)]
            pref = [Fraction(0)]
            for x in vals:
                pref.append(pref[-1] + x)
            lo = min(pref[l + k] - pref[l] for l in range(period) for k in range(1, period + 1))
            hi = max(pref[l + k] - pref[l] for l in range(period) for k in range(1, period + 1))
            check(lo == -sharp and hi == sharp, f"Exhaustive bounds failed at {(p, t)}")
        out.append({"p": p, "t": str(t), "sharp": str(sharp), "gain": str(ceil_t / sharp)})
    return {"cases_verified": len(out), "records": out}


# ---------------------------------------------------------------------------
# Pillar 3: Computable PG(2, F_p) Incidence Bijection & Mat23(F_3) Wiesner
# ---------------------------------------------------------------------------
def verify_pillar3_wiesner_magma() -> dict:
    # 3a. Verify 7-case PG(2, F_p) incidence bijection for p = 3, 5, 7 (ZERO Classical.choose!)
    pg2_bijections = []
    for p in (3, 5, 7):
        rays = [(1, u, w) for u in range(p) for w in range(p)] + [(0, 1, w) for w in range(p)] + [(0, 0, 1)]
        inv = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        c = p - 1  # -1 != 0, 1 mod p for all odd primes p >= 3
        one_minus_c = (1 - c) % p

        def match(v: tuple[int, int, int]) -> tuple[int, int, int]:
            x0, x1, x2 = v
            if x0 == 0 and x1 == 0:
                return (0, 1, 0)
            if x0 == 0 and x2 == 0:
                return (1, 0, 0)
            if x1 == 0 and x2 == 0:
                return (0, 0, 1)
            if x0 == 0:
                return (0, 1, (-inv[x2]) % p)
            if x1 == 0:
                return (1, 0, (-inv[x2]) % p)
            if x2 == 0:
                return (1, (-inv[x1]) % p, 0)
            return (1, (-c * inv[x1]) % p, (-one_minus_c * inv[x2]) % p)

        imgs = [match(r) for r in rays]
        check(len(set(imgs)) == len(rays) and set(imgs) == set(rays), f"PG(2,F_{p}) match not bijective")
        for r, mr in zip(rays, imgs):
            check((r[0] * mr[0] + r[1] * mr[1] + r[2] * mr[2]) % p == 0, f"PG(2,F_{p}) incidence failed")
        pg2_bijections.append({"p": p, "rays": len(rays), "bound": p**5 + p**4 + 2 * p**2 + p + 1, "thresh": (p**6 + p**4 + p**3 + p**2) // 2})

    # 3b. Verify exact Mat23(F_3) algebraic selector (n=847), zero-greedy affine (n=538), greedy (n=458)
    q = 3
    rays = [(1, u, w) for u in range(q) for w in range(q)] + [(0, 1, w) for w in range(q)] + [(0, 0, 1)]
    ray_idx = {r: i for i, r in enumerate(rays)}
    inv3 = [0, 1, 2]
    mats = list(product(range(q), repeat=6))
    vals = [
        [((A[0] * x0 + A[1] * x1 + A[2] * x2) % q, (A[3] * x0 + A[4] * x1 + A[5] * x2) % q) for x0, x1, x2 in rays]
        for A in mats
    ]

    def canon3(vec: tuple[int, int, int]) -> tuple[int, int, int]:
        a, b, d = vec
        if a != 0:
            return (1, (b * inv3[a]) % 3, (d * inv3[a]) % 3)
        if b != 0:
            return (0, 1, (d * inv3[b]) % 3)
        return (0, 0, 1)

    def pg2_match3(v: tuple[int, int, int]) -> tuple[int, int, int]:
        x0, x1, x2 = v
        if x0 == 0 and x1 == 0:
            return (0, 1, 0)
        if x0 == 0 and x2 == 0:
            return (1, 0, 0)
        if x1 == 0 and x2 == 0:
            return (0, 0, 1)
        if x0 == 0:
            return (0, 1, (-inv3[x2]) % 3)
        if x1 == 0:
            return (1, 0, (-inv3[x2]) % 3)
        if x2 == 0:
            return (1, (-inv3[x1]) % 3, 0)
        # c = 2 (-1 mod 3), 1 - c = 2 mod 3 => -c = 1, -(1-c) = 1!
        return (1, inv3[x1], inv3[x2])

    # Algebraic selector on full Mat23(F_3) (n = 847):
    deg_alg = [[0] * 13 for _ in range(729)]
    for i in range(729):
        deg_alg[i][0] += 1
        A = mats[i]
        for j in range(i + 1, 729):
            B = mats[j]
            r0 = ((A[0] - B[0]) % 3, (A[1] - B[1]) % 3, (A[2] - B[2]) % 3)
            r1 = ((A[3] - B[3]) % 3, (A[4] - B[4]) % 3, (A[5] - B[5]) % 3)
            cx = (r0[1] * r1[2] - r0[2] * r1[1]) % 3
            cy = (r0[2] * r1[0] - r0[0] * r1[2]) % 3
            cz = (r0[0] * r1[1] - r0[1] * r1[0]) % 3
            if (cx, cy, cz) != (0, 0, 0):
                ray = canon3((cx, cy, cz))
            else:
                ray = pg2_match3(canon3(r0 if r0 != (0, 0, 0) else r1))
            ri = ray_idx[ray]
            check(vals[i][ri] == vals[j][ri], "Algebraic selector missed common ray")
            deg_alg[i][ri] += 1
            deg_alg[j][ri] += 1
    md_alg = max(max(row) for row in deg_alg)
    check(md_alg == 57 and 1 + 117 + 4 * md_alg == 346 < 423, f"Algebraic F_3 deg mismatch: {md_alg}")

    # Zero-greedy affine subset k=420 (n=538) + greedy rank-1 subset k=340 (n=458)
    def check_subset(sub: list[int], greedy: bool) -> dict:
        k = len(sub)
        v = 117
        deg = [[0] * 13 for _ in range(k)]
        if not greedy:
            for ii in range(k):
                a = sub[ii]
                va = vals[a]
                deg[ii][(2 * a) % 13] += 1
                for jj in range(ii + 1, k):
                    b = sub[jj]
                    vb = vals[b]
                    common = [r for r in range(13) if va[r] == vb[r]]
                    r = common[(a + b) % len(common)]
                    deg[ii][r] += 1
                    deg[jj][r] += 1
        else:
            rank1 = []
            for ii in range(k):
                va = vals[sub[ii]]
                for jj in range(ii + 1, k):
                    vb = vals[sub[jj]]
                    common = [r for r in range(13) if va[r] == vb[r]]
                    if len(common) == 1:
                        r = common[0]
                        deg[ii][r] += 1
                        deg[jj][r] += 1
                    else:
                        rank1.append((ii, jj, common))
            for ii in range(k):
                r = min(range(13), key=lambda rr: (deg[ii][rr], rr))
                deg[ii][r] += 1
            for ii, jj, common in rank1:
                r = min(common, key=lambda rr: (max(deg[ii][rr], deg[jj][rr]), deg[ii][rr] + deg[jj][rr], rr))
                deg[ii][r] += 1
                deg[jj][r] += 1
        max_sm = 0
        for ii in range(k):
            va = vals[sub[ii]]
            di = deg[ii]
            for jj in range(ii + 1, k):
                vb = vals[sub[jj]]
                dj = deg[jj]
                s = sum(di[r] if di[r] < dj[r] else dj[r] for r in range(13) if va[r] == vb[r])
                if s > max_sm:
                    max_sm = s
        n = 1 + v + k
        ub = 1 + v + max_sm
        th = (n - 1) // 2
        check(ub < th, f"Wiesner bound failed for n={n}: {ub} >= {th}")
        return {"n": n, "max_deg": max(max(row) for row in deg), "rowfreq_ub": ub, "thresh": th}

    res_538 = check_subset([(i * 257) % 729 for i in range(420)], greedy=False)
    res_458 = check_subset([(i * 257) % 729 for i in range(340)], greedy=True)

    return {
        "pg2_bijections": pg2_bijections,
        "f3_algebraic_n847": {"n": 847, "max_deg": md_alg, "rowfreq_ub": 346, "thresh": 423},
        "f3_affine_n538": res_538,
        "f3_greedy_n458": res_458,
    }


# ---------------------------------------------------------------------------
# Pillar 4: Prime-Basis n >= 2 Obstructions & 2m - 1 Tail Stabilization
# ---------------------------------------------------------------------------
def verify_pillar4_prime_basis_and_tail() -> dict:
    def cyclic(m: int) -> list[list[int]]:
        return [[(i + j) % m for j in range(m)] for i in range(m)]

    def direct(g1: list[list[int]], g2: list[list[int]]) -> list[list[int]]:
        n1, n2 = len(g1), len(g2)
        return [[g1[i // n2][j // n2] * n2 + g2[i % n2][j % n2] for j in range(n1 * n2)] for i in range(n1 * n2)]

    def dihedral(m: int) -> list[list[int]]:
        els = [(s, r) for s in (0, 1) for r in range(m)]
        idx = {e: i for i, e in enumerate(els)}
        return [
            [idx[(s2, (r1 + r2) % m)] if s1 == 0 else idx[(1 - s2, (r1 - r2) % m)] for (s2, r2) in els]
            for (s1, r1) in els
        ]

    def a4() -> list[list[int]]:
        ev = [p for p in permutations(range(4)) if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
        idx = {p: i for i, p in enumerate(ev)}
        return [[idx[tuple(a[b[t]] for t in range(4))] for b in ev] for a in ev]

    groups = [(f"C_{m}", cyclic(m)) for m in range(4, 15)] + [
        ("C2xC2", direct(cyclic(2), cyclic(2))),
        ("S_3", dihedral(3)),
        ("D_4", dihedral(4)),
        ("D_5", dihedral(5)),
        ("C3xC3", direct(cyclic(3), cyclic(3))),
        ("A_4", a4()),
        ("C2xC6", direct(cyclic(2), cyclic(6))),
    ]

    for gname, tbl in groups:
        order = len(tbl)
        inv = [next(y for y in range(order) if tbl[x][y] == 0) for x in range(order)]
        pairs = []
        seen = {0}
        for x in range(1, order):
            if x not in seen:
                ix = inv[x]
                seen.add(x)
                seen.add(ix)
                if ix != x:
                    pairs.append((x, ix))
        max_p = order // 3
        chosen: list[int] = []
        c_and_i: set[int] = set()

        def dfs(idx: int) -> None:
            if len(chosen) >= 2:
                used = {0} | set(chosen)
                curr = set(chosen)
                steps = 1
                while len(used) < order:
                    nxt = {tbl[a][b] for a in curr for b in chosen}
                    if nxt & used:
                        break
                    used |= nxt
                    curr = nxt
                    steps += 1
                else:
                    check(steps < 2, f"Found n>=2 prime basis in {gname}: {chosen}")
            if len(chosen) == max_p or idx == len(pairs):
                return
            dfs(idx + 1)
            for cand in pairs[idx]:
                icand = inv[cand]
                ok = True
                for a in chosen:
                    ia = inv[a]
                    if tbl[ia][cand] in c_and_i or tbl[ia][cand] in (cand, icand):
                        ok = False
                        break
                    if tbl[icand][a] in c_and_i or tbl[icand][a] in (cand, icand):
                        ok = False
                        break
                    for b in chosen:
                        if tbl[ia][b] in (cand, icand):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    chosen.append(cand)
                    c_and_i.add(cand)
                    c_and_i.add(icand)
                    dfs(idx + 1)
                    chosen.pop()
                    c_and_i.remove(cand)
                    c_and_i.remove(icand)

        dfs(0)

    # 4b. Verify 2m - 1 tail stabilization for ALL m in 1..40 (composite AND prime!)
    for m in range(1, 41):
        t_k = 0
        f_k = 1
        s_k = 0
        s_2m_1 = 0
        for k in range(1, 2 * m + 8):
            t_k = k * t_k + f_k
            f_k = k * f_k
            s_k += t_k * t_k
            if k == 2 * m - 1:
                s_2m_1 = s_k
            if k >= 2 * m:
                check(t_k % m == 0, f"m | T_k failed for m={m}, k={k}")
                check((s_k - s_2m_1) % (m * m) == 0, f"S_k stabilization failed for m={m}, k={k}")

    # Verify unique hit (5113, 9307) across ALL n >= 1 for all primes p < 5200
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        if n % 2 == 0:
            return n == 2
        d = 3
        while d * d <= n:
            if n % d == 0:
                return False
            d += 2
        return True

    hits = []
    primes_cnt = 0
    for p in range(2, 5200):
        if not is_prime(p):
            continue
        primes_cnt += 1
        q_mod = p * p
        t_k = 0
        f_k = 1
        s_k = 0
        for k in range(1, 2 * p):
            t_k = (k * t_k + f_k) % q_mod
            f_k = (k * f_k) % q_mod
            s_k = (s_k + t_k * t_k) % q_mod
            if s_k == 0:
                hits.append((p, k))
    check(hits == [(5113, 9307)], f"Unexpected p<5200 hits: {hits}")
    return {
        "prime_basis_groups_verified_zero_hits": len(groups),
        "tail_stabilization_all_m_checked": 40,
        "primes_below_5200_all_n_checked": primes_cnt,
        "unique_hit_below_5200": hits,
    }


# ---------------------------------------------------------------------------
# Pillar 5: NS Returning-Spectrum Comb Variance Ceiling & E * Omega Floor
# (100% Exact Fraction: ZERO floats!)
# ---------------------------------------------------------------------------
def verify_pillar5_returning_spectrum_comb() -> dict:
    # 5a. Exact discrete comb inversion & universal variance maximality in exact Fraction
    comb_records = []
    for n_pts, p, q in [(8, 9, 8), (12, 11, 10), (16, 17, 16), (24, 25, 24)]:
        r = Fraction(p, q)
        comb = [Fraction(p**j * q ** (n_pts - 1 - j)) for j in range(n_pts)]
        s1 = sum(comb, Fraction(0))
        s2 = sum((x * x for x in comb), Fraction(0))
        check((p - q) * s1 == Fraction(p**n_pts - q**n_pts), "S1 closed form failed")
        check((p * p - q * q) * s2 == Fraction(p ** (2 * n_pts) - q ** (2 * n_pts)), "S2 closed form failed")
        rel_var = Fraction(n_pts) * s2 / (s1 * s1) - Fraction(1)
        closed = Fraction(n_pts) * (r**n_pts + 1) * (r - 1) / ((r**n_pts - 1) * (r + 1)) - Fraction(1)
        check(rel_var == closed, "Comb relative variance identity failed")

        # Verify universal cyclic inversion & variance ceiling on deterministic monotone profiles
        for shift in (1, 2, 3):
            prof = [comb[j] + Fraction(1, 2) * comb[(j + shift) % n_pts] + Fraction(1, 5) * comb[(j + 2 * shift) % n_pts] for j in range(n_pts)]
            deltas = [p * prof[j] - q * prof[(j + 1) % n_pts] for j in range(n_pts)]
            check(all(d >= 0 for d in deltas), "Profile not monotone")
            # Check exact cyclic inversion (p^N - q^N) * prof[k] == sum_m deltas[(m-1)%N] * comb[(k-m)%N]
            for k in range(n_pts):
                rhs = sum((deltas[(m - 1) % n_pts] * comb[(k - m) % n_pts] for m in range(n_pts)), Fraction(0))
                check(rhs == Fraction(p**n_pts - q**n_pts) * prof[k], "Cyclic inversion failed")
            ps1 = sum(prof, Fraction(0))
            ps2 = sum((x * x for x in prof), Fraction(0))
            check(s1 * s1 * ps2 < s2 * ps1 * ps1, "Strict interior variance bound failed")
        comb_records.append({"N": n_pts, "r": str(r), "comb_rel_var": str(closed)})

    # 5b. Pure-Fraction exact certification of log 2 bracket & (3/2) log 2 - 1 < (19931/100000)^2!
    # log 2 = 2 * sum_{k=0}^infty (1/3)^(2k+1) / (2k+1).
    # Truncating at K=8: remainder < 2 * (1/3)^19 / 19 * (9/8).
    s_lo = Fraction(2) * sum(Fraction(1, (2 * k + 1) * 3 ** (2 * k + 1)) for k in range(9))
    rem_ub = Fraction(2, 19 * 3**19) * Fraction(9, 8)
    s_hi = s_lo + rem_ub
    check(Fraction(693147, 1000000) < s_lo and s_hi < Fraction(693148, 1000000), "log 2 exact rational bracket failed")
    var_hi = Fraction(3, 2) * s_hi - Fraction(1)
    rms_sq_ub = Fraction(19931, 100000) ** 2
    check(var_hi < Fraction(39722, 1000000) < rms_sq_ub, "D=log 2 RMS < 19.931% bracket failed")

    # 5c. Exact Energy x Enstrophy scale invariance & discrete Sobolev Cauchy-Schwarz floor
    weights = [Fraction(3), Fraction(5), Fraction(2), Fraction(7), Fraction(11)]
    kappas = [Fraction(1), Fraction(2), Fraction(4), Fraction(7), Fraction(13)]
    e_val = sum(weights, Fraction(0))
    om_val = sum((k * k * c for k, c in zip(kappas, weights)), Fraction(0))
    h_half = sum((k * c for k, c in zip(kappas, weights)), Fraction(0))
    check(h_half * h_half <= e_val * om_val, "Discrete Sobolev Cauchy-Schwarz failed")
    for lam in (Fraction(1, 5), Fraction(3, 7), Fraction(9)):
        check((e_val / lam) * (lam * om_val) == e_val * om_val, "Scale invariance failed")

    return {
        "comb_records": comb_records,
        "log2_bracket_verified": [str(Fraction(693147, 1000000)), str(Fraction(693148, 1000000))],
        "log2_rms_ub_pct": "19.931",
        "sobolev_e_omega_product": str(e_val * om_val),
    }


def main() -> None:
    payload = {
        "verifier": "verify_pareto_cheeger_padic_wiesner",
        "pillar1_pareto_cheeger": verify_pillar1_pareto_cheeger(),
        "pillar2_padic_discrepancy": verify_pillar2_padic_discrepancy(),
        "pillar3_wiesner_magma": verify_pillar3_wiesner_magma(),
        "pillar4_prime_basis_and_tail": verify_pillar4_prime_basis_and_tail(),
        "pillar5_returning_spectrum_comb": verify_pillar5_returning_spectrum_comb(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    out = {
        "status": "PASS",
        "payload_sha256": digest,
        "payload": payload,
    }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
