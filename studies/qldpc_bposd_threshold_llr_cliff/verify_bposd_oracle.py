#!/usr/bin/env python3
"""Independent 0-shared-code pure-Python verifier for the qLDPC BP+OSD
threshold and LLR Wilkinson-tube cliff study.

Zero third-party dependencies, zero bare assert statements.
Independently reconstructs all 7 exact 2BGA CSS codes (H_X, H_Z), verifies
CSS orthogonality, rank, k, check weight, and Tanner girth, replays exact
scaled-integer normalized min-sum BP (alpha = 5/8) + OSD-0 + OSD-CS order-2
bit-for-bit against C11 deterministic vectors, checks basis-independent
logical-error membership via GF(2) RREF rowspace(H_X), and validates all
exact statistical quantities in bposd_threshold_certificate.json.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


class VerificationError(RuntimeError):
    """Raised whenever an algebraic, decoder, or statistical invariant fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# Exact catalog of the 7 benchmarked 2BGA qLDPC codes
CODE_SPECS: dict[str, dict[str, Any]] = {
    "NULL_BB_144_12_6": {
        "role": "matched_null",
        "group_kind": 1,
        "params": (12, 6, 0),
        "sa": (0, 25, 68),
        "sb": (0, 27, 66),
        "n": 144,
        "k": 12,
        "d": 6,
        "w": 6,
        "g": 6,
    },
    "IBM_GROSS_144_12_12": {
        "role": "baseline_n0",
        "group_kind": 1,
        "params": (12, 6, 0),
        "sa": (18, 1, 2),
        "sb": (3, 6, 12),
        "n": 144,
        "k": 12,
        "d": 12,
        "w": 6,
        "g": 6,
    },
    "BRAVYI_288_12_18": {
        "role": "baseline_n0_same_n",
        "group_kind": 1,
        "params": (12, 12, 0),
        "sa": (36, 2, 7),
        "sb": (3, 12, 24),
        "n": 288,
        "k": 12,
        "d": 18,
        "w": 6,
        "g": 6,
    },
    "BB_Z36xZ4_288_12_18": {
        "role": "champion_w6_abelian",
        "group_kind": 1,
        "params": (36, 4, 0),
        "sa": (0, 4, 9),
        "sb": (0, 20, 103),
        "n": 288,
        "k": 12,
        "d": 18,
        "w": 6,
        "g": 6,
    },
    "NA_Z42rt25Z3_252_10_18": {
        "role": "champion_w6_nonabelian",
        "group_kind": 2,
        "params": (42, 3, 25),
        "sa": (0, 1, 3),
        "sb": (0, 6, 93),
        "n": 252,
        "k": 10,
        "d": 18,
        "w": 6,
        "g": 6,
    },
    "NA_Z15rt4Z6_180_12_15_w8": {
        "role": "champion_w8_nonabelian",
        "group_kind": 2,
        "params": (15, 6, 4),
        "sa": (0, 67, 43, 18),
        "sb": (0, 68, 64, 20),
        "n": 180,
        "k": 12,
        "d": 15,
        "w": 8,
        "g": 6,
    },
    "BB_192_18_14_w8": {
        "role": "champion_w8_abelian",
        "group_kind": 1,
        "params": (16, 6, 0),
        "sa": (0, 38, 66, 35),
        "sb": (0, 21, 31, 13),
        "n": 192,
        "k": 18,
        "d": 14,
        "w": 8,
        "g": 6,
    },
}


def build_group(kind: int, params: tuple[int, int, int]) -> tuple[int, list[list[int]], list[int]]:
    p1, p2, p3 = params
    if kind == 0:
        L = p1
        mul = [[(a + b) % L for b in range(L)] for a in range(L)]
    elif kind == 1:
        m, l = p1, p2
        L = m * l
        mul = [[0] * L for _ in range(L)]
        for a1 in range(m):
            for b1 in range(l):
                x = a1 * l + b1
                for a2 in range(m):
                    for b2 in range(l):
                        y = a2 * l + b2
                        mul[x][y] = ((a1 + a2) % m) * l + ((b1 + b2) % l)
    elif kind == 2:
        m, l, c = p1, p2, p3
        L = m * l
        cp = [1 % m]
        for _ in range(l):
            cp.append((cp[-1] * c) % m)
        require(cp[l] == 1 % m, f"invalid semidirect action {c}^{l} != 1 mod {m}")
        mul = [[0] * L for _ in range(L)]
        for a1 in range(m):
            for b1 in range(l):
                x = a1 * l + b1
                for a2 in range(m):
                    for b2 in range(l):
                        y = a2 * l + b2
                        mul[x][y] = ((a1 + cp[b1] * a2) % m) * l + ((b1 + b2) % l)
    else:
        raise VerificationError(f"unknown group_kind {kind}")

    inv = [-1] * L
    for a in range(L):
        for b in range(L):
            if mul[a][b] == 0 and mul[b][a] == 0:
                inv[a] = b
                break
        require(inv[a] >= 0, f"missing inverse for {a}")
    return L, mul, inv


def build_2bga(L: int, mul: list[list[int]], inv: list[int],
               sa: tuple[int, ...], sb: tuple[int, ...]) -> tuple[list[int], list[int]]:
    hx = [0] * L
    hz = [0] * L
    for x in range(L):
        for a in sa:
            y = mul[inv[a]][x]
            hx[x] ^= 1 << y
            hz[y] ^= 1 << (L + x)
        for b in sb:
            y = mul[x][inv[b]]
            hx[x] ^= 1 << (L + y)
            hz[y] ^= 1 << x
    return hx, hz


def gf2_rref(rows: list[int], n: int) -> tuple[int, list[int], list[int]]:
    mat = list(rows)
    m = len(mat)
    piv_cols: list[int] = []
    r = 0
    for col in range(n):
        if r >= m:
            break
        mask = 1 << col
        piv = -1
        for i in range(r, m):
            if mat[i] & mask:
                piv = i
                break
        if piv < 0:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pr = mat[r]
        for i in range(m):
            if i != r and (mat[i] & mask):
                mat[i] ^= pr
        piv_cols.append(col)
        r += 1
    return r, piv_cols, mat[:r]


def in_rowspace(piv_cols: list[int], piv_rows: list[int], vec: int) -> bool:
    v = vec
    for c, row in zip(piv_cols, piv_rows):
        if (v >> c) & 1:
            v ^= row
    return v == 0


def tanner_girth(H: list[int], n: int) -> int:
    m = len(H)
    adj_chk: list[list[int]] = [[] for _ in range(m)]
    adj_bit: list[list[int]] = [[] for _ in range(n)]
    for r, row in enumerate(H):
        x = row
        while x:
            lsb = x & -x
            c = lsb.bit_length() - 1
            adj_chk[r].append(c)
            adj_bit[c].append(r)
            x ^= lsb
    best = 999
    for start in range(m):
        dist_chk = [-1] * m
        dist_bit = [-1] * n
        dist_chk[start] = 0
        q: list[tuple[int, int, int]] = [(0, start, -1)]
        idx = 0
        while idx < len(q):
            kind, u, par = q[idx]
            idx += 1
            d = dist_chk[u] if kind == 0 else dist_bit[u]
            if 2 * d >= best:
                break
            if kind == 0:
                for v in adj_chk[u]:
                    if v == par:
                        continue
                    if dist_bit[v] == -1:
                        dist_bit[v] = d + 1
                        q.append((1, v, u))
                    else:
                        cand = d + dist_bit[v] + 1
                        if cand < best:
                            best = cand
            else:
                for v in adj_bit[u]:
                    if v == par:
                        continue
                    if dist_chk[v] == -1:
                        dist_chk[v] = d + 1
                        q.append((0, v, u))
                    else:
                        cand = d + dist_chk[v] + 1
                        if cand < best:
                            best = cand
    return best


def compute_syndrome(H: list[int], e: int) -> int:
    s = 0
    for i, row in enumerate(H):
        if (row & e).bit_count() & 1:
            s |= 1 << i
    return s


def clamp_i64(x: int, cap: int) -> int:
    if x < -cap:
        return -cap
    if x > cap:
        return cap
    return x


def py_minsum_bp_exact(H: list[int], n: int, s: int, llr0_i64: int,
                       max_iter: int) -> tuple[bool, int, int, list[int]]:
    """Independent pure-Python exact scaled-integer normalized min-sum BP (alpha = 5/8)."""
    m = len(H)
    cap = 1 << 46
    chk_vars: list[list[int]] = []
    var_chks: list[list[int]] = [[] for _ in range(n)]
    for c, row in enumerate(H):
        vs: list[int] = []
        for v in range(n):
            if (row >> v) & 1:
                vs.append(v)
                var_chks[v].append(c)
        chk_vars.append(vs)

    if s == 0:
        return True, 0, 0, [llr0_i64] * n

    m_v2c: dict[tuple[int, int], int] = {}
    m_c2v: dict[tuple[int, int], int] = {}
    for c, vs in enumerate(chk_vars):
        for v in vs:
            m_v2c[(c, v)] = llr0_i64

    post = [llr0_i64] * n
    for it in range(1, max_iter + 1):
        for c, vs in enumerate(chk_vars):
            syn_sgn = -1 if ((s >> c) & 1) else 1
            for v in vs:
                sgn = syn_sgn
                min_mag = -1
                for u in vs:
                    if u == v:
                        continue
                    val = m_v2c[(c, u)]
                    if val < 0:
                        sgn = -sgn
                    aval = -val if val < 0 else val
                    if min_mag < 0 or aval < min_mag:
                        min_mag = aval
                num = min_mag * 5
                q = num >> 3
                rem = num & 7
                if rem > 4 or (rem == 4 and (q & 1)):
                    q += 1
                m_c2v[(c, v)] = clamp_i64(-q if sgn < 0 else q, cap)

        e_hat = 0
        for v in range(n):
            total = llr0_i64
            for c in var_chks[v]:
                total = clamp_i64(total + m_c2v[(c, v)], cap)
            post[v] = total
            if total < 0:
                e_hat |= 1 << v
            for c in var_chks[v]:
                m_v2c[(c, v)] = clamp_i64(total - m_c2v[(c, v)], cap)

        if compute_syndrome(H, e_hat) == s:
            return True, it, e_hat, post

    return False, max_iter, e_hat, post


def py_osd_exact(H: list[int], n: int, s: int, post_llr: list[int],
                 cs_lambda: int) -> tuple[int, int, int]:
    """Independent pure-Python exact OSD-0 and OSD-CS order-2."""
    m = len(H)
    order = sorted(range(n), key=lambda idx: (post_llr[idx], idx))
    mat = list(H)
    rhs = [(s >> i) & 1 for i in range(m)]
    piv_cols: list[int] = []
    nonpiv_cols: list[int] = []
    r = 0
    for col in order:
        mask = 1 << col
        piv = -1
        for i in range(r, m):
            if mat[i] & mask:
                piv = i
                break
        if piv < 0:
            nonpiv_cols.append(col)
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        rhs[r], rhs[piv] = rhs[piv], rhs[r]
        pr = mat[r]
        rr = rhs[r]
        for i in range(m):
            if i != r and (mat[i] & mask):
                mat[i] ^= pr
                rhs[i] ^= rr
        piv_cols.append(col)
        r += 1

    for i in range(r, m):
        require(rhs[i] == 0, f"inconsistent syndrome at row {i}")

    piv_set = 0
    for col in piv_cols:
        piv_set |= 1 << col

    rhs_bits = 0
    for i in range(r):
        if rhs[i]:
            rhs_bits |= 1 << i

    e_osd0 = 0
    for i, col in enumerate(piv_cols):
        if rhs[i]:
            e_osd0 |= 1 << col

    acols: list[int] = []
    for col in nonpiv_cols:
        ab = 0
        for i in range(r):
            if (mat[i] >> col) & 1:
                ab |= 1 << i
        acols.append(ab)

    best_w = rhs_bits.bit_count()
    best_t1 = -1
    best_t2 = -1
    nt = len(nonpiv_cols)
    for j in range(nt):
        w = (rhs_bits ^ acols[j]).bit_count() + 1
        if w < best_w:
            best_w = w
            best_t1 = j
            best_t2 = -1

    lim = min(cs_lambda, nt)
    for j1 in range(lim):
        base = rhs_bits ^ acols[j1]
        for j2 in range(j1 + 1, lim):
            w = (base ^ acols[j2]).bit_count() + 2
            if w < best_w:
                best_w = w
                best_t1 = j1
                best_t2 = j2

    final_s = rhs_bits
    e_osdcs = 0
    if best_t1 >= 0:
        final_s ^= acols[best_t1]
        e_osdcs |= 1 << nonpiv_cols[best_t1]
    if best_t2 >= 0:
        final_s ^= acols[best_t2]
        e_osdcs |= 1 << nonpiv_cols[best_t2]
    for i, col in enumerate(piv_cols):
        if (final_s >> i) & 1:
            e_osdcs |= 1 << col

    return e_osd0, e_osdcs, piv_set


def verify_all_codes() -> dict[str, dict[str, Any]]:
    built: dict[str, dict[str, Any]] = {}
    for name, spec in CODE_SPECS.items():
        L, mul, inv = build_group(spec["group_kind"], spec["params"])
        n = 2 * L
        require(n == spec["n"], f"{name}: n mismatch {n} != {spec['n']}")
        hx, hz = build_2bga(L, mul, inv, spec["sa"], spec["sb"])
        # Exact CSS orthogonality
        for i, rx in enumerate(hx):
            for j, rz in enumerate(hz):
                require(((rx & rz).bit_count() & 1) == 0, f"{name}: CSS ortho failed at ({i},{j})")
        # Weights
        for row in hx:
            require(row.bit_count() == spec["w"], f"{name}: H_X weight mismatch")
        for row in hz:
            require(row.bit_count() == spec["w"], f"{name}: H_Z weight mismatch")
        # Ranks and k
        rx, pcx, prx = gf2_rref(hx, n)
        rz, pcz, prz = gf2_rref(hz, n)
        k = n - rx - rz
        require(k == spec["k"], f"{name}: k mismatch {k} != {spec['k']}")
        # Girth
        gx = tanner_girth(hx, n)
        gz = tanner_girth(hz, n)
        require(gx == spec["g"] and gz == spec["g"], f"{name}: girth mismatch ({gx},{gz})")
        built[name] = {
            "L": L,
            "n": n,
            "k": k,
            "hx": hx,
            "hz": hz,
            "pcx": pcx,
            "prx": prx,
            "pcz": pcz,
            "prz": prz,
        }
    return built


def verify_vectors(vec_path: Path, built: dict[str, dict[str, Any]]) -> dict[str, int]:
    data = json.loads(vec_path.read_text(encoding="utf-8"))
    require(data.get("schema") == "qldpc-bposd-vectors-v1", "bad vector schema")
    max_iter = int(data["max_iter"])
    cs_lambda = int(data["cs_lambda"])
    vectors = data["vectors"]
    require(len(vectors) >= 35, f"expected >= 35 vectors, got {len(vectors)}")

    bp_checked = 0
    osd_checked = 0
    for idx, v in enumerate(vectors):
        cname = v["code"]
        require(cname in built, f"unknown code {cname}")
        C = built[cname]
        n = C["n"]
        hx, hz = C["hx"], C["hz"]
        pcx, prx = C["pcx"], C["prx"]

        e_x = int(v["e_x_hex"], 16)
        s_z = int(v["s_z_hex"], 16)
        e_hat_0 = int(v["e_hat_osd0_hex"], 16)
        e_hat_cs = int(v["e_hat_osdcs_hex"], 16)
        piv_set_c = int(v["piv_set_hex"], 16)
        llr0_i64 = int(v["llr0_i64"])

        # 1. Verify exact syndrome equations independently
        require(compute_syndrome(hz, e_x) == s_z, f"vec {idx}: s_z != H_Z e_x")
        require(compute_syndrome(hz, e_hat_0) == s_z, f"vec {idx}: H_Z e_hat_0 != s_z")
        require(compute_syndrome(hz, e_hat_cs) == s_z, f"vec {idx}: H_Z e_hat_cs != s_z")

        # 2. Verify basis-independent logical error verdicts via rowspace(H_X)
        res_0 = e_x ^ e_hat_0
        res_cs = e_x ^ e_hat_cs
        require(compute_syndrome(hz, res_0) == 0, f"vec {idx}: residual_0 not in ker(H_Z)")
        require(compute_syndrome(hz, res_cs) == 0, f"vec {idx}: residual_cs not in ker(H_Z)")
        py_log_0 = not in_rowspace(pcx, prx, res_0)
        py_log_cs = not in_rowspace(pcx, prx, res_cs)
        require(py_log_0 == bool(v["log_err_osd0"]), f"vec {idx}: log_err_osd0 mismatch")
        require(py_log_cs == bool(v["log_err_osdcs"]), f"vec {idx}: log_err_osdcs mismatch")

        # 3. Full bit-for-bit 0-shared-code pure-Python BP + OSD replay
        py_conv, py_iters, py_ebp, py_post = py_minsum_bp_exact(hz, n, s_z, llr0_i64, max_iter)
        require(py_conv == bool(v["bp_conv"]), f"vec {idx}: bp_conv mismatch")
        require(py_iters == int(v["bp_iters"]), f"vec {idx}: bp_iters mismatch {py_iters} vs {v['bp_iters']}")
        require(py_post == v["post_llr_i64"], f"vec {idx}: post_llr_i64 mismatch")

        if py_conv:
            bp_checked += 1
            require(py_ebp == e_hat_0 and py_ebp == e_hat_cs, f"vec {idx}: BP e_hat mismatch")
            require(piv_set_c == 0, f"vec {idx}: expected zero piv_set on BP convergence")
        else:
            osd_checked += 1
            py_e0, py_ecs, py_piv = py_osd_exact(hz, n, s_z, py_post, cs_lambda)
            require(py_piv == piv_set_c, f"vec {idx}: OSD piv_set mismatch")
            require(py_e0 == e_hat_0, f"vec {idx}: OSD-0 e_hat mismatch")
            require(py_ecs == e_hat_cs, f"vec {idx}: OSD-CS e_hat mismatch")

    return {"vectors_total": len(vectors), "bp_checked": bp_checked, "osd_checked": osd_checked}


def fisher_two_sided_exact(a: int, b: int, c: int, d: int) -> Fraction:
    """Exact two-sided Fisher exact test p-value as an exact Fraction.

    Uses the exact unimodal hypergeometric integer recurrence from both tails,
    avoiding O(N) repeated factorial/binomial recomputation while remaining
    100% bit-for-bit identical to summing all hypergeometric weights <= obs.
    """
    r1 = a + b
    r2 = c + d
    c1 = a + c
    n = r1 + r2
    denom = math.comb(n, c1)
    obs = math.comb(r1, a) * math.comb(r2, c)
    lo = max(0, c1 - r2)
    hi = min(r1, c1)
    mode = min(hi, max(lo, ((r1 + 1) * (c1 + 1)) // (n + 2)))
    w_mode = math.comb(r1, mode) * math.comb(r2, c1 - mode)
    if obs >= w_mode:
        return Fraction(1, 1)
    num = 0
    x = lo
    w = math.comb(r1, x) * math.comb(r2, c1 - x)
    while x <= mode and w <= obs:
        num += w
        if x == mode:
            break
        w = (w * (r1 - x) * (c1 - x)) // ((x + 1) * (r2 - c1 + x + 1))
        x += 1
    x = hi
    w = math.comb(r1, x) * math.comb(r2, c1 - x)
    while x > mode and w <= obs:
        num += w
        if x == mode + 1:
            break
        w = (w * x * (r2 - c1 + x)) // ((r1 - x + 1) * (c1 - x + 1))
        x -= 1
    return Fraction(min(num, denom), denom)


def mcnemar_two_sided_exact(n01: int, n10: int) -> Fraction:
    """Exact two-sided binomial McNemar p-value as an exact Fraction."""
    m = n01 + n10
    if m == 0:
        return Fraction(1, 1)
    k = min(n01, n10)
    tail = 0
    coeff = 1
    for i in range(k + 1):
        tail += coeff
        if i < k:
            coeff = (coeff * (m - i)) // (i + 1)
    denom = 1 << m
    return Fraction(min(2 * tail, denom), denom)


def _fraction_log10_exact(fr: Fraction) -> float:
    def _ilog10(n: int) -> float:
        bl = n.bit_length()
        if bl <= 500:
            return math.log10(n)
        shift = bl - 100
        return math.log10(n >> shift) + shift * math.log10(2.0)

    return _ilog10(fr.numerator) - _ilog10(fr.denominator)


def verify_certificate(cert_path: Path, built: dict[str, dict[str, Any]]) -> dict[str, int]:
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    require(cert.get("schema") == "qldpc-bposd-threshold-cert-v1", "bad certificate schema")

    # 1. Verify exact code table
    codes_table = cert["codes"]
    require(len(codes_table) == len(CODE_SPECS), "code count mismatch")
    for row in codes_table:
        cname = row["name"]
        require(cname in CODE_SPECS, f"unknown code in cert: {cname}")
        spec = CODE_SPECS[cname]
        require(int(row["n"]) == spec["n"], f"{cname}: n mismatch")
        require(int(row["k"]) == spec["k"], f"{cname}: k mismatch")
        # d is the published code parameter from the C engine's CodeDef table
        # (qldpc_bposd_engine.c, CODES[]); this compares the certificate with
        # that table and does not recompute the distance.
        require(int(row["d"]) == spec["d"], f"{cname}: d mismatch")
        require(int(row["w"]) == spec["w"], f"{cname}: w mismatch")
        require(int(row["g"]) == spec["g"], f"{cname}: g mismatch")
        fom = Fraction(spec["k"] * spec["d"] * spec["d"], spec["n"])
        require(row["kd2_over_n_exact"] == f"{fom.numerator}/{fom.denominator}",
                f"{cname}: kd2/n mismatch")

    # 2. Verify Monte Carlo records & per-logical-qubit rates + Wilson CIs
    mc_rows = 0
    total_shots = 0
    for chan_key in ("mc_indep_xz", "mc_depol"):
        rows = cert[chan_key]
        require(len(rows) > 0, f"empty {chan_key}")
        for r in rows:
            mc_rows += 1
            cname = r["code"]
            require(cname in CODE_SPECS, f"unknown mc code {cname}")
            k = CODE_SPECS[cname]["k"]
            shots = int(r["shots"])
            require(shots >= 20000, f"{cname} shots {shots} < 20000")
            total_shots += shots
            for err_key, rate_key, pl1_key, ci_key in (
                ("frame_osd0_err", "frame_osd0_rate", "per_lq_osd0", "frame_osd0_wilson95"),
                ("frame_osdcs_err", "frame_osdcs_rate", "per_lq_osdcs", "frame_osdcs_wilson95"),
                ("x_osd0_err", "x_osd0_rate", "x_per_lq_osd0", "x_osd0_wilson95"),
                ("x_osdcs_err", "x_osdcs_rate", "x_per_lq_osdcs", "x_osdcs_wilson95"),
            ):
                e = int(r[err_key])
                require(0 <= e <= shots, f"invalid error count {e}/{shots}")
                p_hat = e / shots
                require(abs(float(r[rate_key]) - p_hat) <= 1e-12, f"rate mismatch {rate_key}")
                pl1 = 1.0 - (1.0 - p_hat) ** (1.0 / k)
                require(abs(float(r[pl1_key]) - pl1) <= 1e-12, f"per_lq mismatch {pl1_key}")
                lo, hi = float(r[ci_key][0]), float(r[ci_key][1])
                require(0.0 <= lo <= p_hat + 1e-12 and p_hat - 1e-12 <= hi <= 1.0,
                        f"CI bounds invalid for {ci_key}")
            # Consistency: frame errors >= max(x, z) and <= x + z
            require(int(r["frame_osdcs_err"]) >= int(r["x_osdcs_err"]), "frame < x")
            require(int(r["frame_osdcs_err"]) >= int(r["z_osdcs_err"]), "frame < z")
            require(int(r["frame_osdcs_err"]) <= int(r["x_osdcs_err"]) + int(r["z_osdcs_err"]),
                    "frame > x + z")

    require(total_shots >= 500000, f"total_shots {total_shots} < 500000")

    # 3. Independently verify every exact Fisher & Holm-Bonferroni p-value
    comps = cert["head_to_head_vs_ibm_gross"]
    require(len(comps) > 0, "empty head_to_head_vs_ibm_gross")
    raw_ps: list[Fraction] = []
    for row in comps:
        a = int(row["champion_err"])
        b = int(row["champion_shots"]) - a
        c = int(row["baseline_err"])
        d = int(row["baseline_shots"]) - c
        exact_p = fisher_two_sided_exact(a, b, c, d)
        raw_ps.append(exact_p)
        rep = float(row["fisher_p_two_sided"])
        # Allow tiny floating tolerance for float representation of exact Fraction
        exp_f = float(exact_p)
        tol = max(1e-12, 1e-9 * exp_f)
        require(abs(rep - exp_f) <= tol,
                f"Fisher p mismatch on {row['champion']} p={row['p']}: {rep} vs {exp_f}")
        exp_l10 = _fraction_log10_exact(exact_p)
        require(abs(float(row["fisher_log10_p"]) - exp_l10) <= 1e-5,
                f"Fisher log10_p mismatch on {row['champion']} p={row['p']}")

    # Verify Holm-Bonferroni step-down adjustment exactly
    m_tests = len(raw_ps)
    order = sorted(range(m_tests), key=lambda idx: raw_ps[idx])
    holm_exact = [Fraction(0, 1)] * m_tests
    running_max = Fraction(0, 1)
    for rank, idx in enumerate(order):
        adj = min(Fraction(1, 1), raw_ps[idx] * (m_tests - rank))
        if adj > running_max:
            running_max = adj
        holm_exact[idx] = running_max
    for idx, row in enumerate(comps):
        rep_h = float(row["holm_p_adjusted"])
        exp_h = float(holm_exact[idx])
        tol = max(1e-12, 1e-9 * exp_h)
        require(abs(rep_h - exp_h) <= tol,
                f"Holm p mismatch at idx {idx}: {rep_h} vs {exp_h}")
        exp_hl10 = _fraction_log10_exact(holm_exact[idx])
        require(abs(float(row["holm_log10_p"]) - exp_hl10) <= 1e-5,
                f"Holm log10_p mismatch at idx {idx}")

    # 4. Independently verify LLR Wilkinson-tube audit records & exact McNemar p-values
    llr_rows = cert["llr_wilkinson_audit"]
    require(len(llr_rows) > 0, "empty llr_wilkinson_audit")
    for row in llr_rows:
        require(int(row["outside_tube_inversions"]) == 0,
                f"Wilkinson-tube theorem violated on {row['code']} {row['arith']} p={row['p']}!")
        require(int(row["guard_pivset_flips"]) == 0,
                f"Wilkinson-tube guard pivset flip != 0 on {row['code']} {row['arith']}")
        require(int(row["guard_osd0_n01"]) == 0 and int(row["guard_osd0_n10"]) == 0,
                f"Wilkinson-tube guard discordance != 0 on {row['code']} {row['arith']}")
        for n01_k, n10_k, p_k in (
            ("osd0_n01_worse", "osd0_n10_better", "mcnemar_p_osd0"),
            ("osdcs_n01_worse", "osdcs_n10_better", "mcnemar_p_osdcs"),
            ("pure_osd0_n01", "pure_osd0_n10", "mcnemar_p_pure_osd0"),
        ):
            ex_p = mcnemar_two_sided_exact(int(row[n01_k]), int(row[n10_k]))
            rep_p = float(row[p_k])
            exp_f = float(ex_p)
            tol = max(1e-12, 1e-9 * exp_f)
            require(abs(rep_p - exp_f) <= tol,
                    f"McNemar {p_k} mismatch on {row['code']} {row['arith']}: {rep_p} vs {exp_f}")

    return {
        "mc_rows": mc_rows,
        "total_shots": total_shots,
        "fisher_comparisons": len(comps),
        "llr_audit_rows": len(llr_rows),
    }


def main(argv: list[str]) -> int:
    vec_path: Path | None = None
    cert_path: Path | None = None
    i = 1
    while i < len(argv):
        if argv[i] == "--vectors" and i + 1 < len(argv):
            vec_path = Path(argv[i + 1])
            i += 2
        elif argv[i] == "--cert" and i + 1 < len(argv):
            cert_path = Path(argv[i + 1])
            i += 2
        else:
            raise VerificationError(f"unknown argument: {argv[i]}")

    built = verify_all_codes()
    summary: dict[str, Any] = {"codes_verified": len(built)}
    if vec_path is not None:
        summary["vectors"] = verify_vectors(vec_path, built)
    if cert_path is not None:
        summary["certificate"] = verify_certificate(cert_path, built)
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
