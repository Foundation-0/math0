#!/usr/bin/env python3
"""Exact-Q / integer verifier for placed-tensor ERH finite cores and Chebotarev-Ruzsa braid.

Zero floats, zero bare asserts, zero bare `/` or `**` operators.
Uses only exact integer and fractions.Fraction arithmetic.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
import subprocess
import sys
from typing import Dict, List, Sequence, Tuple

PRIME_LIMIT = 1_000_000
INF_SENTINEL = 1_000_000_000
MASK64 = (1 << 64) - 1
UINT64_MAX = MASK64

# 20 balanced exact rational unit vectors on S^1 scaled by 65 (x^2 + y^2 = 4225).
BALANCED_DIRS_65: Tuple[Tuple[int, int, int], ...] = (
    (1, 65, 0),
    (1, -65, 0),
    (1, 0, 65),
    (1, 0, -65),
    (1, 39, 52),
    (1, 39, -52),
    (1, -39, 52),
    (1, -39, -52),
    (1, 52, 39),
    (1, 52, -39),
    (1, -52, 39),
    (1, -52, -39),
    (1, 25, 60),
    (1, 25, -60),
    (1, -25, 60),
    (1, -25, -60),
    (1, 60, 25),
    (1, 60, -25),
    (1, -60, 25),
    (1, -60, -25),
)

CHEBOTAREV_WINDOWS: Tuple[Tuple[int, int], ...] = (
    (10_000, 2_500),
    (50_000, 10_000),
    (100_000, 12_500),
    (250_000, 25_000),
    (500_000, 50_000),
    (800_000, 100_000),
    (900_000, 100_000),
)


def _fail(msg: str) -> None:
    raise RuntimeError(msg)


def _splitmix64(state: int) -> Tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = (z ^ (z >> 31)) & MASK64
    return state, z


def _splitmix64_bounded(state: int, bound: int) -> Tuple[int, int]:
    rem = (1 << 64) % bound
    while True:
        state, z = _splitmix64(state)
        if z >= rem:
            return state, z % bound


def _verify_splitmix64_rejection() -> None:
    # Deterministic forced-rejection vector: initial state 0x61C8864680B583EB
    # advances to 0 -> SplitMix64 word 0 < (2^64 mod 3) = 1, forcing one rejection
    # before returning 1 with state 0x9E3779B97F4A7C15.
    st0 = 0x61C8864680B583EB
    st1, z1 = _splitmix64(st0)
    if st1 != 0 or z1 != 0:
        _fail("Forced-rejection SplitMix64 first word mismatch")
    st2, val = _splitmix64_bounded(st0, 3)
    if st2 != 0x9E3779B97F4A7C15 or val != 1:
        _fail(f"SplitMix64 rejection sampling failed: state={st2:#x} val={val}")


def support_fn(pts: Sequence[Tuple[int, int]], px: int, py: int) -> int:
    if not pts:
        _fail("Placed set must be nonempty")
    best = pts[0][0] * px + pts[0][1] * py
    for x, y in pts[1:]:
        v = x * px + y * py
        if v > best:
            best = v
    return best


def mean_width(dirs: Sequence[Tuple[int, int, int]], pts: Sequence[Tuple[int, int]]) -> int:
    total = 0
    for w, px, py in dirs:
        total += w * support_fn(pts, px, py)
    return total


def split_overlap(
    dirs: Sequence[Tuple[int, int, int]],
    u_pts: Sequence[Tuple[int, int]],
    a_pts: Sequence[Tuple[int, int]],
    b_pts: Sequence[Tuple[int, int]],
) -> int:
    total = 0
    for w, px, py in dirs:
        hu = support_fn(u_pts, px, py)
        ha = support_fn(a_pts, px, py)
        hb = support_fn(b_pts, px, py)
        m = ha if ha < hb else hb
        diff = m - hu
        if diff > 0:
            total += w * diff
    return total


def minkowski_sum(
    a_pts: Sequence[Tuple[int, int]], b_pts: Sequence[Tuple[int, int]]
) -> List[Tuple[int, int]]:
    out: List[Tuple[int, int]] = []
    for ax, ay in a_pts:
        for bx, by in b_pts:
            out.append((ax + bx, ay + by))
    return out


def verify_placed_tensor_split() -> Dict[str, object]:
    sum_wx = 0
    sum_wy = 0
    norm_failures = 0
    for w, px, py in BALANCED_DIRS_65:
        if w < 0 or px * px + py * py != 4225:
            norm_failures += 1
        sum_wx += w * px
        sum_wy += w * py
    if norm_failures != 0 or sum_wx != 0 or sum_wy != 0:
        _fail("Balanced direction measure check failed")

    configs: Tuple[
        Tuple[str, Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...], Tuple[Tuple[int, int], ...]],
        ...,
    ] = (
        (
            "wall_overlap",
            ((0, 0), (2, 0), (0, 2)),
            ((5, 1), (4, 5), (1, 4)),
            ((-1, 5), (-4, 3), (3, 4)),
        ),
        (
            "disjoint_cones",
            ((-1, -1), (1, -1), (1, 1), (-1, 1)),
            ((4, 0), (5, 1), (5, -1)),
            ((-4, 0), (-5, 1), (-5, -1)),
        ),
        (
            "asymmetric_triangle_hull",
            ((0, 0), (1, 2), (-2, 1)),
            ((6, -2), (3, 5), (-1, -4)),
            ((-5, 4), (2, -6), (4, 3)),
        ),
        (
            "collinear_1d_flat",
            ((-2, 0), (2, 0)),
            ((0, 0), (5, 0)),
            ((-4, 0), (3, 0)),
        ),
    )

    records: List[Dict[str, object]] = []
    for name, u_pts, a_pts, b_pts in configs:
        ua_pts = tuple(u_pts) + tuple(a_pts)
        ub_pts = tuple(u_pts) + tuple(b_pts)
        uab_pts = tuple(u_pts) + tuple(a_pts) + tuple(b_pts)
        w_u = mean_width(BALANCED_DIRS_65, u_pts)
        w_ua = mean_width(BALANCED_DIRS_65, ua_pts)
        w_ub = mean_width(BALANCED_DIRS_65, ub_pts)
        w_uab = mean_width(BALANCED_DIRS_65, uab_pts)
        lhs_gap = w_ua + w_ub - w_u - w_uab
        rhs_ov = split_overlap(BALANCED_DIRS_65, u_pts, a_pts, b_pts)
        id_res = lhs_gap - rhs_ov
        if id_res != 0 or lhs_gap < 0:
            _fail(f"Lem a:split failed on {name}: lhs={lhs_gap}, rhs={rhs_ov}")
        w_a = mean_width(BALANCED_DIRS_65, a_pts)
        w_b = mean_width(BALANCED_DIRS_65, b_pts)
        w_ab_mink = mean_width(BALANCED_DIRS_65, minkowski_sum(a_pts, b_pts))
        mink_res = w_ab_mink - (w_a + w_b)
        if mink_res != 0:
            _fail(f"Minkowski additivity failed on {name}")
        a_trans = tuple((x + 7, y - 11) for x, y in a_pts)
        trans_res = mean_width(BALANCED_DIRS_65, a_trans) - w_a
        if trans_res != 0:
            _fail(f"Translation invariance failed on {name}")
        records.append(
            {
                "name": name,
                "w_u": w_u,
                "w_ua": w_ua,
                "w_ub": w_ub,
                "w_uab": w_uab,
                "lhs_submod_gap": lhs_gap,
                "rhs_split_overlap": rhs_ov,
                "identity_residual": id_res,
                "submodular_nonneg": 1 if lhs_gap >= 0 else 0,
                "minkowski_add_residual": mink_res,
                "trans_inv_residual": trans_res,
            }
        )

    col_set = ((-4, 0), (0, 0), (5, 0))
    col_failures = 0
    for _, px, py in BALANCED_DIRS_65:
        if support_fn(col_set, px, py) != support_fn(col_set, px, 0):
            col_failures += 1
    if col_failures != 0:
        _fail("1D collinear support invariance failed")

    return {
        "num_directions": len(BALANCED_DIRS_65),
        "direction_radius": 65,
        "balanced_sum_x": sum_wx,
        "balanced_sum_y": sum_wy,
        "collinear_py_invariance_checks": len(BALANCED_DIRS_65),
        "collinear_py_invariance_failures": col_failures,
        "cases": records,
    }


def _t_add(a: int, b: int) -> int:
    if a >= INF_SENTINEL or b >= INF_SENTINEL:
        return INF_SENTINEL
    return a + b


def _t_min(a: int, b: int) -> int:
    return a if a < b else b


def _inf_conv_prefix(f: Sequence[int], g: Sequence[int]) -> List[int]:
    n = len(f)
    out = [INF_SENTINEL] * n
    for x in range(n):
        best = INF_SENTINEL
        for y in range(x + 1):
            cand = _t_add(f[y], g[x - y])
            if cand < best:
                best = cand
        out[x] = best
    return out


def _inf_conv_cyclic(f: Sequence[int], g: Sequence[int]) -> List[int]:
    m = len(f)
    out = [INF_SENTINEL] * m
    for x in range(m):
        best = INF_SENTINEL
        for y in range(m):
            z = (x - y) % m
            cand = _t_add(f[y], g[z])
            if cand < best:
                best = cand
        out[x] = best
    return out


def verify_infimal_convolution() -> Dict[str, object]:
    n = 16
    f = [5, 2, INF_SENTINEL, 1, 7, 3, 9, INF_SENTINEL, 4, 2, 8, 6, 1, 5, 3, 7]
    g = [3, INF_SENTINEL, 4, 1, 2, 6, 3, 5, 1, 9, 2, INF_SENTINEL, 4, 3, 2, 5]
    h = [0, 4, 2, 6, 1, 3, INF_SENTINEL, 2, 5, 1, 4, 3, 7, 2, 1, 4]
    f2 = [v + 2 if v < INF_SENTINEL else INF_SENTINEL for v in f]
    g2 = [v + 3 if v < INF_SENTINEL else INF_SENTINEL for v in g]
    delta = [0] + [INF_SENTINEL] * (n - 1)

    fg = _inf_conv_prefix(f, g)
    gf = _inf_conv_prefix(g, f)
    fgh_l = _inf_conv_prefix(fg, h)
    fgh_r = _inf_conv_prefix(f, _inf_conv_prefix(g, h))
    df = _inf_conv_prefix(delta, f)
    fd = _inf_conv_prefix(f, delta)
    f2g2 = _inf_conv_prefix(f2, g2)
    f_min_h = [_t_min(f[i], h[i]) for i in range(n)]
    dist_l = _inf_conv_prefix(f_min_h, g)
    hg = _inf_conv_prefix(h, g)
    dist_r = [_t_min(fg[i], hg[i]) for i in range(n)]

    p_comm = sum(1 for i in range(n) if fg[i] != gf[i])
    p_assoc = sum(1 for i in range(n) if fgh_l[i] != fgh_r[i])
    p_idl = sum(1 for i in range(n) if df[i] != f[i])
    p_idr = sum(1 for i in range(n) if fd[i] != f[i])
    p_mono = sum(1 for i in range(n) if fg[i] > f2g2[i])
    p_dist = sum(1 for i in range(n) if dist_l[i] != dist_r[i])
    p_sub_pairs = 0
    p_sub_fail = 0
    for y in range(n):
        for z in range(n - y):
            p_sub_pairs += 1
            if fg[y + z] > _t_add(f[y], g[z]):
                p_sub_fail += 1

    m = 12
    fc = [4, 2, 7, INF_SENTINEL, 1, 5, 3, 8, 2, 6, INF_SENTINEL, 3]
    gc = [2, 5, INF_SENTINEL, 3, 4, 1, 6, 2, 5, INF_SENTINEL, 3, 2]
    hc = [1, 3, 5, 2, INF_SENTINEL, 4, 2, 6, 3, 1, 4, 5]
    fc2 = [v + 1 if v < INF_SENTINEL else INF_SENTINEL for v in fc]
    gc2 = [v + 2 if v < INF_SENTINEL else INF_SENTINEL for v in gc]
    dc = [0] + [INF_SENTINEL] * (m - 1)

    cfg = _inf_conv_cyclic(fc, gc)
    cgf = _inf_conv_cyclic(gc, fc)
    cfgh_l = _inf_conv_cyclic(cfg, hc)
    cfgh_r = _inf_conv_cyclic(fc, _inf_conv_cyclic(gc, hc))
    cdf = _inf_conv_cyclic(dc, fc)
    cf2g2 = _inf_conv_cyclic(fc2, gc2)
    cf_min_h = [_t_min(fc[i], hc[i]) for i in range(m)]
    cdist_l = _inf_conv_cyclic(cf_min_h, gc)
    chg = _inf_conv_cyclic(hc, gc)
    cdist_r = [_t_min(cfg[i], chg[i]) for i in range(m)]

    c_comm = sum(1 for i in range(m) if cfg[i] != cgf[i])
    c_assoc = sum(1 for i in range(m) if cfgh_l[i] != cfgh_r[i])
    c_idl = sum(1 for i in range(m) if cdf[i] != fc[i])
    c_mono = sum(1 for i in range(m) if cfg[i] > cf2g2[i])
    c_dist = sum(1 for i in range(m) if cdist_l[i] != cdist_r[i])
    c_sub_pairs = 0
    c_sub_fail = 0
    for y in range(m):
        for z in range(m):
            c_sub_pairs += 1
            if cfg[(y + z) % m] > _t_add(fc[y], gc[z]):
                c_sub_fail += 1

    if (
        p_comm
        or p_assoc
        or p_idl
        or p_idr
        or p_mono
        or p_dist
        or p_sub_fail
        or c_comm
        or c_assoc
        or c_idl
        or c_mono
        or c_dist
        or c_sub_fail
    ):
        _fail("Infimal convolution monoid law failed")

    return {
        "prefix_grid_len": n,
        "prefix_comm_failures": p_comm,
        "prefix_assoc_failures": p_assoc,
        "prefix_id_left_failures": p_idl,
        "prefix_id_right_failures": p_idr,
        "prefix_mono_failures": p_mono,
        "prefix_distrib_min_failures": p_dist,
        "prefix_subadd_pairs_checked": p_sub_pairs,
        "prefix_subadd_failures": p_sub_fail,
        "prefix_fg": fg,
        "prefix_fgh": fgh_l,
        "cyclic_grid_len": m,
        "cyclic_comm_failures": c_comm,
        "cyclic_assoc_failures": c_assoc,
        "cyclic_id_left_failures": c_idl,
        "cyclic_mono_failures": c_mono,
        "cyclic_distrib_min_failures": c_dist,
        "cyclic_subadd_pairs_checked": c_sub_pairs,
        "cyclic_subadd_failures": c_sub_fail,
        "cyclic_fg": cfg,
        "cyclic_fgh": cfgh_l,
    }


def _check_foote_murty_groups() -> List[Dict[str, object]]:
    # Sweep [-3, 3]^r for C3, S3, D4, A4, S4 under exact cyclic-subgroup non-negativity.
    results: List[Dict[str, object]] = []
    rng = range(-3, 4)

    # C3 (order 3, irreps deg 1,1,1)
    adm = poles = bfail = vfail = 0
    max_num = 0
    max_den = 1
    for n0 in rng:
        for n1 in rng:
            for n2 in rng:
                if n0 >= 0 and n1 >= 0 and n2 >= 0:
                    adm += 1
                    mk = n0 + n1 + n2
                    ss = n0 * n0 + n1 * n1 + n2 * n2
                    if ss > mk * mk:
                        bfail += 1
                    if mk == 0 and ss != 0:
                        vfail += 1
                    if mk > 0 and ss * max_den > max_num * (mk * mk):
                        max_num, max_den = ss, mk * mk
    g_red = math.gcd(max_num, max_den)
    results.append(
        {
            "group": "C3",
            "order": 3,
            "admissible_tuples": adm,
            "negative_order_pole_tuples": poles,
            "bound_violations": bfail,
            "vanishing_violations": vfail,
            "max_ratio_num": max_num // g_red,
            "max_ratio_den": max_den // g_red,
        }
    )

    # S3 (order 6, irreps deg 1,1,2)
    adm = poles = bfail = vfail = 0
    max_num, max_den = 0, 1
    for n0 in rng:
        for n1 in rng:
            for n2 in rng:
                if n0 + n2 >= 0 and n1 + n2 >= 0 and n0 + n1 >= 0 and n2 >= 0:
                    adm += 1
                    if n0 < 0 or n1 < 0 or n2 < 0:
                        poles += 1
                    mk = n0 + n1 + 2 * n2
                    ss = n0 * n0 + n1 * n1 + n2 * n2
                    if ss > mk * mk:
                        bfail += 1
                    if mk == 0 and ss != 0:
                        vfail += 1
                    if mk > 0 and ss * max_den > max_num * (mk * mk):
                        max_num, max_den = ss, mk * mk
    g_red = math.gcd(max_num, max_den)
    results.append(
        {
            "group": "S3",
            "order": 6,
            "admissible_tuples": adm,
            "negative_order_pole_tuples": poles,
            "bound_violations": bfail,
            "vanishing_violations": vfail,
            "max_ratio_num": max_num // g_red,
            "max_ratio_den": max_den // g_red,
        }
    )

    # D4 (order 8, irreps deg 1,1,1,1,2)
    adm = poles = bfail = vfail = 0
    max_num, max_den = 0, 1
    for n0 in rng:
        for n1 in rng:
            if n0 + n1 < 0:
                continue
            for n2 in rng:
                for n3 in rng:
                    if n2 + n3 < 0:
                        continue
                    for n4 in rng:
                        if (
                            n4 >= 0
                            and n0 + n2 + n4 >= 0
                            and n1 + n3 + n4 >= 0
                            and n0 + n3 + n4 >= 0
                            and n1 + n2 + n4 >= 0
                        ):
                            adm += 1
                            if n0 < 0 or n1 < 0 or n2 < 0 or n3 < 0 or n4 < 0:
                                poles += 1
                            mk = n0 + n1 + n2 + n3 + 2 * n4
                            ss = n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4
                            if ss > mk * mk:
                                bfail += 1
                            if mk == 0 and ss != 0:
                                vfail += 1
                            if mk > 0 and ss * max_den > max_num * (mk * mk):
                                max_num, max_den = ss, mk * mk
    g_red = math.gcd(max_num, max_den)
    results.append(
        {
            "group": "D4",
            "order": 8,
            "admissible_tuples": adm,
            "negative_order_pole_tuples": poles,
            "bound_violations": bfail,
            "vanishing_violations": vfail,
            "max_ratio_num": max_num // g_red,
            "max_ratio_den": max_den // g_red,
        }
    )

    # A4 (order 12, irreps deg 1,1,1,3)
    adm = poles = bfail = vfail = 0
    max_num, max_den = 0, 1
    for n0 in rng:
        for n1 in rng:
            for n2 in rng:
                for n3 in rng:
                    if (
                        n3 >= 0
                        and n0 + n1 + n2 + n3 >= 0
                        and n0 + n3 >= 0
                        and n1 + n3 >= 0
                        and n2 + n3 >= 0
                    ):
                        adm += 1
                        if n0 < 0 or n1 < 0 or n2 < 0 or n3 < 0:
                            poles += 1
                        mk = n0 + n1 + n2 + 3 * n3
                        ss = n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3
                        if ss > mk * mk:
                            bfail += 1
                        if mk == 0 and ss != 0:
                            vfail += 1
                        if mk > 0 and ss * max_den > max_num * (mk * mk):
                            max_num, max_den = ss, mk * mk
    g_red = math.gcd(max_num, max_den)
    results.append(
        {
            "group": "A4",
            "order": 12,
            "admissible_tuples": adm,
            "negative_order_pole_tuples": poles,
            "bound_violations": bfail,
            "vanishing_violations": vfail,
            "max_ratio_num": max_num // g_red,
            "max_ratio_den": max_den // g_red,
        }
    )

    # S4 (order 24, irreps deg 1,1,2,3,3)
    adm = poles = bfail = vfail = 0
    max_num, max_den = 0, 1
    for n0 in rng:
        for n1 in rng:
            for n2 in rng:
                for n3 in rng:
                    for n4 in rng:
                        if (
                            n3 + n4 >= 0
                            and n0 + n2 + 2 * n3 + n4 >= 0
                            and n1 + n2 + n3 + 2 * n4 >= 0
                            and n0 + n1 + 2 * n2 + n3 + n4 >= 0
                            and n0 + n1 + n3 + n4 >= 0
                            and n2 + n3 + n4 >= 0
                            and n0 + n2 + n4 >= 0
                            and n1 + n2 + n3 >= 0
                        ):
                            adm += 1
                            if n0 < 0 or n1 < 0 or n2 < 0 or n3 < 0 or n4 < 0:
                                poles += 1
                            mk = n0 + n1 + 2 * n2 + 3 * n3 + 3 * n4
                            ss = n0 * n0 + n1 * n1 + n2 * n2 + n3 * n3 + n4 * n4
                            if ss > mk * mk:
                                bfail += 1
                            if mk == 0 and ss != 0:
                                vfail += 1
                            if mk > 0 and ss * max_den > max_num * (mk * mk):
                                max_num, max_den = ss, mk * mk
    g_red = math.gcd(max_num, max_den)
    results.append(
        {
            "group": "S4",
            "order": 24,
            "admissible_tuples": adm,
            "negative_order_pole_tuples": poles,
            "bound_violations": bfail,
            "vanishing_violations": vfail,
            "max_ratio_num": max_num // g_red,
            "max_ratio_den": max_den // g_red,
        }
    )

    for rec in results:
        if rec["bound_violations"] != 0 or rec["vanishing_violations"] != 0:
            _fail(f"Foote-Murty violation in {rec['group']}")
    return results


def verify_algebraic_constants_and_groups() -> Dict[str, object]:
    fm_groups = _check_foote_murty_groups()

    # Exact cleared-square margin for Delta = (1/2)*(3/sqrt(10) - 2/sqrt(5)) > 27/1000
    p_d, q_d = 27, 500
    t_inner = q_d * q_d - 10 * p_d * p_d
    margin_27_1000 = t_inner * t_inner - 320 * p_d * p_d * q_d * q_d
    if t_inner <= 0 or margin_27_1000 <= 0:
        _fail("Delta > 27/1000 cleared-square check failed")

    # Rational sandwich for 27128/10^6 < Delta < 27129/10^6
    # Lower: s10 <= 31622777/10^7, s5 >= 22360679/10^7
    s10_hi = Fraction(31622777, 10_000_000)
    s5_lo = Fraction(22360679, 10_000_000)
    s10_lo = Fraction(31622776, 10_000_000)
    s5_hi = Fraction(22360680, 10_000_000)
    delta_lo = Fraction(1, 2) * (Fraction(3, 1) * Fraction(s10_hi.denominator, s10_hi.numerator) - Fraction(2, 1) * Fraction(s5_lo.denominator, s5_lo.numerator))
    delta_hi = Fraction(1, 2) * (Fraction(3, 1) * Fraction(s10_lo.denominator, s10_lo.numerator) - Fraction(2, 1) * Fraction(s5_hi.denominator, s5_hi.numerator))
    sandwich_low_ok = 1 if (s10_hi * s10_hi >= 10 and s5_lo * s5_lo <= 5 and delta_lo > Fraction(27128, 1_000_000)) else 0
    sandwich_high_ok = 1 if (s10_lo * s10_lo <= 10 and s5_hi * s5_hi >= 5 and delta_hi < Fraction(27129, 1_000_000)) else 0
    if sandwich_low_ok != 1 or sandwich_high_ok != 1:
        _fail("Delta 6dp rational sandwich check failed")

    # Mirror gain exact rational sandwich for T = 2, 5, 10
    # g(T) = (1/2) * (sqrt(2) - (T+1)/sqrt(T^2+1))
    mirror_specs = (
        (2, 36286, 36287, 14142135, 14142136, 22360679, 22360680),
        (5, 118758, 118759, 14142135, 14142136, 50990195, 50990196),
        (10, 159836, 159837, 14142135, 14142136, 100498756, 100498757),
    )
    mirror_records: List[Dict[str, int]] = []
    scale = 10_000_000
    for t_val, lo_ppm, hi_ppm, s2_lo, s2_hi, st_lo, st_hi in mirror_specs:
        # Verify sqrt(2) and sqrt(T^2+1) brackets exactly
        if s2_lo * s2_lo > 2 * scale * scale or s2_hi * s2_hi < 2 * scale * scale:
            _fail("sqrt(2) bracket failed")
        t2p1 = t_val * t_val + 1
        if st_lo * st_lo > t2p1 * scale * scale or st_hi * st_hi < t2p1 * scale * scale:
            _fail(f"sqrt({t2p1}) bracket failed")
        g_lo = Fraction(1, 2) * (Fraction(s2_lo, scale) - Fraction((t_val + 1) * scale, st_lo))
        g_hi = Fraction(1, 2) * (Fraction(s2_hi, scale) - Fraction((t_val + 1) * scale, st_hi))
        cleared_diff = 2 * (t_val * t_val + 1) - (t_val + 1) * (t_val + 1)
        if cleared_diff != (t_val - 1) * (t_val - 1):
            _fail("Mirror gain cleared identity failed")
        if g_lo <= Fraction(lo_ppm, 1_000_000) or g_hi >= Fraction(hi_ppm, 1_000_000):
            _fail(f"Mirror gain bracket failed at T={t_val}")
        mirror_records.append(
            {
                "T": t_val,
                "cleared_margin": cleared_diff,
                "bracket_6dp_low": lo_ppm,
                "bracket_6dp_high": hi_ppm,
                "bracket_ok": 1,
            }
        )

    # Ruzsa block-sphere quadratic defect & k=4,5 Lagrange annihilators
    defect_fail = 0
    for a in range(-4, 2):
        for c in range(a + 1, 5):
            for b in range(c + 1, 8):
                e = a + b - c
                for q_coeff in (1, 3, 7):
                    lhs = q_coeff * (c * e) - q_coeff * (a * b)
                    rhs = (c - a) * (b - c) * q_coeff
                    if lhs != rhs or lhs <= 0:
                        defect_fail += 1

    lag4_cases = ((0, 1, 2, 3), (0, 2, 5, 9), (-3, -1, 4, 11), (1, 4, 6, 13))
    lag4_fail = 0
    for a0, a1, a2, a3 in lag4_cases:
        w0 = -(a2 - a1) * (a3 - a1) * (a3 - a2)
        w1 = (a2 - a0) * (a3 - a0) * (a3 - a2)
        w2 = -(a1 - a0) * (a3 - a0) * (a3 - a1)
        w3 = (a1 - a0) * (a2 - a0) * (a2 - a1)
        for n_val in (-5, 0, 7):
            for d_val in (1, 3):
                xs = (n_val + a0 * d_val, n_val + a1 * d_val, n_val + a2 * d_val, n_val + a3 * d_val)
                ws = (w0, w1, w2, w3)
                for deg in (0, 1, 2):
                    val = sum(ws[i] * pow(xs[i], deg) for i in range(4))
                    if val != 0:
                        lag4_fail += 1
        vand = (a1 - a0) * (a2 - a0) * (a3 - a0) * (a2 - a1) * (a3 - a1) * (a3 - a2)
        lead = w0 * pow(a0, 3) + w1 * pow(a1, 3) + w2 * pow(a2, 3) + w3 * pow(a3, 3)
        if lead != vand:
            lag4_fail += 1

    lag5_cases = ((0, 1, 2, 3, 4), (-2, 0, 1, 4, 7), (1, 2, 5, 8, 12))
    lag5_fail = 0
    for nodes in lag5_cases:
        ws5: List[int] = []
        for idx in range(5):
            prod = 1 if (idx % 2 == 0) else -1
            for p_i in range(5):
                if p_i == idx:
                    continue
                for q_i in range(p_i + 1, 5):
                    if q_i == idx:
                        continue
                    prod *= nodes[q_i] - nodes[p_i]
            ws5.append(prod)
        for n_val in (-3, 4):
            for d_val in (1, 2):
                xs = tuple(n_val + nodes[i] * d_val for i in range(5))
                for deg in (0, 1, 2, 3):
                    val = sum(ws5[i] * pow(xs[i], deg) for i in range(5))
                    if val != 0:
                        lag5_fail += 1

    if defect_fail or lag4_fail or lag5_fail:
        _fail("Ruzsa defect or Lagrange annihilator check failed")

    return {
        "foote_murty_groups": fm_groups,
        "delta_excess": {
            "margin_27_1000": margin_27_1000,
            "bracket_6dp_low": 27128,
            "bracket_6dp_high": 27129,
            "sandwich_low_ok": sandwich_low_ok,
            "sandwich_high_ok": sandwich_high_ok,
        },
        "mirror_gain": mirror_records,
        "ruzsa_algebraic_core": {
            "defect_failures": defect_fail,
            "lagrange_k4_failures": lag4_fail,
            "lagrange_k5_failures": lag5_fail,
        },
    }


def _sieve_primes(limit: int) -> List[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = 0
    is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            start = i * i
            is_p[start : limit + 1 : i] = bytearray(((limit - start) // i) + 1)
    return [i for i, flag in enumerate(is_p) if flag]


def _poly_has_root_fp(c2: int, c1: int, c0: int, p: int) -> bool:
    for x in range(p):
        val = ((((x + c2) * x + c1) * x) + c0) % p
        if val == 0:
            return True
    return False


def cubic_norm_mod(u0: int, u1: int, u2: int, c2: int, c1: int, c0: int, p: int) -> int:
    a00, a10, a20 = u0, u1, u2
    a01, a11, a21 = -c0 * u2, u0 - c1 * u2, u1 - c2 * u2
    a02 = -c0 * u1 + c2 * c0 * u2
    a12 = -c1 * u1 + (c2 * c1 - c0) * u2
    a22 = u0 - c2 * u1 + (c2 * c2 - c1) * u2
    det = (
        a00 * (a11 * a22 - a12 * a21)
        - a01 * (a10 * a22 - a12 * a20)
        + a02 * (a10 * a21 - a11 * a20)
    )
    return det % p


def _is_inert_field(field_id: str, p: int) -> bool:
    if field_id == "K7":
        return p != 7 and (p % 7) in (2, 3, 4, 5)
    if field_id == "K9":
        return p != 3 and (p % 9) in (2, 4, 5, 7)
    if field_id == "K13":
        return p != 13 and (p % 13) not in (1, 5, 8, 12)
    if field_id == "S3_x3m2":
        return p >= 5 and (p % 3 == 1) and (pow(2, (p - 1) // 3, p) != 1)
    _fail(f"Unknown field_id: {field_id}")
    return False


def _verify_four_term_k7_p5() -> Dict[str, int]:
    p = 5
    m_cells = 4 * p * p * p
    mod_m = 2197 * p
    c_cell = [0] * m_cells
    for a in range(m_cells):
        v1 = (a // (4 * p * p)) % p
        v2 = (a // (4 * p)) % p
        v3 = (a // 4) % p
        b1 = (a // (p * p)) % 4
        b2 = (a // p) % 4
        b3 = a % 4
        pv = cubic_norm_mod(v1, v2, v3, 1, -2, -1, p)
        c_cell[a] = b1 + 13 * b2 + 169 * b3 + 2197 * pv

    zero_diff_total = 0
    outside_one_cell = 0
    for a in range(m_cells):
        c0 = c_cell[a]
        for b in range(m_cells):
            base1 = a + b
            base2 = a + 2 * b
            base3 = a + 3 * b
            for e1 in (0, 1):
                i1 = (base1 + e1) % m_cells
                t1 = 3 * c_cell[i1] - c0
                for e2 in (0, 1):
                    i2 = (base2 + e1 + e2) % m_cells
                    t2 = t1 - 3 * c_cell[i2]
                    for e3 in (0, 1):
                        i3 = (base3 + e1 + e2 + e3) % m_cells
                        d3 = (t2 + c_cell[i3]) % mod_m
                        if d3 == 0:
                            zero_diff_total += 1
                            cell0 = a // 4
                            if not (
                                i1 // 4 == cell0
                                and i2 // 4 == cell0
                                and i3 // 4 == cell0
                            ):
                                outside_one_cell += 1
    if zero_diff_total != 1200 or outside_one_cell != 0:
        _fail("four-term.md K7 p=5 exhaustive cell check failed")
    return {
        "prime": p,
        "cells": m_cells,
        "cases_checked": m_cells * m_cells * 8,
        "zero_diff_total": zero_diff_total,
        "outside_one_cell": outside_one_cell,
    }


def verify_chebotarev_ruzsa_braid(primes: Sequence[int]) -> Dict[str, object]:
    fields: Tuple[Tuple[str, str, int, int, int, int, int, int, int], ...] = (
        ("K7", "C3", 49, 2, 3, 1, -2, -1, 7),
        ("K9", "C3", 81, 2, 3, 0, -3, 1, 3),
        ("K13", "C3", 169, 2, 3, 1, -4, 1, 13),
        ("S3_x3m2", "S3", 108, 1, 3, 0, 0, -2, 6),
    )

    # Pre-index primes inside each short-interval window once for exact reuse across fields & nulls
    win_primes: List[List[int]] = []
    idx = 0
    n_primes = len(primes)
    for x, h in CHEBOTAREV_WINDOWS:
        while idx < n_primes and primes[idx] <= x:
            idx += 1
        j = idx
        cur: List[int] = []
        hi = x + h
        while j < n_primes and primes[j] <= hi:
            cur.append(primes[j])
            j += 1
        win_primes.append(cur)

    field_records: List[Dict[str, object]] = []
    for fid, grp, disc, num_d, den_d, c2, c1, c0, ram_prod in fields:
        # Cross-check Frobenius rule vs direct F_p root search for all unramified p <= 500
        mismatches = 0
        checked_le500 = 0
        for p in primes:
            if p > 500:
                break
            if ram_prod % p == 0:
                continue
            checked_le500 += 1
            rule_in = _is_inert_field(fid, p)
            direct_in = not _poly_has_root_fp(c2, c1, c0, p)
            if rule_in != direct_in:
                mismatches += 1
        if mismatches != 0:
            _fail(f"Frobenius mismatch in {fid}")

        win_recs: List[Dict[str, int]] = []
        max_cnt_bps = 0
        max_sm_bps = 0
        for w_idx, (x, h) in enumerate(CHEBOTAREV_WINDOWS):
            wp = win_primes[w_idx]
            c_all = len(wp)
            c_in = 0
            w_all = 0
            w_in = 0
            first_inert = 0
            for p in wp:
                wt = 6 * (p - x) * (x + h - p)
                w_all += wt
                if _is_inert_field(fid, p):
                    c_in += 1
                    w_in += wt
                    if first_inert == 0:
                        first_inert = p
            if first_inert == 0:
                _fail(f"No inert prime found in window ({x}, {h}) for {fid}")
            first_irred = 0 if _poly_has_root_fp(c2, c1, c0, first_inert) else 1
            if first_irred != 1:
                _fail(f"First inert prime {first_inert} failed F_p irreducibility for {fid}")

            sq_x = math.isqrt(x)
            cnt_diff = abs(den_d * c_in - num_d * c_all)
            cnt_bps = (10_000 * cnt_diff) // (num_d * sq_x)
            sm_diff = abs(den_d * w_in - num_d * w_all)
            sm_bps = (10_000 * sm_diff) // (num_d * h * h * sq_x)
            if cnt_bps > max_cnt_bps:
                max_cnt_bps = cnt_bps
            if sm_bps > max_sm_bps:
                max_sm_bps = sm_bps
            win_recs.append(
                {
                    "x": x,
                    "h": h,
                    "pi_all": c_all,
                    "pi_inert": c_in,
                    "first_inert_prime": first_inert,
                    "first_inert_verified_irred": first_irred,
                    "count_abs_err_num": cnt_diff,
                    "count_err_bps_sqrtx": cnt_bps,
                    "smooth_err_bps_sqrtx": sm_bps,
                }
            )
        if max_cnt_bps >= 2500 or max_sm_bps >= 2500:
            _fail(f"Short-interval Chebotarev envelope exceeded for {fid}")
        field_records.append(
            {
                "field": fid,
                "galois_group": grp,
                "base_discriminant": disc,
                "density_num": num_d,
                "density_den": den_d,
                "fp_irred_checked_le500": checked_le500,
                "fp_irred_mismatches_le500": mismatches,
                "max_count_err_bps_sqrtx": max_cnt_bps,
                "max_smooth_err_bps_sqrtx": max_sm_bps,
                "envelope_pass": 1,
                "windows": win_recs,
            }
        )

    # Matched density null (32 deterministic SplitMix64 seeds at delta = 2/3) & biased null (delta = 23/30)
    null_seeds = 32
    null_c3_max_cnt_list: List[int] = []
    null_c3_max_sm_list: List[int] = []
    null_s3_max_cnt_list: List[int] = []
    null_s3_max_sm_list: List[int] = []
    biased_max_cnt_list: List[int] = []
    biased_max_sm_list: List[int] = []

    for seed_idx in range(null_seeds):
        _, st_c3 = _splitmix64((0x243F6A8885A308D3 + seed_idx * 0xD1B54A32D192ED03) & MASK64)
        _, st_s3 = _splitmix64((0x13198A2E03707344 + seed_idx * 0x94D049BB133111EB) & MASK64)
        _, st_bi = _splitmix64((0xA4093822299F31D0 + seed_idx * 0xBF58476D1CE4E5B9) & MASK64)
        mc_c3 = ms_c3 = 0
        mc_s3 = ms_s3 = 0
        mc_bi = ms_bi = 0
        for w_idx, (x, h) in enumerate(CHEBOTAREV_WINDOWS):
            wp = win_primes[w_idx]
            c_all = len(wp)
            w_all = 0
            c_c3 = w_c3 = 0
            c_s3 = w_s3 = 0
            c_bi = w_bi = 0
            for p in wp:
                wt = 6 * (p - x) * (x + h - p)
                w_all += wt
                # Modulo-bias-free mod-3 rejection under uniform 64-bit words (UINT64_MAX % 3 == 0)
                while True:
                    st_c3, z = _splitmix64(st_c3)
                    if z != UINT64_MAX:
                        break
                if (z % 3) != 0:
                    c_c3 += 1
                    w_c3 += wt
                while True:
                    st_s3, z2 = _splitmix64(st_s3)
                    if z2 != UINT64_MAX:
                        break
                if (z2 % 3) == 0:
                    c_s3 += 1
                    w_s3 += wt
                # Biased null: density 23/30 tested against target 2/3 = 20/30 (drift +1/10)
                # 2^64 mod 30 == 16, so reject z >= 2^64 - 16
                while True:
                    st_bi, z3 = _splitmix64(st_bi)
                    if z3 < (1 << 64) - 16:
                        break
                if (z3 % 30) < 23:
                    c_bi += 1
                    w_bi += wt
            sq_x = math.isqrt(x)
            den_h2 = h * h * sq_x
            b_c3_c = (10_000 * abs(3 * c_c3 - 2 * c_all)) // (2 * sq_x)
            b_c3_s = (10_000 * abs(3 * w_c3 - 2 * w_all)) // (2 * den_h2)
            b_s3_c = (10_000 * abs(3 * c_s3 - c_all)) // sq_x
            b_s3_s = (10_000 * abs(3 * w_s3 - w_all)) // den_h2
            b_bi_c = (10_000 * abs(3 * c_bi - 2 * c_all)) // (2 * sq_x)
            b_bi_s = (10_000 * abs(3 * w_bi - 2 * w_all)) // (2 * den_h2)
            if b_c3_c > mc_c3:
                mc_c3 = b_c3_c
            if b_c3_s > ms_c3:
                ms_c3 = b_c3_s
            if b_s3_c > mc_s3:
                mc_s3 = b_s3_c
            if b_s3_s > ms_s3:
                ms_s3 = b_s3_s
            if b_bi_c > mc_bi:
                mc_bi = b_bi_c
            if b_bi_s > ms_bi:
                ms_bi = b_bi_s
        null_c3_max_cnt_list.append(mc_c3)
        null_c3_max_sm_list.append(ms_c3)
        null_s3_max_cnt_list.append(mc_s3)
        null_s3_max_sm_list.append(ms_s3)
        biased_max_cnt_list.append(mc_bi)
        biased_max_sm_list.append(ms_bi)

    # Exhaustive cubic-norm zero checks (inert vs split negative control)
    norm_controls: List[Dict[str, int]] = []
    control_specs = (
        ("K7", 1, -2, -1, 5, 13),
        ("K9", 0, -3, 1, 5, 17),
        ("K13", 1, -4, 1, 7, 5),
        ("S3_x3m2", 0, 0, -2, 7, 31),
    )
    for fid, c2, c1, c0, p_in, p_sp in control_specs:
        z_in = 0
        for u0 in range(p_in):
            for u1 in range(p_in):
                for u2 in range(p_in):
                    if cubic_norm_mod(u0, u1, u2, c2, c1, c0, p_in) == 0:
                        z_in += 1
        z_sp = 0
        for u0 in range(p_sp):
            for u1 in range(p_sp):
                for u2 in range(p_sp):
                    if cubic_norm_mod(u0, u1, u2, c2, c1, c0, p_sp) == 0:
                        z_sp += 1
        expected_sp = 3 * p_sp * p_sp - 3 * p_sp + 1
        if z_in != 1 or z_sp != expected_sp:
            _fail(f"Cubic norm zero-count control failed for {fid}")
        norm_controls.append(
            {
                "inert_prime": p_in,
                "inert_zeros": z_in,
                "split_prime": p_sp,
                "split_zeros": z_sp,
                "split_expected_3p2_3p_1": expected_sp,
            }
        )

    # Exact Delta^3 P(v) == 6 P(h) mod 7 check on S3_x3m2
    delta3_s3_fail = 0
    p_chk = 7
    test_hs = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3), (4, 5, 6), (2, 1, 5))
    for h0, h1, h2 in test_hs:
        rhs = (6 * cubic_norm_mod(h0, h1, h2, 0, 0, -2, p_chk)) % p_chk
        for v0 in range(p_chk):
            for v1 in range(p_chk):
                for v2 in range(p_chk):
                    p0 = cubic_norm_mod(v0, v1, v2, 0, 0, -2, p_chk)
                    p1 = cubic_norm_mod((v0 + h0) % p_chk, (v1 + h1) % p_chk, (v2 + h2) % p_chk, 0, 0, -2, p_chk)
                    p2 = cubic_norm_mod((v0 + 2 * h0) % p_chk, (v1 + 2 * h1) % p_chk, (v2 + 2 * h2) % p_chk, 0, 0, -2, p_chk)
                    p3 = cubic_norm_mod((v0 + 3 * h0) % p_chk, (v1 + 3 * h1) % p_chk, (v2 + 3 * h2) % p_chk, 0, 0, -2, p_chk)
                    lhs = (-p0 + 3 * p1 - 3 * p2 + p3) % p_chk
                    if lhs != rhs:
                        delta3_s3_fail += 1
    if delta3_s3_fail != 0:
        _fail("Delta^3 P(v) == 6 P(h) check failed")

    four_term_k7 = _verify_four_term_k7_p5()

    biased_min_cnt = min(biased_max_cnt_list)
    if biased_min_cnt <= 2500:
        _fail("Biased adversarial null failed to blow up beyond sqrt(x) envelope")

    return {
        "fields": field_records,
        "matched_density_null": {
            "seeds": null_seeds,
            "c3_delta_2_3_mean_max_count_bps": sum(null_c3_max_cnt_list) // null_seeds,
            "c3_delta_2_3_min_max_count_bps": min(null_c3_max_cnt_list),
            "c3_delta_2_3_max_max_count_bps": max(null_c3_max_cnt_list),
            "c3_delta_2_3_mean_max_smooth_bps": sum(null_c3_max_sm_list) // null_seeds,
            "s3_delta_1_3_mean_max_count_bps": sum(null_s3_max_cnt_list) // null_seeds,
            "s3_delta_1_3_min_max_count_bps": min(null_s3_max_cnt_list),
            "s3_delta_1_3_max_max_count_bps": max(null_s3_max_cnt_list),
            "s3_delta_1_3_mean_max_smooth_bps": sum(null_s3_max_sm_list) // null_seeds,
            "biased_23_30_min_max_count_bps": biased_min_cnt,
            "biased_23_30_mean_max_count_bps": sum(biased_max_cnt_list) // null_seeds,
            "biased_23_30_mean_max_smooth_bps": sum(biased_max_sm_list) // null_seeds,
        },
        "cubic_norm_inert_vs_split_controls": norm_controls,
        "s3_p7_delta3_identities_checked": len(test_hs) * p_chk * p_chk * p_chk,
        "s3_p7_delta3_failures": delta3_s3_fail,
        "four_term_k7_p5_exhaustive": four_term_k7,
    }


def _probe_u2_group(
    label: str, p: int, q: int, c2: int, c1: int, c0: int, alpha_den: int
) -> Dict[str, object]:
    p3 = p * p * p
    n_tot = p3 * q
    pq = p * q

    ptab = [0] * p3
    u_dec: List[Tuple[int, int, int]] = []
    for u0 in range(p):
        for u1 in range(p):
            for u2 in range(p):
                ptab[(u0 * p + u1) * p + u2] = cubic_norm_mod(u0, u1, u2, c2, c1, c0, p)
                u_dec.append((u0, u1, u2))

    in_a = bytearray(n_tot)
    a_elems: List[Tuple[int, int]] = []
    for vi in range(p3):
        pv = ptab[vi]
        for y in range(q):
            r = (y * y * p - pv * q) % pq
            d0 = r if r <= pq - r else pq - r
            if 2 * alpha_den * d0 < pq:
                in_a[vi * q + y] = 1
                a_elems.append((vi, y))

    sz = len(a_elems)
    r_cnt = [0] * n_tot
    for vi1, y1 in a_elems:
        a0, a1, a2 = u_dec[vi1]
        for vi2, y2 in a_elems:
            b0, b1, b2 = u_dec[vi2]
            vs = (((a0 + b0) % p) * p + ((a1 + b1) % p)) * p + ((a2 + b2) % p)
            ys = (y1 + y2) % q
            r_cnt[vs * q + ys] += 1
    energy = sum(c * c for c in r_cnt)
    u24_num = n_tot * energy - sz * sz * sz * sz
    u24_den = n_tot * n_tot * n_tot * n_tot
    if u24_num < 0:
        _fail("Cauchy-Schwarz U2^4 non-negativity violated")

    ap3_nt = 0
    ap4_nt = 0
    ap4_cross = 0
    for vi0, y0 in a_elems:
        a0, a1, a2 = u_dec[vi0]
        for vi1, y1 in a_elems:
            if vi0 == vi1 and y0 == y1:
                continue
            b0, b1, b2 = u_dec[vi1]
            c0_v = (2 * b0 - a0) % p
            c1_v = (2 * b1 - a1) % p
            c2_v = (2 * b2 - a2) % p
            vi2 = (c0_v * p + c1_v) * p + c2_v
            y2 = (2 * y1 - y0) % q
            if in_a[vi2 * q + y2]:
                ap3_nt += 1
                d0_v = (3 * b0 - 2 * a0) % p
                d1_v = (3 * b1 - 2 * a1) % p
                d2_v = (3 * b2 - 2 * a2) % p
                vi3 = (d0_v * p + d1_v) * p + d2_v
                y3 = (3 * y1 - 2 * y0) % q
                if in_a[vi3 * q + y3]:
                    ap4_nt += 1
                    if vi0 != vi1:
                        ap4_cross += 1

    # Deterministic matched-size pseudorandom SplitMix64 Fisher-Yates null (with modulo-bias rejection)
    _, seed = _splitmix64((0x9E3779B97F4A7C15 ^ (p * 10007 + q)) & MASK64)
    perm = list(range(n_tot))
    for i in range(n_tot - 1, 0, -1):
        seed, j = _splitmix64_bounded(seed, i + 1)
        perm[i], perm[j] = perm[j], perm[i]
    in_r = bytearray(n_tot)
    r_elems: List[Tuple[int, int]] = []
    for k in range(sz):
        idx = perm[k]
        in_r[idx] = 1
        r_elems.append((idx // q, idx % q))

    rr_cnt = [0] * n_tot
    for vi1, y1 in r_elems:
        a0, a1, a2 = u_dec[vi1]
        for vi2, y2 in r_elems:
            b0, b1, b2 = u_dec[vi2]
            vs = (((a0 + b0) % p) * p + ((a1 + b1) % p)) * p + ((a2 + b2) % p)
            ys = (y1 + y2) % q
            rr_cnt[vs * q + ys] += 1
    null_energy = sum(c * c for c in rr_cnt)
    null_u24_num = n_tot * null_energy - sz * sz * sz * sz

    null_ap3_nt = 0
    null_ap4_nt = 0
    for vi0, y0 in r_elems:
        a0, a1, a2 = u_dec[vi0]
        for vi1, y1 in r_elems:
            if vi0 == vi1 and y0 == y1:
                continue
            b0, b1, b2 = u_dec[vi1]
            vi2 = ((((2 * b0 - a0) % p) * p + ((2 * b1 - a1) % p)) * p) + ((2 * b2 - a2) % p)
            y2 = (2 * y1 - y0) % q
            if in_r[vi2 * q + y2]:
                null_ap3_nt += 1
                vi3 = ((((3 * b0 - 2 * a0) % p) * p + ((3 * b1 - 2 * a1) % p)) * p) + ((3 * b2 - 2 * a2) % p)
                y3 = (3 * y1 - 2 * y0) % q
                if in_r[vi3 * q + y3]:
                    null_ap4_nt += 1

    if ap4_cross != 0:
        _fail(f"Non-zero cross-fiber 4-AP in U2 group {label}")
    if null_ap4_nt <= 10 * ap4_nt:
        _fail(f"U2 4-AP collapse below 10x on {label}")

    return {
        "label": label,
        "p": p,
        "q": q,
        "group_order": n_tot,
        "alpha_den": alpha_den,
        "set_size": sz,
        "additive_energy": energy,
        "u2_4_num": u24_num,
        "u2_4_den": u24_den,
        "ap3_nt": ap3_nt,
        "ap4_nt": ap4_nt,
        "ap4_cross_fiber": ap4_cross,
        "null_additive_energy": null_energy,
        "null_u2_4_num": null_u24_num,
        "null_ap3_nt": null_ap3_nt,
        "null_ap4_nt": null_ap4_nt,
    }


def verify_ruzsa_weyl_u2_probe() -> Dict[str, object]:
    _verify_splitmix64_rejection()
    g1 = _probe_u2_group("K7_p5_q101", 5, 101, 1, -2, -1, 21)
    g2 = _probe_u2_group("K7_p5_q199", 5, 199, 1, -2, -1, 21)
    g3 = _probe_u2_group("S3_p7_q101", 7, 101, 0, 0, -2, 29)
    # Verify exact rational monotonicity: U2^4(q=199) < U2^4(q=101)
    u1 = Fraction(int(g1["u2_4_num"]), int(g1["u2_4_den"]))
    u2 = Fraction(int(g2["u2_4_num"]), int(g2["u2_4_den"]))
    shrink_ok = 1 if u2 < u1 else 0
    if shrink_ok != 1:
        _fail("U2^4 did not shrink monotonically from q=101 to q=199")
    return {
        "u2_monotone_shrink_k7_q101_to_q199": shrink_ok,
        "cross_fiber_4ap_total": int(g1["ap4_cross_fiber"]) + int(g2["ap4_cross_fiber"]) + int(g3["ap4_cross_fiber"]),
        "groups": [g1, g2, g3],
    }


def build_certificate() -> Dict[str, object]:
    primes = _sieve_primes(PRIME_LIMIT)
    if len(primes) != 78498:
        _fail(f"Unexpected pi(10^6)={len(primes)}")
    return {
        "metadata": {
            "schema": "math0.erh_tensor.certificate.v1",
            "prime_limit": PRIME_LIMIT,
            "pi_limit": len(primes),
            "arithmetic": "exact_int64_rational_zero_float",
        },
        "placed_tensor_split": verify_placed_tensor_split(),
        "infimal_convolution_monoid": verify_infimal_convolution(),
        "algebraic_constants_and_groups": verify_algebraic_constants_and_groups(),
        "chebotarev_ruzsa_braid": verify_chebotarev_ruzsa_braid(primes),
        "ruzsa_weyl_u2_probe": verify_ruzsa_weyl_u2_probe(),
    }


def render_certificate_json(cert: Dict[str, object]) -> str:
    return json.dumps(cert, indent=2, sort_keys=False) + "\n"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit canonical certificate JSON to stdout")
    parser.add_argument("--check", action="store_true", help="Verify against committed certificate.json")
    parser.add_argument("--write-cert", action="store_true", help="Write canonical certificate.json")
    parser.add_argument("--c-bin", type=str, default="", help="Compare stdout of C11 binary --json byte-for-byte")
    args = parser.parse_args(argv)

    cert = build_certificate()
    text = render_certificate_json(cert)
    text_bytes = text.encode("utf-8")
    digest = hashlib.sha256(text_bytes).hexdigest()

    script_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(script_dir, "certificate.json")

    if args.write_cert:
        with open(cert_path, "wb") as fh:
            fh.write(text_bytes)

    if args.check:
        if not os.path.exists(cert_path):
            _fail(f"Missing certificate file: {cert_path}")
        with open(cert_path, "rb") as fh:
            committed = fh.read()
        if committed != text_bytes:
            _fail("Committed certificate.json differs from live exact computation")

    if args.c_bin:
        proc = subprocess.run(
            [args.c_bin, "--json"],
            capture_output=True,
            check=True,
        )
        if proc.stdout != text_bytes:
            _fail("C11 binary --json output differs from Python canonical JSON")

    if args.json:
        sys.stdout.write(text)
    else:
        sys.stdout.write(f"ERH_TENSOR_VERIFY_PASS=1 SHA256={digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
