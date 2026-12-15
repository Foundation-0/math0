#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0

Independent exact rational/integer Python verifier for the finite-power
catalytic Strassen Positivstellensatz converse study.

Hygiene invariants (enforced by the test suite and CI):
  - Pure standard library only (`fractions.Fraction`, `math.gcd`, exact `int`)
  - Zero bare `assert` statements (`ast.Assert` count == 0)
  - Zero floating-point literals, zero `ast.Div` (`/`), zero `ast.Pow` (`**`)
  - Byte-identical canonical JSON SHA-256 parity across Python (`-I -B`,
    `-I -O -B`, `-I -B -W error`) and ISO C11 (`-O3`, ASan/UBSan)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import subprocess
import sys
import tempfile
from fractions import Fraction
from typing import Dict, List, Sequence, Tuple


SCHEMA_VERSION = "strassen-positivstellensatz-converse-v1"


def fail(msg: str) -> None:
    raise ValueError(msg)


def int_pow(base: int, exp: int) -> int:
    if exp < 0:
        fail("negative exponent not supported")
    acc = 1
    for _ in range(exp):
        acc = acc * base
    return acc


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        fail("rational division by zero")
    inv_b = Fraction(b.denominator, b.numerator)
    return a * inv_b


def frac_str(q: Fraction) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def lcm_int(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    g = math.gcd(a, b)
    return (a // g) * b


# ============================================================================
# 1. Constructive Certified Rational Fourier-Motzkin Elimination
# ============================================================================


def fm_solve_system(
    rows: List[Tuple[List[Fraction], Fraction, List[Fraction]]],
    nvars: int,
    norig: int,
) -> Tuple[bool, List[Fraction], List[Fraction]]:
    """Solve `A w <= b` constructively over Q; returns (feasible, w, y_dual)."""
    if nvars == 0:
        for _, rhs, cert in rows:
            if rhs < 0:
                return (False, [], list(cert))
        return (True, [], [Fraction(0)] * norig)

    last = nvars - 1
    next_rows: List[Tuple[List[Fraction], Fraction, List[Fraction]]] = []

    for coeffs, rhs, cert in rows:
        if coeffs[last] == 0:
            next_rows.append((coeffs[:last], rhs, list(cert)))

    for p_coeffs, p_rhs, p_cert in rows:
        cp = p_coeffs[last]
        if cp <= 0:
            continue
        for n_coeffs, n_rhs, n_cert in rows:
            cn = n_coeffs[last]
            if cn >= 0:
                continue
            neg_cn = -cn
            new_coeffs = [
                neg_cn * p_coeffs[j] + cp * n_coeffs[j] for j in range(last)
            ]
            new_rhs = neg_cn * p_rhs + cp * n_rhs
            new_cert = [
                neg_cn * p_cert[o] + cp * n_cert[o] for o in range(norig)
            ]
            next_rows.append((new_coeffs, new_rhs, new_cert))

    feasible, sub_w, dual_y = fm_solve_system(next_rows, last, norig)
    if not feasible:
        return (False, [], dual_y)

    lowers: List[Fraction] = []
    uppers: List[Fraction] = []
    for coeffs, rhs, _ in rows:
        c = coeffs[last]
        if c == 0:
            continue
        s = Fraction(0)
        for j in range(last):
            s = s + coeffs[j] * sub_w[j]
        bound = frac_div(rhs - s, c)
        if c < 0:
            lowers.append(bound)
        else:
            uppers.append(bound)

    if lowers:
        t = max(lowers)
    elif uppers:
        t = min(uppers)
    else:
        t = Fraction(0)

    return (True, sub_w + [t], [Fraction(0)] * norig)


def verify_cone_separator(
    moves_u: Sequence[Sequence[int]],
    moves_v: Sequence[Sequence[int]],
    x: Sequence[int],
    y: Sequence[int],
    w: Sequence[Fraction],
) -> bool:
    if len(w) != 4:
        return False
    for wj in w:
        if wj < 0:
            return False
    for uk, vk in zip(moves_u, moves_v):
        lu = sum((w[j] * uk[j] for j in range(4)), Fraction(0))
        lv = sum((w[j] * vk[j] for j in range(4)), Fraction(0))
        if lu > lv:
            return False
    lx = sum((w[j] * x[j] for j in range(4)), Fraction(0))
    ly = sum((w[j] * y[j] for j in range(4)), Fraction(0))
    return ly < lx


def verify_catalytic_dom(
    moves_u: Sequence[Sequence[int]],
    moves_v: Sequence[Sequence[int]],
    x: Sequence[int],
    y: Sequence[int],
    d_scale: int,
    q_mults: Sequence[int],
) -> bool:
    if d_scale <= 0 or len(q_mults) != len(moves_u):
        return False
    for qk in q_mults:
        if qk < 0:
            return False
    for j in range(4):
        lhs = d_scale * x[j] + sum(q_mults[k] * moves_v[k][j] for k in range(len(moves_u)))
        rhs = d_scale * y[j] + sum(q_mults[k] * moves_u[k][j] for k in range(len(moves_u)))
        if lhs > rhs:
            return False
    return True


def solve_catalytic_cone(
    moves_u: Sequence[Sequence[int]],
    moves_v: Sequence[Sequence[int]],
    x: Sequence[int],
    y: Sequence[int],
) -> Dict[str, object]:
    n_moves = len(moves_u)
    norig = 4 + n_moves + 1
    rows: List[Tuple[List[Fraction], Fraction, List[Fraction]]] = []

    for j in range(4):
        coeffs = [Fraction(-1) if c == j else Fraction(0) for c in range(4)]
        cert = [Fraction(1) if o == j else Fraction(0) for o in range(norig)]
        rows.append((coeffs, Fraction(0), cert))

    for k in range(n_moves):
        coeffs = [Fraction(moves_u[k][c] - moves_v[k][c]) for c in range(4)]
        cert = [Fraction(1) if o == 4 + k else Fraction(0) for o in range(norig)]
        rows.append((coeffs, Fraction(0), cert))

    sep_coeffs = [Fraction(y[c] - x[c]) for c in range(4)]
    sep_cert = [Fraction(1) if o == 4 + n_moves else Fraction(0) for o in range(norig)]
    rows.append((sep_coeffs, Fraction(-1), sep_cert))

    feasible, w_sol, y_dual = fm_solve_system(rows, 4, norig)

    if feasible:
        ok = verify_cone_separator(moves_u, moves_v, x, y, w_sol)
        return {
            "D": 0,
            "primal_feasible": True,
            "q": [0] * n_moves,
            "sep_w": [frac_str(wj) for wj in w_sol],
            "verified": ok,
        }

    ok = True
    for yv in y_dual:
        if yv < 0:
            ok = False
    for c in range(4):
        col_sum = sum((y_dual[o] * rows[o][0][c] for o in range(norig)), Fraction(0))
        if col_sum != 0:
            ok = False
    y_last = y_dual[4 + n_moves]
    if y_last <= 0:
        ok = False
        return {
            "D": 0,
            "primal_feasible": False,
            "q": [0] * n_moves,
            "sep_w": ["0", "0", "0", "0"],
            "verified": False,
        }

    lam = [frac_div(y_dual[4 + k], y_last) for k in range(n_moves)]
    d_scale = 1
    for lk in lam:
        d_scale = lcm_int(d_scale, lk.denominator)
    q_mults = [lk.numerator * (d_scale // lk.denominator) for lk in lam]

    g_all = d_scale
    for qk in q_mults:
        g_all = math.gcd(g_all, qk)
    d_scale = d_scale // g_all
    q_mults = [qk // g_all for qk in q_mults]

    if not verify_catalytic_dom(moves_u, moves_v, x, y, d_scale, q_mults):
        ok = False

    return {
        "D": d_scale,
        "primal_feasible": False,
        "q": q_mults,
        "sep_w": ["0", "0", "0", "0"],
        "verified": ok,
    }


# ============================================================================
# 2. Exact mm222 Rank-7 Strassen & Rank-8 Naive Certificates
# ============================================================================


STRASSEN_U: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 1),
    (0, 0, 1, 1),
    (1, 0, 0, 0),
    (0, 0, 0, 1),
    (1, 1, 0, 0),
    (-1, 0, 1, 0),
    (0, 1, 0, -1),
)

STRASSEN_V: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 1),
    (1, 0, 0, 0),
    (0, 1, 0, -1),
    (-1, 0, 1, 0),
    (0, 0, 0, 1),
    (1, 1, 0, 0),
    (0, 0, 1, 1),
)

STRASSEN_W: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 1),
    (0, 0, 1, -1),
    (0, 1, 0, 1),
    (1, 0, 1, 0),
    (-1, 1, 0, 0),
    (0, 0, 0, 1),
    (1, 0, 0, 0),
)

NAIVE_U: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
)

NAIVE_V: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 0),
    (0, 0, 1, 0),
    (0, 1, 0, 0),
    (0, 0, 0, 1),
    (1, 0, 0, 0),
    (0, 0, 1, 0),
    (0, 1, 0, 0),
    (0, 0, 0, 1),
)

NAIVE_W: Tuple[Tuple[int, int, int, int], ...] = (
    (1, 0, 0, 0),
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
    (0, 0, 0, 1),
)


def mm222_coeff(i: int, j: int, k: int) -> int:
    if (i, j, k) in (
        (0, 0, 0),
        (1, 2, 0),
        (0, 1, 1),
        (1, 3, 1),
        (2, 0, 2),
        (3, 2, 2),
        (2, 1, 3),
        (3, 3, 3),
    ):
        return 1
    return 0


def check_rank_tensor(
    u: Sequence[Sequence[int]],
    v: Sequence[Sequence[int]],
    w: Sequence[Sequence[int]],
) -> int:
    rank = len(u)
    matched = 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                acc = sum(u[r][i] * v[r][j] * w[r][k] for r in range(rank))
                if acc == mm222_coeff(i, j, k):
                    matched = matched + 1
    return matched


def eval_rank_decomp(
    u: Sequence[Sequence[int]],
    v: Sequence[Sequence[int]],
    w: Sequence[Sequence[int]],
    a: Sequence[int],
    b: Sequence[int],
) -> Tuple[int, int, int, int]:
    out = [0, 0, 0, 0]
    for r in range(len(u)):
        ua = sum(u[r][i] * a[i] for i in range(4))
        vb = sum(v[r][j] * b[j] for j in range(4))
        prod = ua * vb
        for k in range(4):
            out[k] = out[k] + prod * w[r][k]
    return (out[0], out[1], out[2], out[3])


def eval_mm222_direct(a: Sequence[int], b: Sequence[int]) -> Tuple[int, int, int, int]:
    return (
        a[0] * b[0] + a[1] * b[2],
        a[0] * b[1] + a[1] * b[3],
        a[2] * b[0] + a[3] * b[2],
        a[2] * b[1] + a[3] * b[3],
    )


# ============================================================================
# 3. SumOrGap Boolean Kronecker Additivity: I_N \otimes (J_3 - I_3)
# ============================================================================


def derange3_max_valid_rect_area() -> int:
    max_area = 0
    for rmask in range(8):
        for cmask in range(8):
            hits_diag = any(
                ((rmask >> i) & 1) and ((cmask >> i) & 1) for i in range(3)
            )
            if hits_diag:
                continue
            area = sum(
                1
                for i in range(3)
                for j in range(3)
                if ((rmask >> i) & 1) and ((cmask >> j) & 1)
            )
            if area > max_area:
                max_area = area
    return max_area


def verify_kron_id_derange3(
    n_blocks: int,
    rect_override: Sequence[Tuple[Sequence[int], Sequence[int]]] | None = None,
) -> Tuple[bool, int, int]:
    dim = 3 * n_blocks
    weight = 0
    ok = True
    if rect_override is None:
        rects = [
            (
                tuple(1 if (x // 3 == b and x % 3 == r) else 0 for x in range(dim)),
                tuple(1 if (y // 3 == b and y % 3 != r) else 0 for y in range(dim)),
            )
            for b in range(n_blocks)
            for r in range(3)
        ]
    else:
        rects = list(rect_override)

    for x in range(dim):
        bx, ix = x // 3, x % 3
        for y in range(dim):
            by, jy = y // 3, y % 3
            target = 1 if (bx == by and ix != jy) else 0
            weight = weight + target
            cover = sum(r_row[x] * r_col[y] for r_row, r_col in rects)
            if cover != target:
                ok = False
    return (ok, weight, len(rects))


# ============================================================================
# 4. Z2Semiring & Five Formal Obstructions
# ============================================================================


def z2_mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def z2_pow(a: Tuple[int, int], n: int) -> Tuple[int, int]:
    acc = (1, 0)
    for _ in range(n):
        acc = z2_mul(acc, a)
    return acc


def build_certificate() -> Dict[str, object]:
    # 1. Farkas conic dichotomy cases
    m1_u = ((4, 4, 4, 7),)
    m1_v = ((7, 7, 7, 5),)
    x_frac = (0, 0, 0, 1)
    y_frac = (2, 2, 2, 0)
    x_fail = (0, 0, 0, 2)
    y_fail = (1, 1, 1, 0)

    case_frac = solve_catalytic_cone(m1_u, m1_v, x_frac, y_frac)
    case_fail = solve_catalytic_cone(m1_u, m1_v, x_fail, y_fail)

    m2_u = ((4, 4, 4, 7), (3, 3, 6, 3))
    m2_v = ((7, 7, 7, 5), (5, 5, 4, 4))
    x_m2 = (0, 0, 1, 1)
    y_m2_dom = (19, 19, 0, 0)
    y_m2_sep = (18, 18, 0, 0)

    case_m2_dom = solve_catalytic_cone(m2_u, m2_v, x_m2, y_m2_dom)
    case_m2_sep = solve_catalytic_cone(m2_u, m2_v, x_m2, y_m2_sep)

    minimal_d2_q1_ok = verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 2, (1,))

    unit_d1_blocked = True
    for q in range(1001):
        if verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 1, (q,)):
            unit_d1_blocked = False

    bw = (2, 0, 0, 3)
    bw_u0 = sum(bw[j] * m1_u[0][j] for j in range(4))
    bw_v0 = sum(bw[j] * m1_v[0][j] for j in range(4))
    bw_xf = sum(bw[j] * x_fail[j] for j in range(4))
    bw_yf = sum(bw[j] * y_fail[j] for j in range(4))
    boundary_tight_ok = (
        bw_u0 == 29
        and bw_v0 == 29
        and bw_yf == 2
        and bw_xf == 6
        and bw_yf < bw_xf
    )

    # 2. mm222 rank-7 / rank-8 tensor & bilinear evaluation
    strassen_matches = check_rank_tensor(STRASSEN_U, STRASSEN_V, STRASSEN_W)
    naive_matches = check_rank_tensor(NAIVE_U, NAIVE_V, NAIVE_W)

    bilinear_tests_passed = 0
    for t in range(16):
        a = ((t + 1) * 3 - 7, t * 5 - 11, t * (-2) + 9, (t + 2) * 4 - 13)
        b = (t * 7 - 5, (t + 3) * (-3) - 1, t * 4 + 2, (t + 1) * 6 - 19)
        r_dir = eval_mm222_direct(a, b)
        r_str = eval_rank_decomp(STRASSEN_U, STRASSEN_V, STRASSEN_W, a, b)
        r_nai = eval_rank_decomp(NAIVE_U, NAIVE_V, NAIVE_W, a, b)
        if r_dir == r_str and r_dir == r_nai:
            bilinear_tests_passed = bilinear_tests_passed + 1

    pow7 = [int_pow(7, k) for k in range(1, 6)]
    pow8 = [int_pow(8, k) for k in range(1, 6)]
    pow_gap = [p8 - p7 for p7, p8 in zip(pow7, pow8)]
    all_pow_strict = all(p7 < p8 for p7, p8 in zip(pow7, pow8))

    # 3. SumOrGap Boolean Kronecker additivity
    max_rect_area = derange3_max_valid_rect_area()
    kron_weights: List[int] = []
    kron_ranks: List[int] = []
    kron_all_ok = max_rect_area == 2
    for n_blk in range(1, 5):
        ok_n, w_n, r_n = verify_kron_id_derange3(n_blk)
        kron_weights.append(w_n)
        kron_ranks.append(r_n)
        if not ok_n or w_n != 6 * n_blk or r_n != 3 * n_blk:
            kron_all_ok = False

    # 4. Obstructions 1..4
    z2_x, z2_y, z2_cat = (0, 2), (3, 0), (1, 1)
    obs1_cat_all = True
    obs1_odd_all_fail = True
    for n in range(9):
        xn = z2_pow(z2_x, n)
        yn = z2_pow(z2_y, n)
        xnc = z2_mul(xn, z2_cat)
        ync = z2_mul(yn, z2_cat)
        if not (xnc[0] <= ync[0] and xnc[1] <= ync[1]):
            obs1_cat_all = False
        if n % 2 == 1:
            if not (xn[1] == int_pow(2, n) and yn[1] == 0 and xn[1] > yn[1]):
                obs1_odd_all_fail = False

    obs2_zero_cat_collapse = all(
        int_pow(8, n) * 0 == 0 and int_pow(7, n) * 0 == 0 for n in range(6)
    )

    obs3_signed_ok = True
    for ea in range(3):
        for oa in range(3):
            for eb in range(2):
                for ob in range(2):
                    ab = z2_mul((ea, oa), (eb, ob))
                    if (ab[0] - ab[1]) != (ea - oa) * (eb - ob):
                        obs3_signed_ok = False
    u2 = z2_mul((0, 3), (0, 3))
    v2 = z2_mul((2, 0), (2, 0))
    chi_u2 = u2[0] - u2[1]
    chi_v2 = v2[0] - v2[1]
    if not ((0 - 1) == -1 and (1 - 2) < (1 - 0) and (0 - 3) < (2 - 0) and chi_v2 < chi_u2):
        obs3_signed_ok = False

    avg_mm = [Fraction(int_pow(4, k) + int_pow(7, k), 2) for k in range(1, 5)]
    avg_s6 = [Fraction(int_pow(6, k), 1) for k in range(1, 5)]
    avg_mm_sq = avg_mm[0] * avg_mm[0]
    obs4_flip_ok = (
        avg_mm_sq < avg_mm[1]
        and avg_mm[0] < avg_s6[0]
        and avg_mm[1] < avg_s6[1]
        and avg_mm[2] < avg_s6[2]
        and avg_s6[3] < avg_mm[3]
    )

    obs5_ok = bool(
        unit_d1_blocked
        and boundary_tight_ok
        and case_frac["verified"]
        and case_fail["verified"]
    )

    all_verified = bool(
        (not case_frac["primal_feasible"])
        and case_frac["verified"]
        and int(case_frac["D"]) >= 2
        and minimal_d2_q1_ok
        and case_fail["primal_feasible"]
        and case_fail["verified"]
        and (not case_m2_dom["primal_feasible"])
        and case_m2_dom["verified"]
        and case_m2_dom["D"] == 1
        and case_m2_dom["q"] == [3, 5]
        and case_m2_sep["primal_feasible"]
        and case_m2_sep["verified"]
        and unit_d1_blocked
        and boundary_tight_ok
        and strassen_matches == 64
        and naive_matches == 64
        and bilinear_tests_passed == 16
        and all_pow_strict
        and kron_all_ok
        and obs1_cat_all
        and obs1_odd_all_fail
        and obs2_zero_cat_collapse
        and obs3_signed_ok
        and obs4_flip_ok
    )

    return {
        "all_verified": all_verified,
        "farkas_conic": {
            "boundary_witness": {
                "gap": bw_xf - bw_yf,
                "tight_ok": boundary_tight_ok,
                "u0_val": bw_u0,
                "v0_val": bw_v0,
                "w": [2, 0, 0, 3],
                "x_val": bw_xf,
                "y_val": bw_yf,
            },
            "case_m1_fail": case_fail,
            "case_m1_frac": case_frac,
            "case_m2_dom": case_m2_dom,
            "case_m2_sep": case_m2_sep,
            "minimal_d2_q1_ok": minimal_d2_q1_ok,
            "unit_d1_blocked": unit_d1_blocked,
        },
        "mm222_benchmark": {
            "all_pow_strict": all_pow_strict,
            "bilinear_tests_passed": bilinear_tests_passed,
            "naive_rank": 8,
            "naive_tensor_matches": naive_matches,
            "pow7": pow7,
            "pow8": pow8,
            "pow_gap": pow_gap,
            "strassen_rank": 7,
            "strassen_tensor_matches": strassen_matches,
        },
        "obstructions": {
            "obs1_z2_catalytic_all": obs1_cat_all,
            "obs1_z2_odd_all_fail": obs1_odd_all_fail,
            "obs2_zero_catalyst_collapse": obs2_zero_cat_collapse,
            "obs3_chi_u2": chi_u2,
            "obs3_chi_v2": chi_v2,
            "obs3_signed_hom_ok": obs3_signed_ok,
            "obs4_avg_mm2": frac_str(avg_mm[1]),
            "obs4_avg_mm_k4": frac_str(avg_mm[3]),
            "obs4_avg_mm_sq": frac_str(avg_mm_sq),
            "obs4_avg_s6_k4": frac_str(avg_s6[3]),
            "obs4_non_submult_flip_ok": obs4_flip_ok,
            "obs5_scaling_and_boundary_ok": obs5_ok,
        },
        "schema_version": SCHEMA_VERSION,
        "sum_or_gap_braid": {
            "derange3_max_valid_rect_area": max_rect_area,
            "kron_all_ok": kron_all_ok,
            "kron_ranks": kron_ranks,
            "kron_weights": kron_weights,
        },
    }


def canonical_json_bytes(payload: Dict[str, object]) -> bytes:
    return (json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def check_c11_parity(study_dir: pathlib.Path, py_bytes: bytes) -> Tuple[str, str, str]:
    c_src = study_dir.joinpath("src", "strassen_pos_cert.c")
    if not c_src.is_file():
        fail(f"missing C11 source: {c_src}")

    py_sha = hashlib.sha256(py_bytes).hexdigest()
    with tempfile.TemporaryDirectory(prefix="strassen_c11_") as td:
        td_path = pathlib.Path(td)
        bin_o3 = td_path.joinpath("cert_o3")
        bin_asan = td_path.joinpath("cert_asan")

        subprocess.run(
            ["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror", "-pedantic", str(c_src), "-o", str(bin_o3)],
            check=True,
            capture_output=True,
        )
        subprocess.run(
            [
                "cc", "-std=c11", "-O1", "-g",
                "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                "-Wall", "-Wextra", "-Werror", "-pedantic",
                str(c_src), "-o", str(bin_asan),
            ],
            check=True,
            capture_output=True,
        )

        res_o3 = subprocess.run([str(bin_o3)], check=True, capture_output=True)
        res_asan = subprocess.run([str(bin_asan)], check=True, capture_output=True)

        if res_o3.stderr:
            fail(f"C11 -O3 produced stderr: {res_o3.stderr.decode('utf-8', 'replace')}")
        if res_asan.stderr:
            fail(f"C11 ASan/UBSan produced stderr: {res_asan.stderr.decode('utf-8', 'replace')}")

        o3_sha = hashlib.sha256(res_o3.stdout).hexdigest()
        asan_sha = hashlib.sha256(res_asan.stdout).hexdigest()

        if res_o3.stdout != py_bytes:
            fail(f"C11 -O3 byte mismatch vs Python (c11={o3_sha}, py={py_sha})")
        if res_asan.stdout != py_bytes:
            fail(f"C11 ASan/UBSan byte mismatch vs Python (asan={asan_sha}, py={py_sha})")

    return (py_sha, o3_sha, asan_sha)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Exact rational/integer verifier for Strassen Positivstellensatz converse."
    )
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON certificate to stdout.")
    parser.add_argument("--check", action="store_true", help="Verify certificate and exit 0 on pass.")
    parser.add_argument("--check-c11-parity", action="store_true", help="Compile and verify exact C11 O3 & ASan/UBSan byte parity.")
    parser.add_argument("--verbose", action="store_true", help="Print verification digest summary.")
    args = parser.parse_args(argv)

    payload = build_certificate()
    raw = canonical_json_bytes(payload)
    sha = hashlib.sha256(raw).hexdigest()

    if not payload.get("all_verified"):
        sys.stderr.write("ERROR: certificate failed internal verification\n")
        return 1

    if args.json:
        sys.stdout.buffer.write(raw)
        return 0

    if args.check_c11_parity:
        study_dir = pathlib.Path(__file__).resolve().parent
        py_sha, o3_sha, asan_sha = check_c11_parity(study_dir, raw)
        if args.verbose:
            print(f"PARITY_OK sha256={py_sha} (py={py_sha}, c11_o3={o3_sha}, c11_asan={asan_sha})")
        return 0

    if args.check or args.verbose or not (args.json or args.check_c11_parity):
        if args.verbose:
            print(f"VERIFY_OK sha256={sha}")
        return 0

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
