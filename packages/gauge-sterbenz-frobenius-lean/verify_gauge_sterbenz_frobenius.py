#!/usr/bin/env python3
"""Exact Z/Q cross-oracle for GaugeSterbenzFrobenius (Pure-Init Lean 4.36.0).

Strictly stdlib-only, zero floats, zero bare asserts. Independently verifies
every concrete witness and finite exhaustion theorem formalized in
`GaugeSterbenzFrobenius/*.lean`:
  1. Key-bias gauge invariance in softmax & hybrid exponential-linear attention
     (plus naive-centering error 5376/8023 and SO(2) rotary dot -394/125).
  2. Walsh-Hadamard Q_4 = (1/2) H_4 heteroscedastic commutator and exact
     Pythagorean variance migration (27651/4) plus O(2) Cayley witness.
  3. Exact nearest-even bfloat16 (p = 8) Sterbenz subtraction (16,384 pairs on
     [1, 2) + adjacent-binade pairs) and pre-subtraction half-ULP wipeout
     (1/256 even-LSB wipeout, 2x odd-LSB overshoot, 1/512 weight-sum defect).
  4. Mixed zero-pass group-relative advantage inversion (+7/16 witness,
     254/256 inverted binary groups) and asymmetric-clip sign preservation
     (0/6,561 ternary violations).
  5. Prime-modulus Frobenius forward-difference annihilation, Hasse-Schmidt
     hyperderivative divisibility, F_2[x] iterated Frobenius, and char-0
     carry obstructions.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def bf16_round_exact(x: Fraction) -> Fraction:
    """Exact IEEE nearest-even bfloat16 rounding (p = 8, 7 fraction bits) in Q."""
    if x == 0:
        return Fraction(0)
    neg = x < 0
    ax = -x if neg else x
    e = ax.numerator.bit_length() - ax.denominator.bit_length()
    pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    while ax < pow2_e:
        e -= 1
        pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    while ax >= pow2_e * 2:
        e += 1
        pow2_e = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << (-e))
    shift = e - 7
    ulp = Fraction(1 << shift) if shift >= 0 else Fraction(1, 1 << (-shift))
    scaled = ax / ulp
    q = scaled.numerator // scaled.denominator
    rem = scaled - q
    half = Fraction(1, 2)
    if rem > half:
        m = q + 1
    elif rem < half:
        m = q
    else:
        m = q if (q % 2 == 0) else (q + 1)
    res = m * ulp
    return -res if neg else res


def verify_thm1_key_bias_gauge() -> dict:
    """Theorem 1: Pure softmax cancellation, hybrid gauge iff, 5376/8023, RoPE, anchor."""
    c_bias = Fraction(5, 2)
    e_tilde = [Fraction(2, 3), Fraction(4, 5), Fraction(1, 2)]
    f_decay = [Fraction(1, 2), Fraction(3, 4), Fraction(1)]
    v_exp = [Fraction(3), Fraction(-1), Fraction(2)]

    z_tilde = sum(e_tilde[j] * f_decay[j] for j in range(3))
    n_tilde = sum(e_tilde[j] * f_decay[j] * v_exp[j] for j in range(3))
    o_tilde = n_tilde / z_tilde

    z_true = sum(c_bias * e_tilde[j] * f_decay[j] for j in range(3))
    n_true = sum(c_bias * e_tilde[j] * f_decay[j] * v_exp[j] for j in range(3))
    o_true = n_true / z_true
    check(o_true == o_tilde == Fraction(42, 43), "Pure softmax cancellation mismatch")

    z_lin, o_lin = Fraction(7, 3), Fraction(-2)
    o_ark_true = (z_lin * o_lin + z_true * o_true) / (z_lin + z_true)
    o_ark_gauge = (z_lin * o_lin + (c_bias * z_tilde) * o_tilde) / (z_lin + c_bias * z_tilde)
    check(o_ark_gauge == o_ark_true, "Gauge-corrected hybrid output mismatch")

    o_ark_naive = (z_lin * o_lin + z_tilde * o_tilde) / (z_lin + z_tilde)
    closed_err = (
        (c_bias - 1) * z_lin * z_tilde * (o_tilde - o_lin)
        / ((z_lin + c_bias * z_tilde) * (z_lin + z_tilde))
    )
    naive_err = o_ark_true - o_ark_naive
    check(naive_err == closed_err == Fraction(5376, 8023), f"Naive error mismatch: {naive_err}")

    # Associativity of positive-mass convex barycenter merge
    def merge(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        zt = a[1] + b[1]
        return ((a[1] * a[0] + b[1] * b[0]) / zt, zt)

    b1 = (Fraction(3, 7), Fraction(5, 2))
    b2 = (Fraction(-4, 5), Fraction(7, 3))
    b3 = (Fraction(11, 4), Fraction(2, 9))
    lhs = merge(merge(b1, b2), b3)
    rhs = merge(b1, merge(b2, b3))
    check(lhs == rhs == (Fraction(-116, 3185), Fraction(91, 18)), f"Merge assoc mismatch: {lhs}")

    # SO(2) rotary rotation inside positive-kernel linear branch
    x, y = Fraction(4), Fraction(1)
    for _ in range(3):
        x, y = (Fraction(3, 5) * x - Fraction(4, 5) * y, Fraction(4, 5) * x + Fraction(3, 5) * y)
    dot_rot3 = Fraction(1) * x + Fraction(2) * y
    check(dot_rot3 == Fraction(-394, 125) and dot_rot3 < 0, f"RoPE dot mismatch: {dot_rot3}")

    # Anchor-centered convexity witness
    v0, v1, v2 = Fraction(2), Fraction(1), Fraction(5)
    w1, w2 = Fraction(1, 2), Fraction(1, 4)
    anchored = v0 + w1 * (v1 - v0) + w2 * (v2 - v0)
    direct = w1 * v1 + w2 * v2
    check(anchored == Fraction(9, 4) and direct == Fraction(7, 4), "Anchor witness mismatch")
    check(anchored - direct == Fraction(1, 2), "Anchor difference mismatch")

    return {
        "theorem": "T1_KEY_BIAS_GAUGE",
        "status": "PASS",
        "pure_softmax_o_exp": frac_str(o_tilde),
        "gauge_corrected_error": "0",
        "naive_centering_error": frac_str(naive_err),
        "merge_assoc_value": frac_str(lhs[0]),
        "merge_assoc_mass": frac_str(lhs[1]),
        "rope_rot3_dot": frac_str(dot_rot3),
        "anchor_vs_direct": [frac_str(anchored), frac_str(direct)],
    }


def verify_thm2_heteroscedastic_commutator() -> dict:
    """Theorem 2: Q_4 = (1/2) H_4 orthogonality, Pythagorean variance migration, Cayley O(2)."""
    q4 = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
    ]
    for i in range(4):
        for j in range(4):
            dot = sum(q4[i][k] * q4[j][k] for k in range(4))
            check(dot == (1 if i == j else 0), f"Q4 orthogonality failed at ({i},{j})")

    def check_diag(d_vals: list[Fraction]) -> tuple[Fraction, Fraction]:
        qdq = [
            [sum(q4[i][k] * d_vals[k] * q4[j][k] for k in range(4)) for j in range(4)]
            for i in range(4)
        ]
        d_bar = sum(d_vals) / 4
        for i in range(4):
            check(qdq[i][i] == d_bar, "Diagonal equalization failed")
        off_sq = sum(qdq[i][j] * qdq[i][j] for i in range(4) for j in range(4) if i != j)
        spread = sum((d - d_bar) * (d - d_bar) for d in d_vals)
        check(off_sq == spread, f"Pythagorean migration failed: {off_sq} != {spread}")
        iso = len(set(d_vals)) == 1
        check((off_sq == 0) == iso, "Isotropic iff zero offdiag failed")
        return d_bar, off_sq

    d_bar_w, off_sq_w = check_diag([Fraction(100), Fraction(10), Fraction(2), Fraction(1)])
    check(d_bar_w == Fraction(113, 4), f"Unexpected d_bar: {d_bar_w}")
    check(off_sq_w == Fraction(27651, 4), f"Unexpected offdiag norm sq: {off_sq_w}")

    # Cross-check isotropic scalar variance & 24 varied heteroscedastic diagonals
    check_diag([Fraction(7), Fraction(7), Fraction(7), Fraction(7)])
    checked_diags = 2
    for a in (-3, 0, 5):
        for b in (-2, 4):
            for c in (1, 9):
                for d in (0, 6):
                    check_diag([Fraction(a), Fraction(b), Fraction(c), Fraction(d)])
                    checked_diags += 1

    # O(2) Cayley retraction and parallel transport witness
    z = (Fraction(1), Fraction(0))
    v = (Fraction(0), Fraction(1))
    m_vec = (Fraction(0), Fraction(1))
    eta = Fraction(1, 2)
    tau2 = eta * eta * (v[0] * v[0] + v[1] * v[1]) / 4
    c1, c2 = (1 - tau2) / (1 + tau2), eta / (1 + tau2)
    z_new = (c1 * z[0] - c2 * v[0], c1 * z[1] - c2 * v[1])
    t_coeff = (eta * (m_vec[0] * v[0] + m_vec[1] * v[1])) / (1 + tau2)
    m_new = (m_vec[0] + t_coeff * (z[0] - (eta / 2) * v[0]),
             m_vec[1] + t_coeff * (z[1] - (eta / 2) * v[1]))
    check(z_new == (Fraction(15, 17), Fraction(-8, 17)), "Cayley z' mismatch")
    check(m_new == (Fraction(8, 17), Fraction(15, 17)), "Cayley m' mismatch")
    check(z_new[0] * z_new[0] + z_new[1] * z_new[1] == 1, "Cayley norm mismatch")
    check(m_new[0] * m_new[0] + m_new[1] * m_new[1] == 1, "Transport norm mismatch")
    check(z_new[0] * m_new[0] + z_new[1] * m_new[1] == 0, "Transport orthogonality mismatch")

    return {
        "theorem": "T2_HETEROSCEDASTIC_COMMUTATOR",
        "status": "PASS",
        "witness_d_bar": frac_str(d_bar_w),
        "witness_offdiag_frob_sq": frac_str(off_sq_w),
        "diagonals_checked": checked_diags,
        "cayley_z_new": [frac_str(z_new[0]), frac_str(z_new[1])],
        "cayley_m_new": [frac_str(m_new[0]), frac_str(m_new[1])],
    }


def verify_thm3_bf16_sterbenz() -> dict:
    """Theorem 3: bfloat16 Sterbenz exactness (16,384 + cross-binade) & pre-rounding wipeout."""
    grid1 = [Fraction(128 + i, 128) for i in range(128)]
    grid2 = [Fraction(128 + i, 64) for i in range(128)]
    same_binade = 0
    for u in grid1:
        for v in grid1:
            diff = u - v
            check(bf16_round_exact(diff) == diff, f"Same-binade Sterbenz failed: {u} - {v}")
            same_binade += 1
    check(same_binade == 16384, "Expected 16384 same-binade Sterbenz checks")

    cross_binade = 0
    for x in grid2:
        for y in grid1:
            if y <= 2 * x and x <= 2 * y:
                diff = x - y
                check(bf16_round_exact(diff) == diff, f"Cross-binade Sterbenz failed: {x} - {y}")
                cross_binade += 1
    check(cross_binade == 8256, f"Unexpected cross-binade pair count: {cross_binade}")

    # Pre-subtraction rounding wipeout at w = 1 (even LSB, half-ulp = 1/256)
    for delta in (Fraction(1, 10000), Fraction(1, 1000), Fraction(1, 256)):
        dw = bf16_round_exact(1 + delta) - bf16_round_exact(Fraction(1))
        check(dw == 0, f"Expected exact zero wipeout for delta={delta}, got {dw}")

    # Odd-LSB exact half-ULP tie 2x overshoot at w = 129/128
    w_odd = Fraction(129, 128)
    tie = Fraction(1, 256)
    dw_odd = bf16_round_exact(w_odd + tie) - bf16_round_exact(w_odd)
    check(dw_odd == Fraction(1, 128) and dw_odd == 2 * tie, f"Odd-LSB overshoot mismatch: {dw_odd}")

    # Weight-sum defect & anchor compensation
    w1_hat = bf16_round_exact(Fraction(1, 3))
    w2_hat = bf16_round_exact(Fraction(2, 3))
    check(w1_hat == Fraction(171, 512) and w2_hat == Fraction(171, 256), "bf16(1/3), bf16(2/3) mismatch")
    w_defect = (w1_hat + w2_hat) - 1
    v0 = Fraction(3, 2)
    raw_err = (w1_hat * v0 + w2_hat * v0) - v0
    anc_err = (v0 + w1_hat * (v0 - v0) + w2_hat * (v0 - v0)) - v0
    check(w_defect == Fraction(1, 512) and raw_err == Fraction(3, 1024) and anc_err == 0, "Anchor defect mismatch")

    return {
        "theorem": "T3_BF16_STERBENZ_AND_PREROUND",
        "status": "PASS",
        "sterbenz_same_binade_exact": same_binade,
        "sterbenz_cross_binade_exact": cross_binade,
        "even_lsb_wipeout_max_delta": "1/256",
        "odd_lsb_tie_overshoot": frac_str(dw_odd / tie),
        "weight_sum_defect": frac_str(w_defect),
        "raw_const_error": frac_str(raw_err),
        "anchored_const_error": "0",
    }


def verify_thm4_advantage_sign_preservation() -> dict:
    """Theorem 4: 0/8 mixed-failure inversion (+7/16, 254/256) & asymmetric-clip (0/6,561)."""
    w_grp = [Fraction(-1, 2)] * 7 + [Fraction(0)]
    w_mean = sum(w_grp) / 8
    w_adv = Fraction(0) - w_mean
    check(w_mean == Fraction(-7, 16) and w_adv == Fraction(7, 16), "0/8 witness mismatch")

    inverted = 0
    max_wrong = Fraction(0)
    for grp in itertools.product((Fraction(-1, 2), Fraction(0)), repeat=8):
        mu = sum(grp) / 8
        advs = [r - mu for r in grp]
        check(sum(advs) == 0, "Zero-sum conservation failed")
        if any(r == 0 and a > 0 for r, a in zip(grp, advs)):
            inverted += 1
            for r, a in zip(grp, advs):
                if r == 0 and a > max_wrong:
                    max_wrong = a
    check(inverted == 254 and max_wrong == Fraction(7, 16), f"Binary 0/8 mismatch: {inverted}, {max_wrong}")

    viols = 0
    for grp in itertools.product((Fraction(-1, 2), Fraction(0), Fraction(1)), repeat=8):
        mu = sum(grp) / 8
        mixed_lt1 = any(x < 1 for x in grp)
        for r in grp:
            a_safe = min(Fraction(0), r - mu) if r <= 0 else (r - mu)
            if r <= 0 and a_safe > 0:
                viols += 1
            if r == 1 and mixed_lt1 and a_safe <= 0:
                viols += 1
    check(viols == 0, f"Asymmetric clip violations: {viols}")

    return {
        "theorem": "T4_ADVANTAGE_SIGN_PRESERVATION",
        "status": "PASS",
        "witness_0_of_8_mean": frac_str(w_mean),
        "witness_0_of_8_wrong_adv": frac_str(w_adv),
        "binary_0_of_8_inverted": f"{inverted}/256",
        "ternary_6561_violations": f"{viols}/6561",
    }


def comb_int(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(min(k, n - k)):
        r = r * (n - i) // (i + 1)
    return r


def iter_diff(order: int, f, x: int) -> int:
    if order == 0:
        return f(x)
    return iter_diff(order - 1, f, x + 1) - iter_diff(order - 1, f, x)


def verify_thm5_frobenius_annihilation() -> dict:
    """Theorem 5: Frobenius forward-difference, Hasse-Schmidt, F_2[x], char-0 carry."""
    def cubic(n: int) -> int:
        return n * n * n + 2 * n + 5

    hs_checks = 0
    for p in (2, 3, 5, 7, 11):
        d_iter = iter_diff(p, cubic, 4)
        d_binom = sum(((-1) ** (p - k)) * comb_int(p, k) * cubic(4 + k) for k in range(p + 1))
        check(d_iter == d_binom, f"iterDiff != binomDiffSum at p={p}")
        diff_end = cubic(4 + p) - cubic(4)
        check((d_iter - diff_end) % p == 0, f"Frobenius annihilation failed at p={p}")
        if p == 2:
            check((d_iter - (cubic(6) + cubic(4))) % 2 == 0, "F_2 sum form failed")
        if p == 3:
            check(d_iter == 6 and diff_end == 285 and d_iter != diff_end, "p=3 char-0 witness mismatch")
        if p >= 3:
            check(d_iter != diff_end, f"Expected char-0 mismatch at p={p}")
        for j in (1, 2, 3):
            for m in range(1, p):
                c_val = comb_int(p * j, m)
                check(c_val % p == 0 and c_val > 0, f"Hasse-Schmidt failed p={p},j={j},m={m}")
                hs_checks += 1

    f2_checks = 0
    for r in range(1, 6):
        deg = 1 << r
        for k in range(1, deg):
            check(comb_int(deg, k) % 2 == 0, f"F_2 Frobenius failed r={r},k={k}")
            f2_checks += 1

    check(hs_checks + f2_checks == 126, f"Expected 126 Frobenius/HS checks, got {hs_checks + f2_checks}")

    return {
        "theorem": "T5_FROBENIUS_HASSE_SCHMIDT",
        "status": "PASS",
        "primes_checked": [2, 3, 5, 7, 11],
        "p3_char0_delta3": 6,
        "p3_char0_endpoint_diff": 285,
        "hasse_schmidt_checks": hs_checks,
        "f2_iterated_checks": f2_checks,
    }


def ast_purity_check(path: Path) -> dict:
    src = path.read_text("utf-8")
    tree = ast.parse(src, filename=str(path))
    float_consts = 0
    float_calls = 0
    bare_asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Assert):
            bare_asserts += 1
    check(float_consts == 0, f"Float constants found: {float_consts}")
    check(float_calls == 0, f"float() calls found: {float_calls}")
    check(bare_asserts == 0, f"Bare asserts found: {bare_asserts}")
    return {"float_constants": 0, "float_calls": 0, "bare_asserts": 0}


def build_report() -> dict:
    purity = ast_purity_check(Path(__file__))
    theorems = [
        verify_thm1_key_bias_gauge(),
        verify_thm2_heteroscedastic_commutator(),
        verify_thm3_bf16_sterbenz(),
        verify_thm4_advantage_sign_preservation(),
        verify_thm5_frobenius_annihilation(),
    ]
    return {
        "schema": "math0.gauge_sterbenz_frobenius_oracle.v1",
        "ast_purity": purity,
        "theorems_total": len(theorems),
        "theorems_passed": sum(1 for t in theorems if t["status"] == "PASS"),
        "theorems": theorems,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact Z/Q cross-oracle for GaugeSterbenzFrobenius")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON report to stdout")
    args = parser.parse_args(argv)
    report = build_report()
    raw = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.json:
        sys.stdout.write(raw)
    else:
        sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
        sys.stdout.write(
            f"ALL_PASS theorems={report['theorems_passed']}/{report['theorems_total']} SHA256={sha}\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
