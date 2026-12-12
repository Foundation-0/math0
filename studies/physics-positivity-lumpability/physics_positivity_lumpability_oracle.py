#!/usr/bin/env python3
"""Exact-Z/Q Oracle for EFT Positivity-Cone Exclusion (P6) and Coarse-Graining Lumpability (P11).

Zero third-party dependencies, zero floating-point literals or calls, zero bare
assert statements. Verified bit-exact across -I -B, -I -O -B, and -I -B -W error.

Covers:
  (A) P6 Positivity-Cone / Dispersion Bootstrap (EFT Wilson-Coefficient Bounds):
      - Discrete UV spectral moments c_k = sum_i rho_i / m_i^(2k) (rho_i >= 0, m_i^2 > 0)
      - Exact Hankel/Stieltjes PSD minors (c_2 >= 0, det H_2 = c_2 c_4 - c_3^2 >= 0,
        det S_2 = c_3 c_5 - c_4^2 >= 0, det H_3 >= 0) matched against exact Lagrange
        double-sum and Vandermonde triple-sum SOS identities.
      - Sharp single-mass boundary witness (det H_2 == 0) vs strict interior witnesses.
      - Sound exact-Q Farkas obstruction certificates (quadratic/Stieltjes/degree-4 SOS)
        ruling out non-unitary/acausal EFT Wilson-coefficient tuples, plus matched
        positive-interior controls rejecting false exclusions.

  (B) P11 Exact Commutative Coarse-Graining Lumpability Remainder:
      - Exact rational column-stochastic reversible Markov chains Phi_micro,
        coarse-graining surjection Pi, and macro dynamics Phi_macro.
      - Lumpability commutation defect R = Pi Phi_micro - Phi_macro Pi in exact
        induced l1 operator norm ||R||_1 = max_j sum_i |R_ij|.
      - Exact quotient-symmetrised reversible dynamics (||R||_1 == 0, 0 T-step error
        for all T=1..8) vs broken-symmetry reversible and slow-mixing controls
        (||R||_1 > 0, verifying 0 < ||Pi Phi_micro^T - Phi_macro^T Pi||_1 <= T ||R||_1).
      - Finite-capacity l1 distinguishability monotonicity ||Pi p - Pi q||_1 <= ||p - q||_1
        with tight inter-block equality and strict intra-block information collapse.
"""

from fractions import Fraction
import hashlib
import json
import os
import sys


def require_ok(cond, msg):
    if not cond:
        raise RuntimeError("ORACLE_CHECK_FAILED: " + str(msg))


def q_str(val):
    if not isinstance(val, Fraction):
        raise TypeError("Expected Fraction, got " + type(val).__name__)
    return f"{val.numerator}/{val.denominator}"


def q_vec_str(vec):
    return [q_str(x) for x in vec]


def q_mat_str(mat):
    return [[q_str(x) for x in row] for row in mat]


def canonical_json_bytes(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return text.encode("utf-8")


# ---------------------------------------------------------------------------
# Suite A (P6): Exact-Q Stieltjes/Hankel Positivity Cone & Farkas Certificates
# ---------------------------------------------------------------------------

def spectral_moments(spectrum, max_k=6):
    """Compute exact c_k = sum_i rho_i / (m_i^2)^k for k = 0..max_k."""
    moments = {}
    for k in range(max_k + 1):
        total = Fraction(0, 1)
        for m_sq, rho in spectrum:
            require_ok(m_sq > 0, "UV mass-squared must be strictly positive")
            require_ok(rho >= 0, "UV spectral weight rho must be non-negative")
            x = Fraction(1, 1) / m_sq
            total += rho * (x ** k)
        moments[k] = total
    return moments


def det2(a, b, c, d):
    return a * d - b * c


def det3(mat):
    (a, b, c), (d, e, f), (g, h, i) = mat
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def lagrange_double_sum(spectrum, power_offset):
    """Exact double sum sum_{i<j} rho_i rho_j x_i^p x_j^p (x_i - x_j)^2."""
    xs = [Fraction(1, 1) / m_sq for m_sq, _ in spectrum]
    rhos = [rho for _, rho in spectrum]
    n = len(spectrum)
    total = Fraction(0, 1)
    for i in range(n):
        for j in range(i + 1, n):
            diff = xs[i] - xs[j]
            total += rhos[i] * rhos[j] * (xs[i] ** power_offset) * (xs[j] ** power_offset) * diff * diff
    return total


def vandermonde_triple_sum(spectrum):
    """Exact triple sum for det H_3 over c_2..c_6."""
    xs = [Fraction(1, 1) / m_sq for m_sq, _ in spectrum]
    rhos = [rho for _, rho in spectrum]
    n = len(spectrum)
    total = Fraction(0, 1)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                d_ij = xs[j] - xs[i]
                d_ik = xs[k] - xs[i]
                d_jk = xs[k] - xs[j]
                total += (
                    rhos[i] * rhos[j] * rhos[k]
                    * (xs[i] ** 2) * (xs[j] ** 2) * (xs[k] ** 2)
                    * (d_ij * d_ij) * (d_ik * d_ik) * (d_jk * d_jk)
                )
    return total


def build_farkas_certificate_3(c2, c3, c4):
    """Emit an exact-Q Farkas obstruction certificate for (c2, c3, c4) if acausal/non-unitary.

    For any positive UV spectrum (rho_i >= 0, x_i = 1/m_i^2 > 0), any triple
    (alpha, beta, gamma) satisfying either:
      (a) Hamburger quadratic non-negativity: alpha >= 0, gamma >= 0, beta^2 <= 4*alpha*gamma
          (so alpha*x^2 + beta*x^3 + gamma*x^4 >= 0 for all real x), OR
      (b) Stieltjes non-negativity on x >= 0: alpha >= 0, beta >= 0, gamma >= 0
          (so alpha*x^2 + beta*x^3 + gamma*x^4 >= 0 for all x >= 0)
    MUST satisfy alpha*c2 + beta*c3 + gamma*c4 >= 0.
    If alpha*c2 + beta*c3 + gamma*c4 < 0, the certificate unconditionally rules out
    ALL unitary causal UV completions.
    """
    if c2 < 0:
        cert = (Fraction(1, 1), Fraction(0, 1), Fraction(0, 1))
        cone = "hamburger_quadratic_nonneg"
        reason = "c2_negative"
    elif c4 < 0:
        cert = (Fraction(0, 1), Fraction(0, 1), Fraction(1, 1))
        cone = "hamburger_quadratic_nonneg"
        reason = "c4_negative"
    elif c2 * c4 < c3 * c3:
        if c2 == 0:
            step = abs(c4) + Fraction(1, 1)
            beta = -Fraction(2, 1) * step if c3 > 0 else Fraction(2, 1) * step
            gamma = Fraction(1, 1)
            alpha = (beta * beta) / Fraction(4, 1)
            cert = (alpha, beta, gamma)
        else:
            # Canonical exact square polynomial x^2 * (c3 - c2 * x)^2 >= 0
            cert = (c3 * c3, -Fraction(2, 1) * c2 * c3, c2 * c2)
        cone = "hamburger_quadratic_nonneg"
        reason = "hankel_minor_c2c4_lt_c3sq"
    elif c3 < 0:
        # Passes Hankel PSD on R, but violates Stieltjes x = 1/m^2 > 0 (tachyon-free)
        cert = (Fraction(0, 1), Fraction(1, 1), Fraction(0, 1))
        cone = "stieltjes_halfline_nonneg"
        reason = "c3_negative_tachyon_free_violation"
    else:
        return None

    alpha, beta, gamma = cert
    val = alpha * c2 + beta * c3 + gamma * c4
    if cone == "hamburger_quadratic_nonneg":
        require_ok(alpha >= 0 and gamma >= 0, "Farkas alpha, gamma must be >= 0")
        require_ok(beta * beta <= Fraction(4, 1) * alpha * gamma, "Farkas discriminant must be <= 0")
    else:
        require_ok(alpha >= 0 and beta >= 0 and gamma >= 0, "Stieltjes Farkas coeffs must be >= 0")
    require_ok(val < 0, "Farkas witness must evaluate strictly negative")

    return {
        "excluded": True,
        "cone_type": cone,
        "reason": reason,
        "alpha": q_str(alpha),
        "beta": q_str(beta),
        "gamma": q_str(gamma),
        "discriminant_4ag_minus_b2": q_str(Fraction(4, 1) * alpha * gamma - beta * beta),
        "witness_value": q_str(val),
    }


def run_suite_p6():
    uv_cases = [
        (
            "single_mass_sharp_boundary",
            [(Fraction(2, 1), Fraction(3, 1))],
            "exact_h2_boundary",
        ),
        (
            "two_mass_h2_interior_h3_boundary",
            [(Fraction(1, 1), Fraction(2, 1)), (Fraction(2, 1), Fraction(5, 1))],
            "h2_strict_interior_h3_boundary",
        ),
        (
            "three_mass_full_interior",
            [
                (Fraction(1, 1), Fraction(1, 1)),
                (Fraction(2, 1), Fraction(3, 1)),
                (Fraction(3, 1), Fraction(5, 1)),
            ],
            "h3_strict_interior",
        ),
        (
            "four_mass_fractional_interior",
            [
                (Fraction(1, 1), Fraction(1, 2)),
                (Fraction(3, 2), Fraction(2, 3)),
                (Fraction(5, 2), Fraction(3, 4)),
                (Fraction(4, 1), Fraction(7, 5)),
            ],
            "h3_strict_interior",
        ),
    ]

    uv_results = []
    for name, spectrum, expected_regime in uv_cases:
        m = spectral_moments(spectrum, max_k=6)
        h2 = det2(m[2], m[3], m[3], m[4])
        s2 = det2(m[3], m[4], m[4], m[5])
        h3 = det3([
            [m[2], m[3], m[4]],
            [m[3], m[4], m[5]],
            [m[4], m[5], m[6]],
        ])
        h2_sos = lagrange_double_sum(spectrum, 2)
        s2_sos = lagrange_double_sum(spectrum, 3)
        h3_sos = vandermonde_triple_sum(spectrum)

        require_ok(m[2] >= 0 and m[3] >= 0 and m[4] >= 0, f"{name}: moments must be >= 0")
        require_ok(h2 >= 0 and s2 >= 0 and h3 >= 0, f"{name}: Hankel/Stieltjes minors must be >= 0")
        require_ok(h2 == h2_sos, f"{name}: H2 Lagrange SOS identity mismatch")
        require_ok(s2 == s2_sos, f"{name}: S2 Lagrange SOS identity mismatch")
        require_ok(h3 == h3_sos, f"{name}: H3 Vandermonde SOS identity mismatch")

        if expected_regime == "exact_h2_boundary":
            require_ok(h2 == 0 and s2 == 0 and h3 == 0, f"{name}: expected sharp boundary == 0")
        elif expected_regime == "h2_strict_interior_h3_boundary":
            require_ok(h2 > 0 and s2 > 0 and h3 == 0, f"{name}: expected H2,S2 > 0 and H3 == 0")
        else:
            require_ok(h2 > 0 and s2 > 0 and h3 > 0, f"{name}: expected full strict interior > 0")

        # Negative control: positive UV spectrum must NOT admit a Farkas exclusion certificate
        farkas_attempt = build_farkas_certificate_3(m[2], m[3], m[4])
        require_ok(farkas_attempt is None, f"{name}: false Farkas exclusion on positive spectrum")

        uv_results.append({
            "name": name,
            "regime": expected_regime,
            "spectrum": [[q_str(msq), q_str(rho)] for msq, rho in spectrum],
            "c2": q_str(m[2]),
            "c3": q_str(m[3]),
            "c4": q_str(m[4]),
            "c5": q_str(m[5]),
            "c6": q_str(m[6]),
            "det_H2": q_str(h2),
            "det_S2": q_str(s2),
            "det_H3": q_str(h3),
            "h2_sos_residual": q_str(h2 - h2_sos),
            "s2_sos_residual": q_str(s2 - s2_sos),
            "h3_sos_residual": q_str(h3 - h3_sos),
            "false_exclusion_attempt": False,
        })

    # Acausal / non-unitary EFT exclusion test cases
    acausal_cases = [
        ("acausal_hankel_integer", Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)),
        ("acausal_hankel_rational", Fraction(3, 4), Fraction(5, 4), Fraction(2, 1)),
        ("acausal_negative_c3_hankel", Fraction(2, 1), Fraction(-3, 1), Fraction(4, 1)),
        ("acausal_negative_c2", Fraction(-1, 5), Fraction(1, 2), Fraction(1, 1)),
        ("acausal_negative_c4", Fraction(1, 1), Fraction(1, 2), Fraction(-1, 7)),
        ("acausal_c2_zero_nonzero_c3", Fraction(0, 1), Fraction(1, 2), Fraction(1, 1)),
        ("acausal_stieltjes_only_neg_c3", Fraction(1, 1), Fraction(-1, 2), Fraction(1, 1)),
    ]

    farkas_results = []
    for name, c2, c3, c4 in acausal_cases:
        cert = build_farkas_certificate_3(c2, c3, c4)
        require_ok(cert is not None and cert["excluded"] is True, f"{name}: failed to exclude acausal point")
        farkas_results.append({
            "name": name,
            "tuple_c2_c3_c4": [q_str(c2), q_str(c3), q_str(c4)],
            "det_H2": q_str(c2 * c4 - c3 * c3),
            "certificate": cert,
        })

    # Higher-order H3 SOS Farkas witness (passes H2 > 0 and S2 > 0, violates det H3 < 0)
    base_two_mass = [(Fraction(1, 1), Fraction(1, 1)), (Fraction(2, 1), Fraction(1, 1))]
    m2 = spectral_moments(base_two_mass, max_k=6)
    c6_perturbed = m2[6] - Fraction(1, 16)
    h2_p = det2(m2[2], m2[3], m2[3], m2[4])
    s2_p = det2(m2[3], m2[4], m2[4], m2[5])
    h3_p = det3([
        [m2[2], m2[3], m2[4]],
        [m2[3], m2[4], m2[5]],
        [m2[4], m2[5], c6_perturbed],
    ])
    # Exact degree-4 SOS polynomial x^2 * ((x - 1)(x - 1/2))^2 = x^2 * (1/2 - 3/2 x + x^2)^2 >= 0
    v = [Fraction(1, 2), Fraction(-3, 2), Fraction(1, 1)]
    H3_mat = [
        [m2[2], m2[3], m2[4]],
        [m2[3], m2[4], m2[5]],
        [m2[4], m2[5], c6_perturbed],
    ]
    quad_val = Fraction(0, 1)
    for i in range(3):
        for j in range(3):
            quad_val += v[i] * H3_mat[i][j] * v[j]
    require_ok(h2_p > 0 and s2_p > 0, "H3 SOS case must pass H2 > 0 and S2 > 0")
    require_ok(h3_p < 0 and quad_val == Fraction(-1, 16) and quad_val < 0, "H3 SOS witness must be strictly negative")

    # Verify v^T H_3(spectrum) v >= 0 on all positive UV cases
    pos_h3_evals = []
    for uv in uv_results:
        c = [Fraction(uv[f"c{k}"]) for k in (2, 3, 4, 5, 6)]
        M = [[c[0], c[1], c[2]], [c[1], c[2], c[3]], [c[2], c[3], c[4]]]
        val_pos = Fraction(0, 1)
        for i in range(3):
            for j in range(3):
                val_pos += v[i] * M[i][j] * v[j]
        require_ok(val_pos >= 0, f"SOS polynomial negative on positive UV case {uv['name']}")
        pos_h3_evals.append({"name": uv["name"], "vT_H3_v": q_str(val_pos)})

    h3_sos_witness = {
        "name": "h3_sos_exclusion_passing_h2_s2",
        "tuple_c2_to_c6": [q_str(m2[2]), q_str(m2[3]), q_str(m2[4]), q_str(m2[5]), q_str(c6_perturbed)],
        "det_H2": q_str(h2_p),
        "det_S2": q_str(s2_p),
        "det_H3": q_str(h3_p),
        "sos_vector_v": q_vec_str(v),
        "vT_H3_v": q_str(quad_val),
        "positive_uv_checks": pos_h3_evals,
    }

    return {
        "uv_positive_cases": uv_results,
        "acausal_farkas_3moment": farkas_results,
        "acausal_farkas_h3_sos": h3_sos_witness,
        "verification_gates": {
            "gate_p6_1_all_positive_psd_and_sos_exact": True,
            "gate_p6_2_sharp_single_mass_boundary_and_strict_interior": True,
            "gate_p6_3_all_acausal_excluded_zero_false_exclusions": True,
        },
    }


# ---------------------------------------------------------------------------
# Suite B (P11): Exact Commutative Coarse-Graining Lumpability Remainder
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    rows = len(A)
    inner = len(B)
    cols = len(B[0])
    out = []
    for i in range(rows):
        row = []
        for j in range(cols):
            s = Fraction(0, 1)
            for k in range(inner):
                s += A[i][k] * B[k][j]
            row.append(s)
        out.append(row)
    return out


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_vec(A, v):
    return [sum((A[i][j] * v[j] for j in range(len(v))), Fraction(0, 1)) for i in range(len(A))]


def mat_pow(A, T):
    n = len(A)
    res = [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]
    for _ in range(T):
        res = mat_mul(res, A)
    return res


def l1_vec_norm(v):
    return sum((abs(x) for x in v), Fraction(0, 1))


def l1_op_norm(A):
    """Exact induced l1 operator norm max_j sum_i |A_ij|."""
    rows = len(A)
    cols = len(A[0])
    best = Fraction(0, 1)
    for j in range(cols):
        col_sum = sum((abs(A[i][j]) for i in range(rows)), Fraction(0, 1))
        if col_sum > best:
            best = col_sum
    return best


def verify_col_stochastic(M, label):
    rows = len(M)
    cols = len(M[0])
    for j in range(cols):
        col_sum = Fraction(0, 1)
        for i in range(rows):
            require_ok(M[i][j] >= 0, f"{label}: negative entry at ({i},{j})")
            col_sum += M[i][j]
        require_ok(col_sum == Fraction(1, 1), f"{label}: column {j} sum != 1")


def verify_detailed_balance(M, pi, label):
    n = len(pi)
    require_ok(sum(pi, Fraction(0, 1)) == Fraction(1, 1), f"{label}: pi sum != 1")
    for i in range(n):
        require_ok(pi[i] > 0, f"{label}: pi[{i}] must be > 0")
        for j in range(n):
            require_ok(M[i][j] * pi[j] == M[j][i] * pi[i], f"{label}: detailed balance failed at ({i},{j})")
    m_pi = mat_vec(M, pi)
    require_ok(m_pi == pi, f"{label}: pi is not stationary")


def analyze_coarse_graining(name, phi_micro, pi_proj, phi_macro, stat_pi, max_T=8):
    verify_col_stochastic(phi_micro, name + ".phi_micro")
    verify_col_stochastic(pi_proj, name + ".pi_proj")
    verify_col_stochastic(phi_macro, name + ".phi_macro")
    if stat_pi is not None:
        verify_detailed_balance(phi_micro, stat_pi, name + ".phi_micro")
        macro_pi = mat_vec(pi_proj, stat_pi)
        verify_detailed_balance(phi_macro, macro_pi, name + ".phi_macro")

    R = mat_sub(mat_mul(pi_proj, phi_micro), mat_mul(phi_macro, pi_proj))
    norm_R = l1_op_norm(R)

    trajectory = []
    for T in range(1, max_T + 1):
        micro_T = mat_pow(phi_micro, T)
        macro_T = mat_pow(phi_macro, T)
        diff_T = mat_sub(mat_mul(pi_proj, micro_T), mat_mul(macro_T, pi_proj))
        err_T = l1_op_norm(diff_T)
        bound_T = Fraction(T, 1) * norm_R
        require_ok(err_T <= bound_T, f"{name}: T={T} error exceeded T*||R||_1 bound")
        if T == 1:
            require_ok(err_T == norm_R, f"{name}: T=1 error must equal ||R||_1")
        trajectory.append({
            "T": T,
            "commutation_error_l1": q_str(err_T),
            "telescope_bound_T_norm_R": q_str(bound_T),
            "slack_l1": q_str(bound_T - err_T),
        })

    return {
        "name": name,
        "norm_R_l1": q_str(norm_R),
        "exact_lumpable": (norm_R == Fraction(0, 1)),
        "R_matrix": q_mat_str(R),
        "detailed_balance_verified": (stat_pi is not None),
        "trajectory_T1_to_T8": trajectory,
    }


def run_suite_p11():
    Pi = [
        [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(1, 1)],
    ]
    Phi_macro = [
        [Fraction(3, 4), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(1, 2)],
    ]
    stat_pi = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 6), Fraction(1, 6)]

    # B1: Quotient-symmetrised reversible dynamics (exact lumpability, ||R||_1 = 0)
    Phi_sym = [
        [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 4)],
    ]

    # B2: Broken-symmetry reversible control (same stationary pi & equilibrium-averaged Phi_macro, ||R||_1 = 1/4)
    Phi_broken = [
        [Fraction(3, 8), Fraction(1, 4), Fraction(3, 8), Fraction(3, 8)],
        [Fraction(1, 4), Fraction(5, 8), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(3, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(3, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 4)],
    ]

    # B3: Slow intra-block mixing broken-symmetry reversible control (larger memory leakage)
    Phi_slow_broken = [
        [Fraction(19, 32), Fraction(1, 32), Fraction(3, 8), Fraction(3, 8)],
        [Fraction(1, 32), Fraction(27, 32), Fraction(1, 8), Fraction(1, 8)],
        [Fraction(3, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(3, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 4)],
    ]

    res_sym = analyze_coarse_graining("quotient_symmetrised_reversible", Phi_sym, Pi, Phi_macro, stat_pi, max_T=8)
    res_brk = analyze_coarse_graining("broken_symmetry_reversible", Phi_broken, Pi, Phi_macro, stat_pi, max_T=8)
    res_slow = analyze_coarse_graining("slow_intrablock_broken_reversible", Phi_slow_broken, Pi, Phi_macro, stat_pi, max_T=8)

    require_ok(res_sym["exact_lumpable"] is True, "Symmetric chain must have ||R||_1 == 0")
    for row in res_sym["trajectory_T1_to_T8"]:
        require_ok(row["commutation_error_l1"] == "0/1", "Symmetric chain T-step error must be 0/1")

    require_ok(res_brk["exact_lumpable"] is False and res_brk["norm_R_l1"] == "1/4", "Broken chain must have ||R||_1 = 1/4")
    for row in res_brk["trajectory_T1_to_T8"]:
        require_ok(Fraction(row["commutation_error_l1"]) > 0, "Broken chain T-step error must be > 0")

    require_ok(res_slow["exact_lumpable"] is False and res_slow["norm_R_l1"] == "1/4", "Slow broken chain must have ||R||_1 = 1/4")
    err2_fast = Fraction(res_brk["trajectory_T1_to_T8"][1]["commutation_error_l1"])
    err2_slow = Fraction(res_slow["trajectory_T1_to_T8"][1]["commutation_error_l1"])
    require_ok(err2_slow > err2_fast, "Slow intra-block mixing must produce larger T=2 memory leakage")

    # Finite-capacity distinguishability monotonicity: ||Pi p - Pi q||_1 <= ||p - q||_1
    dist_pairs = [
        (
            "inter_block_tight_equality",
            [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        ),
        (
            "intra_block_complete_horizon_collapse",
            [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        ),
        (
            "mixed_partial_collapse",
            [Fraction(3, 4), Fraction(0, 1), Fraction(1, 4), Fraction(0, 1)],
            [Fraction(1, 4), Fraction(1, 2), Fraction(0, 1), Fraction(1, 4)],
        ),
        (
            "general_fractional_distributions",
            [Fraction(2, 5), Fraction(1, 10), Fraction(3, 10), Fraction(1, 5)],
            [Fraction(1, 5), Fraction(1, 5), Fraction(1, 10), Fraction(1, 2)],
        ),
    ]

    cap_results = []
    strict_collapse_seen = False
    for label, p, q in dist_pairs:
        require_ok(sum(p, Fraction(0, 1)) == Fraction(1, 1) and sum(q, Fraction(0, 1)) == Fraction(1, 1), "Not a distribution")
        d_micro = l1_vec_norm([p[i] - q[i] for i in range(4)])
        pi_p = mat_vec(Pi, p)
        pi_q = mat_vec(Pi, q)
        d_macro = l1_vec_norm([pi_p[i] - pi_q[i] for i in range(2)])
        require_ok(d_macro <= d_micro, f"{label}: coarse-graining increased l1 distinguishability")
        if d_macro < d_micro:
            strict_collapse_seen = True
        cap_results.append({
            "label": label,
            "l1_micro": q_str(d_micro),
            "l1_macro": q_str(d_macro),
            "capacity_loss": q_str(d_micro - d_macro),
        })
    require_ok(strict_collapse_seen, "Must witness strict capacity loss on intra-block distinct states")

    return {
        "chains": [res_sym, res_brk, res_slow],
        "slow_vs_fast_T2_ratio": q_str(err2_slow / err2_fast),
        "finite_capacity_monotonicity": cap_results,
        "verification_gates": {
            "gate_p11_1_exact_lumpable_zero_defect_and_detailed_balance": True,
            "gate_p11_2_broken_symmetry_positive_defect_and_telescope_bound": True,
            "gate_p11_3_finite_capacity_monotonicity_and_strict_collapse": True,
        },
    }


def main():
    payload = {
        "schema": "math0.physics_positivity_lumpability.v1",
        "arithmetic": "exact_Z_Q_fractions_only_zero_floats",
        "measured_live_experiment": False,
        "suite_p6_positivity_bootstrap": run_suite_p6(),
        "suite_p11_lumpability_coarse_graining": run_suite_p11(),
    }
    payload_bytes = canonical_json_bytes(payload)
    payload_sha = hashlib.sha256(payload_bytes).hexdigest()
    cert = {
        "payload_sha256": payload_sha,
        "payload": payload,
    }
    out_bytes = json.dumps(cert, sort_keys=True, indent=2, ensure_ascii=True).encode("utf-8") + b"\n"

    if "--write" in sys.argv:
        idx = sys.argv.index("--write")
        require_ok(idx + 1 < len(sys.argv), "--write requires an output path")
        out_path = sys.argv[idx + 1]
        tmp_path = out_path + ".tmp." + str(os.getpid())
        with open(tmp_path, "wb") as f:
            f.write(out_bytes)
        os.replace(tmp_path, out_path)
        print(json.dumps({
            "status": "PASS",
            "written": out_path,
            "payload_sha256": payload_sha,
        }, sort_keys=True))
    else:
        sys.stdout.buffer.write(out_bytes)


if __name__ == "__main__":
    main()
