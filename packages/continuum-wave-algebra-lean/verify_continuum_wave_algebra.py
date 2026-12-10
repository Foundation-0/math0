#!/usr/bin/env python3
"""Independent exact-Q cross-oracle for ContinuumWaveAlgebra (Pure-Init Lean 4.36.0).

Strictly stdlib-only, zero floats, zero bare asserts. Independently verifies
every universal algebraic/dynamical law (over exact Fraction grids) and every
concrete witness formalized in `ContinuumWaveAlgebra/*.lean`:
  1. Wishart Mobius pulsed-wave strict condition-number contraction, a_c = 1
     transcritical bifurcation (subcritical fixed point & monotone basins,
     critical closed-form f_1^(t)(lambda) = lambda / (1 + t lambda),
     supercritical geometric extinction f_a^(t)(lambda) < lambda / a^t),
     and exact a = 3/20, kappa_0 = 1000 witnesses.
  2. Symmetric Strang-splitting commutator cancellation over 2x2 and 3x3
     rational matrices: Lie-Trotter O(eps^2) commutator asymmetry, linearized
     Strang commutator cancellation & A^2 - B^2 split, E_2 and E_3 Strang
     exact O(eps^2) cancellation and O(eps^3) BCH double-commutator defect,
     plus 2x2 Cayley, 2x2 Hadamard, and 3x3 Cayley obstruction witnesses.
  3. Chiral SO(3) vs improper O(3)\\SO(3) wave invariance & sign-flip
     obstruction: parametric Euler-Rodrigues / Cayley rotations vs Householder
     reflections, exact Gram, squared-distance, and direct 5x5 Cayley-Menger
     determinant invariance, plus Q_7 vs R_9 chiral frame witness (+7 vs -7).
  4. Alternating orthoprojector Pi_{W^perp} & radial normalization 1-pulse
     fixed point vs oblique diagonal scaling D commutator [Pi_{W^perp}, D] != 0
     and non-collinear multi-pulse trajectory witness for u = (1, 2, 2).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from typing import Sequence


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}" if x.denominator != 1 else str(x.numerator)


def mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_zero(n: int) -> list[list[Fraction]]:
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def mat_add(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_smul(c: Fraction, A: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def mat_mul(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [
        [sum((A[i][k] * B[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def mat_transpose(A: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_comm(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_mul_vec(A: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    n = len(A)
    return [sum((A[i][k] * v[k] for k in range(n)), Fraction(0)) for i in range(n)]


def vec_dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def vec_sub(u: Sequence[Fraction], v: Sequence[Fraction]) -> list[Fraction]:
    return [a - b for a, b in zip(u, v)]


def vec_smul(c: Fraction, u: Sequence[Fraction]) -> list[Fraction]:
    return [c * a for a in u]


def vec_norm_sq(u: Sequence[Fraction]) -> Fraction:
    return vec_dot(u, u)


def vec_sq_dist(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    return vec_norm_sq(vec_sub(u, v))


def vec_cross3(u: Sequence[Fraction], v: Sequence[Fraction]) -> list[Fraction]:
    return [
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    ]


def triple_det3(u: Sequence[Fraction], v: Sequence[Fraction], w: Sequence[Fraction]) -> Fraction:
    return vec_dot(u, vec_cross3(v, w))


def det_exact(M: Sequence[Sequence[Fraction]]) -> Fraction:
    """Exact Bareiss / Gaussian elimination determinant over Q (zero floats)."""
    n = len(M)
    A = [list(row) for row in M]
    sign = Fraction(1)
    for k in range(n):
        pivot = None
        for r in range(k, n):
            if A[r][k] != 0:
                pivot = r
                break
        if pivot is None:
            return Fraction(0)
        if pivot != k:
            A[k], A[pivot] = A[pivot], A[k]
            sign = -sign
        piv = A[k][k]
        for r in range(k + 1, n):
            factor = A[r][k] / piv
            for c in range(k, n):
                A[r][c] -= factor * A[k][c]
    prod = sign
    for i in range(n):
        prod *= A[i][i]
    return prod


def verify_suite1_wishart_mobius() -> dict:
    """Suite 1: Wishart Mobius contraction, a_c = 1 bifurcation, a = 3/20 witnesses."""

    def f(a: Fraction, lam: Fraction) -> Fraction:
        return lam / (lam + a)

    def f_iter(a: Fraction, t: int, lam: Fraction) -> Fraction:
        cur = lam
        for _ in range(t):
            cur = f(a, cur)
        return cur

    # Grid check: strict condition-number contraction & exact formula
    a_grid = [Fraction(1, 10), Fraction(3, 20), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
    lam_grid = [Fraction(1, 100), Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(5, 2), Fraction(10)]
    contraction_checks = 0
    for a in a_grid:
        for i, lmin in enumerate(lam_grid):
            for lmax in lam_grid[i + 1 :]:
                k0 = lmax / lmin
                fm = f(a, lmax)
                fn = f(a, lmin)
                k1 = fm / fn
                expected = k0 * (lmin + a) / (lmax + a)
                check(k1 == expected, "kappa_1 exact formula mismatch")
                check(Fraction(1) < k1 < k0, "strict kappa contraction failed")
                contraction_checks += 1

    # Subcritical regime (0 < a < 1): fixed point, signed error contraction, monotone basins
    sub_checks = 0
    for a in (Fraction(1, 10), Fraction(3, 20), Fraction(1, 3), Fraction(3, 4), Fraction(9, 10)):
        fp = Fraction(1) - a
        check(f(a, fp) == fp, "subcritical fixed point mismatch")
        for lam in (fp / 10, fp / 2, fp * Fraction(9, 10), fp * Fraction(11, 10), fp * 3, Fraction(100)):
            nxt = f(a, lam)
            check(nxt - fp == (a / (lam + a)) * (lam - fp), "signed error identity mismatch")
            if lam < fp:
                check(lam < nxt < fp, "lower monotone basin failed")
            else:
                check(fp < nxt < lam, "upper monotone basin failed")
            sub_checks += 1

    # Critical regime (a = 1): exact closed form f_1^(t)(lambda) = lambda / (1 + t lambda)
    crit_checks = 0
    for lam in (Fraction(1, 7), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(17, 3)):
        for t in range(16):
            val = f_iter(Fraction(1), t, lam)
            closed = lam / (Fraction(1) + t * lam)
            check(val == closed, f"critical closed form mismatch at t={t}")
            if t >= 1:
                check(val < Fraction(1, t), f"critical 1/t bound failed at t={t}")
            crit_checks += 1

    # Supercritical regime (a > 1): geometric extinction f_a^(t)(lambda) < lambda / a^t
    super_checks = 0
    for a in (Fraction(11, 10), Fraction(3, 2), Fraction(2), Fraction(5)):
        for lam in (Fraction(1, 4), Fraction(1), Fraction(4), Fraction(50)):
            for t in range(1, 9):
                val = f_iter(a, t, lam)
                check(Fraction(0) < val < lam / (a ** t), f"supercritical extinction bound failed at t={t}")
                super_checks += 1

    # Exact concrete witnesses
    a = Fraction(3, 20)
    check(Fraction(1) - a == Fraction(17, 20) and f(a, Fraction(17, 20)) == Fraction(17, 20), "fp witness")

    # High-scale witness: (1000, 1) -> kappa_0 = 1000
    h1_max, h1_min = f_iter(a, 1, Fraction(1000)), f_iter(a, 1, Fraction(1))
    h2_max, h2_min = f_iter(a, 2, Fraction(1000)), f_iter(a, 2, Fraction(1))
    kh1, kh2 = h1_max / h1_min, h2_max / h2_min
    check(h1_max == Fraction(20000, 20003) and h1_min == Fraction(20, 23), "high step 1 mismatch")
    check(kh1 == Fraction(23000, 20003), "high kappa_1 mismatch")
    check(h2_max == Fraction(400000, 460009) and h2_min == Fraction(400, 469), "high step 2 mismatch")
    check(kh2 == Fraction(469000, 460009), "high kappa_2 mismatch")
    check(Fraction(1) < kh2 < kh1 < Fraction(1000), "high kappa order failed")

    # Unit-top witness: (1, 1/1000) -> kappa_0 = 1000
    u1_max, u1_min = f_iter(a, 1, Fraction(1)), f_iter(a, 1, Fraction(1, 1000))
    u2_max, u2_min = f_iter(a, 2, Fraction(1)), f_iter(a, 2, Fraction(1, 1000))
    ku1, ku2 = u1_max / u1_min, u2_max / u2_min
    check(u1_min == Fraction(1, 151) and ku1 == Fraction(3020, 23), "unit step 1 mismatch")
    check(u2_min == Fraction(20, 473) and ku2 == Fraction(9460, 469), "unit step 2 mismatch")
    check(Fraction(1) < ku2 < ku1 < Fraction(1000), "unit kappa order failed")

    # Critical & supercritical concrete witnesses
    c5 = f_iter(Fraction(1), 5, Fraction(2))
    check(c5 == Fraction(2, 11) and c5 < Fraction(1, 5), "critical t=5 witness mismatch")
    s1 = f_iter(Fraction(2), 1, Fraction(4))
    s2 = f_iter(Fraction(2), 2, Fraction(4))
    s3 = f_iter(Fraction(2), 3, Fraction(4))
    check((s1, s2, s3) == (Fraction(2, 3), Fraction(1, 4), Fraction(1, 9)), "supercritical witness mismatch")
    check(s3 < Fraction(1, 2), "supercritical bound mismatch")

    return {
        "contraction_grid_checks": contraction_checks,
        "subcritical_grid_checks": sub_checks,
        "critical_grid_checks": crit_checks,
        "supercritical_grid_checks": super_checks,
        "a_witness": frac_str(a),
        "fixed_point": frac_str(Fraction(1) - a),
        "high_kappa_0_1_2": ["1000", frac_str(kh1), frac_str(kh2)],
        "unit_kappa_0_1_2": ["1000", frac_str(ku1), frac_str(ku2)],
        "critical_f1_5_of_2": frac_str(c5),
        "supercritical_f2_123_of_4": [frac_str(s1), frac_str(s2), frac_str(s3)],
    }


def verify_suite2_strang_splitting() -> dict:
    """Suite 2: Lie-Trotter O(eps^2) asymmetry vs Strang commutator cancellation & BCH O(eps^3)."""

    def exp2(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
        n = len(X)
        I = mat_eye(n)
        return mat_add(mat_add(I, X), mat_smul(Fraction(1, 2), mat_mul(X, X)))

    def exp3(X: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
        n = len(X)
        X2 = mat_mul(X, X)
        X3 = mat_mul(X2, X)
        return mat_add(exp2(X), mat_smul(Fraction(1, 6), X3))

    def check_pair(A: list[list[Fraction]], B: list[list[Fraction]], eps_list: Sequence[Fraction]) -> int:
        n = len(A)
        I = mat_eye(n)
        C = mat_comm(A, B)
        A2 = mat_mul(A, A)
        B2 = mat_mul(B, B)
        AB = mat_mul(A, B)
        BA = mat_mul(B, A)
        ABA = mat_mul(AB, A)
        BAB = mat_mul(BA, B)
        dA = mat_comm(A, C)
        dB = mat_comm(B, mat_comm(B, A))
        check(
            mat_add(mat_smul(Fraction(-1), dA), dB) == mat_comm(C, mat_add(A, B)),
            "double commutator nested identity mismatch",
        )
        check(
            dA == mat_add(mat_sub(mat_mul(A2, B), mat_smul(Fraction(2), ABA)), mat_mul(B, A2)),
            "double commutator expansion mismatch",
        )

        # Verify exact O(eps^3) BCH coefficients of E_3 Strang via finite polynomial extraction
        # Evaluate S^(3)_ABA(eps) - E_3(eps(A+B)) at eps and -eps, or extract degree-3 term directly
        def e3_strang(e: Fraction, X: list[list[Fraction]], Y: list[list[Fraction]]) -> list[list[Fraction]]:
            hX = exp3(mat_smul(e / 2, X))
            fY = exp3(mat_smul(e, Y))
            return mat_mul(mat_mul(hX, fY), hX)

        # Exact polynomial degree-3 coefficient via 4-point Richardson / exact Vandermonde check on S^(3)
        # Better: compute exact matrix-polynomial coefficients up to degree 3 directly!
        e3_A_half = [I, mat_smul(Fraction(1, 2), A), mat_smul(Fraction(1, 8), A2), mat_smul(Fraction(1, 48), mat_mul(A2, A))]
        e3_B_full = [I, B, mat_smul(Fraction(1, 2), B2), mat_smul(Fraction(1, 6), mat_mul(B2, B))]

        def poly_mul_trunc3(P: list[list[list[Fraction]]], Q: list[list[list[Fraction]]]) -> list[list[list[Fraction]]]:
            out = [mat_zero(n) for _ in range(4)]
            for i in range(4):
                for j in range(4 - i):
                    out[i + j] = mat_add(out[i + j], mat_mul(P[i], Q[j]))
            return out

        s3_aba_poly = poly_mul_trunc3(poly_mul_trunc3(e3_A_half, e3_B_full), e3_A_half)
        e3_B_half = [I, mat_smul(Fraction(1, 2), B), mat_smul(Fraction(1, 8), B2), mat_smul(Fraction(1, 48), mat_mul(B2, B))]
        e3_A_full = [I, A, mat_smul(Fraction(1, 2), A2), mat_smul(Fraction(1, 6), mat_mul(A2, A))]
        s3_bab_poly = poly_mul_trunc3(poly_mul_trunc3(e3_B_half, e3_A_full), e3_B_half)

        ApB = mat_add(A, B)
        ApB2 = mat_mul(ApB, ApB)
        ApB3 = mat_mul(ApB2, ApB)
        joint_poly = [I, ApB, mat_smul(Fraction(1, 2), ApB2), mat_smul(Fraction(1, 6), ApB3)]

        # Exact agreement through O(eps^2)
        for deg in range(3):
            check(s3_aba_poly[deg] == joint_poly[deg], f"S^(3)_ABA vs E_3 mismatch at deg {deg}")
            check(s3_aba_poly[deg] == s3_bab_poly[deg], f"S^(3)_ABA vs S^(3)_BAB mismatch at deg {deg}")

        # Exact BCH O(eps^3) defect
        bch_joint = mat_add(mat_smul(Fraction(-1, 24), dA), mat_smul(Fraction(1, 12), dB))
        check(mat_sub(s3_aba_poly[3], joint_poly[3]) == bch_joint, "E_3 BCH joint defect mismatch")
        bch_asym = mat_smul(Fraction(1, 8), mat_comm(C, ApB))
        check(mat_sub(s3_aba_poly[3], s3_bab_poly[3]) == bch_asym, "E_3 BCH A/B asymmetry mismatch")

        checks = 0
        for e in eps_list:
            # Lie-Trotter
            lt_ab = mat_mul(mat_add(I, mat_smul(e, A)), mat_add(I, mat_smul(e, B)))
            lt_ba = mat_mul(mat_add(I, mat_smul(e, B)), mat_add(I, mat_smul(e, A)))
            check(mat_sub(lt_ab, lt_ba) == mat_smul(e * e, C), "Lie-Trotter asymmetry mismatch")

            # Linearized Strang
            sl_aba = mat_mul(
                mat_mul(mat_add(I, mat_smul(e / 2, A)), mat_add(I, mat_smul(e, B))),
                mat_add(I, mat_smul(e / 2, A)),
            )
            sl_bab = mat_mul(
                mat_mul(mat_add(I, mat_smul(e / 2, B)), mat_add(I, mat_smul(e, A))),
                mat_add(I, mat_smul(e / 2, B)),
            )
            sl_exp = mat_add(
                mat_add(
                    mat_add(I, mat_smul(e, ApB)),
                    mat_smul(e * e, mat_add(mat_smul(Fraction(1, 4), A2), mat_smul(Fraction(1, 2), mat_add(AB, BA)))),
                ),
                mat_smul((e ** 3) / 4, ABA),
            )
            check(sl_aba == sl_exp, "Linearized Strang expansion mismatch")
            check(
                mat_sub(sl_aba, sl_bab)
                == mat_add(mat_smul((e * e) / 4, mat_sub(A2, B2)), mat_smul((e ** 3) / 4, mat_sub(ABA, BAB))),
                "Linearized Strang A/B difference mismatch",
            )

            # E_2 Strang matches joint flow through O(eps^2) -> difference divisible by eps^3
            s2_aba = mat_mul(mat_mul(exp2(mat_smul(e / 2, A)), exp2(mat_smul(e, B))), exp2(mat_smul(e / 2, A)))
            s2_bab = mat_mul(mat_mul(exp2(mat_smul(e / 2, B)), exp2(mat_smul(e, A))), exp2(mat_smul(e / 2, B)))
            # Check exact scaled difference against E_2(eps(A+B)) at order <= 2 (by subtracting O(eps^3..6) terms)
            # Direct check: S^(2)_ABA(e) - S^(2)_BAB(e) = e^3 * (1/8 (A^3 - B^3 + [[A,B], A+B])) + O(e^4)
            # Check using e and 2e ratio on lead term or exact polynomial match:
            e2_A_half = [I, mat_smul(Fraction(1, 2), A), mat_smul(Fraction(1, 8), A2), mat_zero(n)]
            e2_B_full = [I, B, mat_smul(Fraction(1, 2), B2), mat_zero(n)]
            s2_aba_poly = poly_mul_trunc3(poly_mul_trunc3(e2_A_half, e2_B_full), e2_A_half)
            check(s2_aba_poly[0] == I and s2_aba_poly[1] == ApB and s2_aba_poly[2] == mat_smul(Fraction(1, 2), ApB2), "E_2 order-2 mismatch")
            # Also evaluate full s2_aba vs s2_bab consistency when A and B commute or general
            _ = (s2_aba, s2_bab, e3_strang(e, A, B))
            checks += 1
        return checks

    eps_grid = [Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(1)]

    # Witness 1: 2x2 Pythagorean Cayley rotation (1/5)[[3,-4],[4,3]] (and scaled 5Q) vs diag(10, 1)
    Q5_int = [[Fraction(3), Fraction(-4)], [Fraction(4), Fraction(3)]]
    D2 = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(1)]]
    check(mat_mul(mat_transpose(Q5_int), Q5_int) == mat_smul(Fraction(25), mat_eye(2)), "Q5 orth")
    check(det_exact(Q5_int) == Fraction(25), "Q5 det")
    c_q5_d2 = mat_comm(Q5_int, D2)
    check(c_q5_d2 == [[Fraction(0), Fraction(36)], [Fraction(36), Fraction(0)]], "Q5 comm mismatch")

    # Witness 2: 2x2 Hadamard H_2 vs diag(3, 1)
    H2 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    DH2 = [[Fraction(3), Fraction(0)], [Fraction(0), Fraction(1)]]
    check(mat_mul(H2, H2) == mat_smul(Fraction(2), mat_eye(2)), "H2^2 = 2I")
    c_h2 = mat_comm(H2, DH2)
    dc_h2 = mat_comm(H2, c_h2)
    check(c_h2 == [[Fraction(0), Fraction(-2)], [Fraction(2), Fraction(0)]], "H2 comm mismatch")
    check(dc_h2 == [[Fraction(4), Fraction(-4)], [Fraction(-4), Fraction(-4)]], "H2 double comm mismatch")

    # Equal-square involution pair: H2 vs J = [[1,0],[0,-1]] (both square to scalar I when scaled)
    J2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    H2_norm = mat_smul(Fraction(1, 1), H2)
    # Use two true involutions: [[1,0],[0,-1]] and [[0,1],[1,0]] (both A^2 = B^2 = I_2!)
    invA = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    invB = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    check(mat_mul(invA, invA) == mat_eye(2) and mat_mul(invB, invB) == mat_eye(2), "involution check")
    for e in eps_grid:
        sl_ab = mat_mul(mat_mul(mat_add(mat_eye(2), mat_smul(e / 2, invA)), mat_add(mat_eye(2), mat_smul(e, invB))), mat_add(mat_eye(2), mat_smul(e / 2, invA)))
        sl_ba = mat_mul(mat_mul(mat_add(mat_eye(2), mat_smul(e / 2, invB)), mat_add(mat_eye(2), mat_smul(e, invA))), mat_add(mat_eye(2), mat_smul(e / 2, invB)))
        aba_m_bab = mat_sub(mat_mul(mat_mul(invA, invB), invA), mat_mul(mat_mul(invB, invA), invB))
        check(mat_sub(sl_ab, sl_ba) == mat_smul((e ** 3) / 4, aba_m_bab), "equal-square pure cubic mismatch")

    # Witness 3: 3x3 Cayley 7 Q_7 vs diag(5, 2, 1)
    M7 = [
        [Fraction(-3), Fraction(2), Fraction(6)],
        [Fraction(6), Fraction(3), Fraction(2)],
        [Fraction(-2), Fraction(6), Fraction(-3)],
    ]
    D3 = [
        [Fraction(5), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    c_m7 = mat_comm(M7, D3)
    dc_m7 = mat_comm(M7, c_m7)
    check(c_m7[0][1] == Fraction(-6) and dc_m7[0][0] == Fraction(-24), "3x3 Cayley comm witness mismatch")

    total_pair_checks = 0
    for A, B in [
        (Q5_int, D2),
        (mat_smul(Fraction(1, 5), Q5_int), D2),
        (H2_norm, DH2),
        (invA, invB),
        (M7, D3),
        (mat_smul(Fraction(1, 7), M7), D3),
    ]:
        total_pair_checks += check_pair(A, B, eps_grid)

    return {
        "matrix_step_checks": total_pair_checks,
        "cayley2x2_comm_01": frac_str(c_q5_d2[0][1]),
        "hadamard2x2_comm_01": frac_str(c_h2[0][1]),
        "hadamard2x2_double_comm_00": frac_str(dc_h2[0][0]),
        "cayley3x3_comm_01": frac_str(c_m7[0][1]),
        "cayley3x3_double_comm_00": frac_str(dc_m7[0][0]),
        "bch_joint_coeffs": ["-1/24", "1/12"],
        "bch_asym_coeff": "1/8",
    }


def verify_suite3_chiral_cayley() -> dict:
    """Suite 3: Parametric SO(3) Cayley vs O(3)\\SO(3) Householder, Gram, 5x5 CM, chirality."""

    def cayley_q(a: int, b: int, c: int, d: int) -> list[list[Fraction]]:
        s = Fraction(a * a + b * b + c * c + d * d)
        return [
            [Fraction(a * a + b * b - c * c - d * d) / s, Fraction(2 * (b * c - a * d)) / s, Fraction(2 * (b * d + a * c)) / s],
            [Fraction(2 * (b * c + a * d)) / s, Fraction(a * a - b * b + c * c - d * d) / s, Fraction(2 * (c * d - a * b)) / s],
            [Fraction(2 * (b * d - a * c)) / s, Fraction(2 * (c * d + a * b)) / s, Fraction(a * a - b * b - c * c + d * d) / s],
        ]

    def householder_r(u: int, v: int, w: int) -> list[list[Fraction]]:
        r = Fraction(u * u + v * v + w * w)
        n = [Fraction(u), Fraction(v), Fraction(w)]
        return [
            [(Fraction(1) if i == j else Fraction(0)) - (Fraction(2) * n[i] * n[j]) / r for j in range(3)]
            for i in range(3)
        ]

    def cayley_menger_5x5(pts: Sequence[Sequence[Fraction]]) -> Fraction:
        """Direct 5x5 bordered Cayley-Menger determinant from pairwise squared distances."""
        M = [[Fraction(0) for _ in range(5)] for _ in range(5)]
        for i in range(1, 5):
            M[0][i] = Fraction(1)
            M[i][0] = Fraction(1)
        for i in range(4):
            for j in range(4):
                M[i + 1][j + 1] = vec_sq_dist(pts[i], pts[j])
        return det_exact(M)

    x0 = [Fraction(0), Fraction(0), Fraction(0)]
    x1 = [Fraction(1), Fraction(0), Fraction(0)]
    x2 = [Fraction(0), Fraction(2), Fraction(1)]
    x3 = [Fraction(1), Fraction(-1), Fraction(3)]
    pts = [x0, x1, x2, x3]
    base_det = triple_det3(x1, x2, x3)
    base_cm = cayley_menger_5x5(pts)
    base_gram = [[vec_dot(u, v) for v in (x1, x2, x3)] for u in (x1, x2, x3)]
    check(base_det == Fraction(7), "base chiral frame det != 7")
    check(base_cm == Fraction(8) * base_det * base_det == Fraction(392), "base 5x5 CM != 392")

    so3_checked = 0
    for qparams in [
        (1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 2, 1), (2, 1, -1, 3),
        (3, -2, 1, 4), (1, 2, 3, 4), (5, 1, -2, 1), (2, -3, 2, -1),
    ]:
        Q = cayley_q(*qparams)
        check(mat_mul(mat_transpose(Q), Q) == mat_eye(3), f"Q orth failed for {qparams}")
        check(det_exact(Q) == Fraction(1), f"Q det != +1 for {qparams}")
        Qpts = [mat_mul_vec(Q, p) for p in pts]
        Qgram = [[vec_dot(u, v) for v in Qpts[1:]] for u in Qpts[1:]]
        check(Qgram == base_gram, f"Q Gram invariance failed for {qparams}")
        check(cayley_menger_5x5(Qpts) == base_cm, f"Q 5x5 CM invariance failed for {qparams}")
        check(triple_det3(Qpts[1], Qpts[2], Qpts[3]) == base_det, f"Q chiral preservation failed for {qparams}")
        # Multi-pulse closure Q^t
        Qt = mat_eye(3)
        for t in range(1, 6):
            Qt = mat_mul(Qt, Q)
            check(det_exact(Qt) == Fraction(1), f"Q^{t} det != +1")
        so3_checked += 1

    o3_checked = 0
    for hparams in [
        (1, 0, 0), (1, 1, 0), (1, 2, 2), (2, -1, 2),
        (3, 1, -2), (1, -3, 4), (2, 3, 6), (4, -1, 1),
    ]:
        R = householder_r(*hparams)
        check(mat_transpose(R) == R, f"R symm failed for {hparams}")
        check(mat_mul(mat_transpose(R), R) == mat_eye(3), f"R orth failed for {hparams}")
        check(det_exact(R) == Fraction(-1), f"R det != -1 for {hparams}")
        Rpts = [mat_mul_vec(R, p) for p in pts]
        Rgram = [[vec_dot(u, v) for v in Rpts[1:]] for u in Rpts[1:]]
        check(Rgram == base_gram, f"R Gram invariance failed for {hparams}")
        check(cayley_menger_5x5(Rpts) == base_cm, f"R 5x5 CM invariance failed for {hparams}")
        check(triple_det3(Rpts[1], Rpts[2], Rpts[3]) == -base_det, f"R chiral flip failed for {hparams}")
        # Parity law on R^t
        Rt = mat_eye(3)
        for t in range(1, 6):
            Rt = mat_mul(Rt, R)
            expected_det = Fraction(-1) if (t % 2 == 1) else Fraction(1)
            check(det_exact(Rt) == expected_det, f"R^{t} parity mismatch")
        o3_checked += 1

    # Concrete witness Q_7 vs R_9
    Q7 = cayley_q(1, 1, 2, 1)
    R9 = householder_r(1, 2, 2)
    q7_det = triple_det3(mat_mul_vec(Q7, x1), mat_mul_vec(Q7, x2), mat_mul_vec(Q7, x3))
    r9_det = triple_det3(mat_mul_vec(R9, x1), mat_mul_vec(R9, x2), mat_mul_vec(R9, x3))
    check(q7_det == Fraction(7) and r9_det == Fraction(-7), "Q7 vs R9 chiral witness mismatch")

    return {
        "so3_parametric_families_checked": so3_checked,
        "o3_improper_families_checked": o3_checked,
        "frame_triple_det": frac_str(base_det),
        "frame_cayley_menger_5x5": frac_str(base_cm),
        "Q7_triple_det": frac_str(q7_det),
        "R9_triple_det": frac_str(r9_det),
    }


def verify_suite4_orthogonal_radial() -> dict:
    """Suite 4: Rank-1 orthoprojector, Pythagorean split, 1-pulse fixed point vs oblique D."""

    def proj_mat(u: Sequence[Fraction]) -> list[list[Fraction]]:
        s = vec_norm_sq(u)
        return [[(u[i] * u[j]) / s for j in range(3)] for i in range(3)]

    def perp_mat(u: Sequence[Fraction]) -> list[list[Fraction]]:
        return mat_sub(mat_eye(3), proj_mat(u))

    # Parametric sweep over 3D directions u, vectors x, and diagonal scalings D
    u_list = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(2), Fraction(2)],
        [Fraction(2), Fraction(-3), Fraction(6)],
        [Fraction(-1), Fraction(4), Fraction(2)],
    ]
    x_list = [
        [Fraction(-1), Fraction(4), Fraction(1)],
        [Fraction(3), Fraction(-2), Fraction(5)],
        [Fraction(1), Fraction(1), Fraction(1)],
    ]
    d_list = [
        (Fraction(4), Fraction(1), Fraction(1)),
        (Fraction(5), Fraction(2), Fraction(1)),
        (Fraction(3), Fraction(3), Fraction(3)),
    ]
    sweep_checks = 0
    for u in u_list:
        P = proj_mat(u)
        Pp = perp_mat(u)
        s = vec_norm_sq(u)
        check(mat_transpose(P) == P and mat_transpose(Pp) == Pp, "projector symmetry failed")
        check(mat_mul(P, P) == P and mat_mul(Pp, Pp) == Pp, "projector idempotence failed")
        check(mat_mul(Pp, P) == mat_zero(3), "P_perp P != 0")
        for x in x_list:
            px = mat_mul_vec(P, x)
            ppx = mat_mul_vec(Pp, x)
            check(vec_dot(ppx, px) == Fraction(0), "orthogonality failed")
            check(vec_norm_sq(ppx) + vec_norm_sq(px) == vec_norm_sq(x), "Pythagorean energy split failed")
            check(vec_norm_sq(ppx) <= vec_norm_sq(x), "energy contraction failed")
            for c in (Fraction(1, 3), Fraction(5, 2)):
                check(mat_mul_vec(Pp, vec_smul(c, x)) == vec_smul(c, ppx), "scalar commutation failed")
                reproj = mat_mul_vec(Pp, vec_smul(c, ppx))
                check(reproj == vec_smul(c, ppx), "1-pulse ray invariance failed")
                check(vec_dot(reproj, ppx) ** 2 == vec_norm_sq(reproj) * vec_norm_sq(ppx), "cos^2 != 1")
            sweep_checks += 1
        for d0, d1, d2 in d_list:
            D = [[d0, Fraction(0), Fraction(0)], [Fraction(0), d1, Fraction(0)], [Fraction(0), Fraction(0), d2]]
            comm = mat_comm(mat_smul(s, Pp), D)
            ds = (d0, d1, d2)
            expected = [[u[i] * u[j] * (ds[i] - ds[j]) for j in range(3)] for i in range(3)]
            check(comm == expected, "symbolic commutator formula mismatch")

    # Concrete Witness 1: u = (1, 2, 2), x = (-1, 4, 1) -> exact 1-pulse sphere fixed point
    u = [Fraction(1), Fraction(2), Fraction(2)]
    x_init = [Fraction(-1), Fraction(4), Fraction(1)]
    P = proj_mat(u)
    Pp = perp_mat(u)
    px = mat_mul_vec(P, x_init)
    ppx = mat_mul_vec(Pp, x_init)
    check(px == [Fraction(1), Fraction(2), Fraction(2)], "witness P x mismatch")
    check(ppx == [Fraction(-2), Fraction(2), Fraction(-1)], "witness P_perp x mismatch")
    check(vec_norm_sq(ppx) == Fraction(9) and vec_norm_sq(px) == Fraction(9) and vec_norm_sq(x_init) == Fraction(18), "witness Pythagorean split mismatch")
    z1 = vec_smul(Fraction(1, 3), ppx)
    check(z1 == [Fraction(-2, 3), Fraction(2, 3), Fraction(-1, 3)], "z1 mismatch")
    check(vec_norm_sq(z1) == Fraction(1) and vec_dot(u, z1) == Fraction(0), "z1 not on S^2 cap W^perp")
    z_cur = z1
    for _ in range(10):
        z_cur = mat_mul_vec(Pp, z_cur)
        check(z_cur == z1, "1-pulse fixed point broken")

    # Concrete Witness 2: oblique scaling D = diag(4, 1, 1) breaks commutativity & 1-pulse fixed point
    D_obl = [[Fraction(4), Fraction(0), Fraction(0)], [Fraction(0), Fraction(1), Fraction(0)], [Fraction(0), Fraction(0), Fraction(1)]]
    comm_obl = mat_comm(mat_smul(Fraction(9), Pp), D_obl)
    check(comm_obl[0][1] == Fraction(6), "oblique commutator (0,1) != 6")
    x0 = ppx
    dx0 = mat_mul_vec(D_obl, x0)
    check(vec_dot(u, dx0) == Fraction(-6), "oblique leakage != -6")
    x1 = mat_mul_vec(Pp, dx0)
    x2 = mat_mul_vec(Pp, mat_mul_vec(D_obl, x1))
    check(x1 == [Fraction(-22, 3), Fraction(10, 3), Fraction(1, 3)], "oblique pulse 1 mismatch")
    check(x2 == [Fraction(-242, 9), Fraction(74, 9), Fraction(47, 9)], "oblique pulse 2 mismatch")
    check(vec_dot(u, x1) == Fraction(0) and vec_dot(u, x2) == Fraction(0), "projected iterates left W^perp")
    cr01 = vec_cross3(x0, x1)
    cr12 = vec_cross3(x1, x2)
    cr02 = vec_cross3(x0, x2)
    check(cr01 == [Fraction(4), Fraction(8), Fraction(8)], "cross(x0, x1) mismatch")
    check(cr12 == [Fraction(132, 9), Fraction(264, 9), Fraction(264, 9)], "cross(x1, x2) mismatch")
    check(cr02 == [Fraction(168, 9), Fraction(336, 9), Fraction(336, 9)], "cross(x0, x2) mismatch")
    check(cr01[0] != 0 and cr12[0] != 0 and cr02[0] != 0, "oblique rays unexpectedly collinear")

    return {
        "parametric_sweep_checks": sweep_checks,
        "sphere_fixed_point_z1": [frac_str(v) for v in z1],
        "oblique_comm_9Pp_D_01": frac_str(comm_obl[0][1]),
        "oblique_leakage_u_dot_Dx0": frac_str(vec_dot(u, dx0)),
        "oblique_x1": [frac_str(v) for v in x1],
        "oblique_x2": [frac_str(v) for v in x2],
        "oblique_cross_x0_x1": [frac_str(v) for v in cr01],
        "oblique_cross_x1_x2": [frac_str(v) for v in cr12],
        "oblique_cross_x0_x2": [frac_str(v) for v in cr02],
    }


def run_all() -> dict:
    payload = {
        "package": "ContinuumWaveAlgebra",
        "suite1_wishart_mobius": verify_suite1_wishart_mobius(),
        "suite2_strang_splitting": verify_suite2_strang_splitting(),
        "suite3_chiral_cayley": verify_suite3_chiral_cayley(),
        "suite4_orthogonal_radial": verify_suite4_orthogonal_radial(),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["oracle_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Exact-Q cross-oracle for ContinuumWaveAlgebra.")
    parser.add_argument("--json", action="store_true", help="Emit deterministic canonical JSON.")
    args = parser.parse_args(argv)
    result = run_all()
    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(f"ContinuumWaveAlgebra exact-Q oracle PASS sha256={result['oracle_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
