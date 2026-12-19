#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
R5 test suite for verify_strassen_spectrum_dsi.py (run: python3 -I -B test_strassen_spectrum_dsi_r5.py).

1. Direct tests of every refusal guard, with genuinely failing inputs and tight boundary
   cases (values exactly at and just past each threshold).
2. Gate injection: every `require(ok_*(...))` call site inside each gated function is
   inverted one at a time and the function must raise VerificationError. The set of gated
   call sites per function is pinned in GATE_MANIFEST, so a deleted or neutralised gate is
   also detected. A structural check confirms that every `require` call in the verifier is
   gated by an `ok_*` predicate and that every gated function is exercised here.
3. Hygiene, receipt-binding and axiom-parser tests on temporary fixture bundles, and the
   live-Lean pipeline driven by a fake command runner (no Lean process is started).

No floats and no bare `assert`: failures raise TestFailure.
"""

from __future__ import annotations

import ast
import os
import shutil
import sys
import tempfile
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import verify_strassen_spectrum_dsi as V  # noqa: E402


class TestFailure(RuntimeError):
    pass


def expect(cond: object, msg: str) -> None:
    if cond is not True:
        raise TestFailure(msg)


def expect_refusal(code: str, fn, *args, **kwargs) -> V.VerificationError:
    """fn(*args, **kwargs) must raise VerificationError with exactly `code`."""
    try:
        fn(*args, **kwargs)
    except V.VerificationError as exc:
        expect(exc.code == code, f"{getattr(fn, '__name__', fn)}: expected {code}, got {exc.code} ({exc.detail})")
        return exc
    raise TestFailure(f"{getattr(fn, '__name__', fn)} did not refuse (expected {code})")


# -----------------------------------------------------------------------------
# 1. Primitives and predicates
# -----------------------------------------------------------------------------

def test_primitives() -> None:
    V.require(True, "X")
    expect_refusal("X", V.require, False, "X")
    expect_refusal("X", V.require, 1, "X")
    expect_refusal("X", V.require, "yes", "X")
    expect(V.require_exact_int(3, "C", "n") == 3, "int accepted")
    expect_refusal("C", V.require_exact_int, True, "C", "n")
    expect_refusal("C", V.require_exact_int, F(3), "C", "n")
    expect(V.require_fraction(F(1, 2), "C", "x") == F(1, 2), "fraction accepted")
    expect_refusal("C", V.require_fraction, 1, "C", "x")
    expect_refusal("C", V.require_fraction, True, "C", "x")
    expect(V.require_fraction_vec([F(1), F(2)], "C", "v") == [F(1), F(2)], "vector accepted")
    expect_refusal("C", V.require_fraction_vec, (F(1),), "C", "v")
    expect_refusal("C", V.require_fraction_vec, [F(1), 2], "C", "v")

    def raiser(code):
        def fn():
            raise V.VerificationError(code, "probe")
        return fn

    expect(V.expect_must_fail("A", raiser("A")) == "A", "matching code returned")
    expect_refusal("R5_WRONG_CODE", V.expect_must_fail, "A", raiser("B"))
    expect_refusal("R5_FAILED_TO_REJECT", V.expect_must_fail, "A", lambda: None)


def test_predicates() -> None:
    expect(V.ok_true(True) and not V.ok_true(1) and not V.ok_true(False), "ok_true")
    expect(V.ok_le(F(1), F(1)) and not V.ok_le(F(1) + F(1, 10**9), F(1)), "ok_le boundary")
    expect(V.ok_lt(F(0), F(1, 10**9)) and not V.ok_lt(F(1), F(1)), "ok_lt boundary")
    expect(V.ok_at_least(3, 3) and not V.ok_at_least(2, 3), "ok_at_least boundary")
    expect(V.ok_unit_interval(F(0)) and V.ok_unit_interval(F(1)), "unit interval endpoints")
    expect(not V.ok_unit_interval(F(-1, 100)) and not V.ok_unit_interval(F(101, 100)), "unit interval outside")
    expect(V.ok_all_nonneg([F(0)]) and not V.ok_all_nonneg([F(-1, 7)]), "ok_all_nonneg")
    expect(V.ok_all_pos([F(1, 7)]) and not V.ok_all_pos([F(0)]), "ok_all_pos")
    expect(V.ok_vec_eq([1], [1]) and not V.ok_vec_eq([1], [1, 1]) and not V.ok_vec_eq([1], [2]), "ok_vec_eq")
    expect(V.ok_rectangular([[F(1)]]) and not V.ok_rectangular([]) and not V.ok_rectangular([[F(1)], []]), "rect")
    expect(not V.ok_rectangular([[]]), "zero-width matrix refused")
    expect(V.ok_zero_rows_consistent([F(0), F(1)], [F(0), F(1)]), "zero row consistent")
    expect(not V.ok_zero_rows_consistent([F(1, 9), F(1)], [F(0), F(1)]), "zero row inconsistent")
    expect(V.ok_col_sums_one([[F(1, 2)], [F(1, 2)]]) and not V.ok_col_sums_one([[F(1, 2)], [F(1, 3)]]), "colsum")
    expect(V.ok_row_sums_one([[F(1, 2), F(1, 2)]]) and not V.ok_row_sums_one([[F(1), F(1)]]), "rowsum")
    expect(V.ok_periodic([1, 2, 1, 2], 2) and not V.ok_periodic([1, 2, 1, 3], 2), "periodic")
    expect(V.ok_subset({1}, {1, 2}) and not V.ok_subset({3}, {1, 2}), "subset")
    expect(V.ok_no_duplicates([1, 2]) and not V.ok_no_duplicates([1, 1]), "duplicates")
    h_mod = {0: F(0), 1: F(1), 2: F(1), 3: F(2)}
    h_sup = {0: F(0), 1: F(1), 2: F(1), 3: F(3)}
    h_dec = {0: F(0), 1: F(2), 2: F(1), 3: F(2)}
    expect(V.ok_submodular(2, h_mod) and not V.ok_submodular(2, h_sup), "submodular boundary")
    expect(V.ok_monotone_set_fn(2, h_mod) and not V.ok_monotone_set_fn(2, {0: F(0), 1: F(1), 2: F(1), 3: F(1, 2)}),
           "monotone")
    expect(V.ok_submodular(2, h_dec), "submodular h_dec")
    # Spectral-point predicate: each defect is detected.
    S, sample = V.Z2, [(0, 2), (3, 0), (1, 1), (1, 0), (0, 0)]
    expect(V.ok_spectral_point(S, V.z2_aug, sample), "augmentation is a spectral point")
    expect(not V.ok_spectral_point(S, lambda x: F(x[0] + x[1] + 1), sample), "phi(0) != 0 refused")
    expect(not V.ok_spectral_point(S, lambda x: F(2 * (x[0] + x[1])), sample), "phi(1) != 1 refused")
    expect(not V.ok_spectral_point(S, lambda x: F(x[0] - x[1]), sample), "negative value refused")
    expect(not V.ok_spectral_point(S, lambda x: F(x[0]), [(0, 1)]), "non-multiplicative refused")
    expect(not V.ok_spectral_point(V.PROD2, lambda x: F(x[0] * x[0]), [(1, 0), (2, 0)]), "non-additive refused")
    mono_bad = V.SemiringModel("rev", 0, 1, lambda x, y: x + y, lambda x, y: x * y, lambda x, y: x >= y)
    expect(not V.ok_spectral_point(mono_bad, F, [0, 1, 2]), "non-monotone refused")


# -----------------------------------------------------------------------------
# 2. Part A validators
# -----------------------------------------------------------------------------

def test_semiring_models() -> None:
    expect(V.Z2.smul(3, (1, 2)) == (3, 6) and V.Z2.pow((0, 1), 3) == (0, 1), "Z2 smul/pow")
    expect_refusal("SEMIRING_SMUL_TYPE", V.Z2.smul, True, (1, 0))
    expect_refusal("SEMIRING_POW_TYPE", V.Z2.pow, (1, 0), F(2))
    expect(V.TRUNC100.mul(V.TRUNC100.smul(2, 10), 10) == 100, "truncation")
    expect(V.PROFILE4.smul(7, V.PROFILE4.one) == (7, 7, 7, 7), "profile smul")


def test_catalytic_soundness() -> None:
    S, X, Y, C = V.Z2, (0, 2), (3, 0), (1, 1)
    sample = [X, Y, C, S.one, S.zero]
    V.check_catalytic_soundness(S, V.z2_aug, X, Y, C, sample)
    expect_refusal("STRASSEN_NOT_SPECTRAL_POINT", V.check_catalytic_soundness,
                   S, lambda x: F(2 * x[0] + 2 * x[1]), X, Y, C, sample)
    expect_refusal("STRASSEN_CAT_PREORDER_FALSE", V.check_catalytic_soundness, S, V.z2_aug, Y, X, C, sample)
    expect_refusal("R5_STRASSEN_ZERO_CATALYST", V.check_catalytic_soundness,
                   V.PROD2, V.prod2_first, (2, 0), (1, 0), (0, 1), [V.PROD2.one, V.PROD2.zero])
    # Final gate: an inconsistent preorder (everything <= everything) on elements outside the sample.
    lax = V.SemiringModel("lax", (0, 0), (1, 1), V.PROD2.add, V.PROD2.mul, lambda x, y: True)
    expect_refusal("STRASSEN_SPECTRAL_VIOLATION", V.check_catalytic_soundness,
                   lax, V.prod2_first, (2, 0), (1, 0), (1, 1), [lax.zero])


def test_strassen_certificate() -> None:
    chk = V.check_strassen_certificate
    S = V.Z2
    good = ((0, 1), (2, 0), (1, 1), (1, 1), (0, 0), (0, 0), 1, 1, [V.z2_aug], 4)
    chk(S, *good)
    expect_refusal("STRASSEN_CERT_TYPE", chk, S, *good[:6], True, 1, [V.z2_aug], 4)
    expect_refusal("STRASSEN_CERT_TYPE", chk, S, *good[:6], 1, F(1), [V.z2_aug], 4)
    expect_refusal("STRASSEN_CERT_RANGE", chk, S, *good[:6], -1, 1, [V.z2_aug], 4)
    expect_refusal("STRASSEN_CERT_RANGE", chk, S, *good[:6], 1, -1, [V.z2_aug], 4)
    expect_refusal("STRASSEN_CERT_EQ_FAIL", chk, S, (0, 1), (2, 0), (1, 1), (1, 1), (0, 1), (0, 0), 1, 1, [], 1)
    # c*2Y + a' = (0,2) + (3,0) = (3,2) = c*3X + a with a' = (3,0) not <= a = (0,2).
    expect_refusal("STRASSEN_CERT_ORDER_FAIL", chk, S, (1, 0), (0, 1), (1, 0), (0, 0), (0, 2), (3, 0), 2, 1, [], 1)
    expect_refusal("STRASSEN_CERT_UNIT_FAIL", chk, S, (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), 1, 1, [], 1)
    expect_refusal("R5_STRASSEN_UNBOUNDED_A_PRIME", chk, V.TRUNC100, 10, 1, 1, 0, 100, 100, 1, 1, [], 1)
    # q = 0 makes the bound a' + w <= 0 fail unless a' + w = 0 (tight boundary).
    expect_refusal("R5_STRASSEN_UNBOUNDED_A_PRIME", chk, S, *good[:6], 1, 0, [], 1)
    # Integer models with deliberately broken orders reach the last two gates.
    lax = V.SemiringModel("lax", 0, 1, lambda x, y: x + y, lambda x, y: x * y,
                          lambda x, y: (x, y) != (6, 12))
    expect_refusal("STRASSEN_CERT_POW_LIFT_FAIL", chk, lax, 3, 6, 1, 0, 0, 0, 1, 1, [], 1)
    lax2 = V.SemiringModel("lax2", 0, 1, lambda x, y: x + y, lambda x, y: x * y, lambda x, y: True)
    expect_refusal("STRASSEN_CERT_SPECTRAL_FAIL", chk, lax2, 3, 5, 1, 0, 0, 1, 1, 1, [F], 1)


def test_amortization() -> None:
    expect(V.amortization_horizon(F(3), F(2), F(4)) == 11, "horizon for (3,2,4)")
    expect(V.amortization_horizon(F(1), F(0), F(5)) == 7, "horizon when y = 0")
    expect_refusal("AMORT_HORIZON_DOMAIN", V.amortization_horizon, F(2), F(2), F(4))

    def bound(x, y, z):
        return lambda n: x ** n <= y ** n * z

    V.check_asymptotic_amortization(F(2), F(2), F(1), bound(F(2), F(2), F(1)), 5)
    V.check_asymptotic_amortization(F(1), F(2), F(1), bound(F(1), F(2), F(1)), 5)
    expect_refusal("AMORT_TYPE", V.check_asymptotic_amortization, 2, F(2), F(1), bound(2, 2, 1), 2)
    expect_refusal("STRASSEN_NEG_SPECTRAL", V.check_asymptotic_amortization,
                   F(-1), F(2), F(1), bound(F(-1), F(2), F(1)), 2)
    # 3^n <= 2^n * 4 holds exactly up to n = 3: n_max = 4 refuses the hypothesis, n_max = 3 the horizon.
    expect_refusal("STRASSEN_AMORT_HYP_FAIL", V.check_asymptotic_amortization, F(3), F(2), F(4), bound(F(3), F(2), F(4)), 4)
    expect_refusal("R5_STRASSEN_FINITE_HORIZON_ONLY", V.check_asymptotic_amortization,
                   F(3), F(2), F(4), bound(F(3), F(2), F(4)), 3)
    expect_refusal("STRASSEN_AMORT_CONCLUSION", V.check_asymptotic_amortization, F(3), F(2), F(4), lambda n: True, 3)


def test_rank_certificate() -> None:
    U, W, Vv, M = V.STRASSEN_U, V.STRASSEN_W, V.STRASSEN_V, V.TEST_MATRICES
    expect(V.check_rank_certificate(U, Vv, W, M) == 7, "Strassen certificate has rank 7")
    naive_u = [[1 if i == a else 0 for i in range(4)] for a in (0, 1, 0, 1, 2, 3, 2, 3)]
    naive_v = [[1 if i == b else 0 for i in range(4)] for b in (0, 2, 1, 3, 0, 2, 1, 3)]
    naive_w = [[1 if t // 2 == k else 0 for t in range(8)] for k in range(4)]
    expect(V.check_rank_certificate(naive_u, naive_v, naive_w, M) == 8, "naive rank-8 certificate")
    expect_refusal("RANK_CERT_SHAPE", V.check_rank_certificate, U, Vv[:6], W, M)
    expect_refusal("RANK_CERT_SHAPE", V.check_rank_certificate, U, Vv, W[:3], M)
    expect_refusal("RANK_CERT_SHAPE", V.check_rank_certificate, [U[0][:3]] + U[1:], Vv, W, M)
    expect_refusal("RANK_CERT_SHAPE", V.check_rank_certificate, U, [Vv[0][:3]] + Vv[1:], W, M)
    expect_refusal("RANK_CERT_SHAPE", V.check_rank_certificate, U, Vv, [W[0][:6]] + W[1:], M)
    expect_refusal("RANK_CERT_TYPE", V.check_rank_certificate, [[F(1), 0, 0, 1]] + U[1:], Vv, W, M)
    expect_refusal("RANK_CERT_TYPE", V.check_rank_certificate, U, Vv, [[True] + W[0][1:]] + W[1:], M)
    w_bad = [row[:] for row in W]
    w_bad[3][5] = 0
    expect_refusal("RANK_CERT_INCORRECT", V.check_rank_certificate, U, Vv, w_bad, M)
    expect(V.strassen_products((1, 2, 3, 4), (5, 6, 7, 8))[0] == 5 * 13, "m1 value")
    expect(V.profile_of_rank(7) == (4, 4, 4, 7) and V.profile_of_rank(3) == (3, 3, 3, 3), "profileOfCert")
    V.check_profile_bound(7, 3)
    V.check_profile_bound(3, 3)


# -----------------------------------------------------------------------------
# 3. Part B-D validators
# -----------------------------------------------------------------------------

def test_chi2() -> None:
    h = F(1, 2)
    expect(V.chi2_div([F(3, 4), F(1, 4)], [h, h]) == F(1, 4), "chi2 value")
    expect_refusal("CHI2_NONPOS_Q", V.chi2_div, [F(1), F(0)], [F(1), F(0)])
    expect_refusal("CHI2_NONPOS_Q", V.chi2_div, [F(1)], [F(-1)])
    expect_refusal("CHI2_DIM", V.chi2_div, [F(1)], [h, h])
    expect_refusal("CHI2_TYPE", V.chi2_div, [1], [F(1)])
    expect_refusal("CHI2_TYPE", V.chi2_div, [F(1)], [1])
    expect(V.chi2_div_zero_rows([F(1), F(0)], [h, F(0)]) == F(1, 2), "zero-row divergence skips 0/0")
    expect_refusal("CHI2_ZERO_MASS_ROW_INCONSISTENT", V.chi2_div_zero_rows, [F(1), F(1, 9)], [h, F(0)])
    expect_refusal("CHI2_NEG_Q", V.chi2_div_zero_rows, [F(1)], [F(-1, 9)])
    expect_refusal("CHI2_DIM", V.chi2_div_zero_rows, [F(1)], [h, h])
    expect_refusal("CHI2_TYPE", V.chi2_div_zero_rows, [1], [h])
    expect_refusal("CHI2_TYPE", V.chi2_div_zero_rows, [h], [1])

    K = [[F(1, 4), h], [F(3, 4), h], [F(0), F(0)]]
    p, q = [F(4, 5), F(1, 5)], [F(1, 3), F(2, 3)]
    expect(V.check_chi2_dpi(K, p, q) > 0, "zero-row channel loses information")
    expect_refusal("CHI2_DROP_NEEDS_POS_KQ", V.chi2_dpi_drop_exact, K, p, q)
    K_id = [[F(1), F(0)], [F(0), F(1)]]
    expect(V.check_chi2_dpi(K_id, p, q) == 0, "identity: zero drop (tight DPI)")
    expect(V.chi2_dpi_drop_exact(K_id, p, q) == 0, "identity exact drop")
    expect_refusal("CHI2_Q_NOT_POS", V.check_chi2_dpi, K_id, p, [F(1), F(0)])
    expect_refusal("CHI2_DIM", V.check_chi2_dpi, K_id, [F(1)], q)
    expect_refusal("CHI2_DIM", V.check_chi2_dpi, K_id, p, [F(1)])
    expect_refusal("CHI2_TYPE", V.check_chi2_dpi, K_id, [1, F(0)], q)
    expect_refusal("CHI2_TYPE", V.check_chi2_dpi, K_id, p, [1, F(1)])
    expect_refusal("CHANNEL_SHAPE", V.validate_col_stochastic, [[F(1)], []])
    expect_refusal("CHANNEL_SHAPE", V.validate_col_stochastic, ((F(1),),))
    expect_refusal("CHANNEL_TYPE", V.validate_col_stochastic, [[1]])
    expect_refusal("R5_CHI2_NEGATIVE_ENTRY_UNIT_COLSUM", V.validate_col_stochastic, [[F(-1, 100)], [F(101, 100)]])
    expect_refusal("R5_CHI2_NON_STOCHASTIC_COLSUM", V.validate_col_stochastic, [[h], [F(1, 2) + F(1, 1000)]])


def test_polymatroid() -> None:
    h = V.linear_rank_polymatroid(V.SUBSPACES_STRICT)
    V.validate_polymatroid(6, h)
    expect(V.fibring_terms(h)[3] == 1, "strict fibring drop I = 1")
    expect_refusal("POLYMATROID_TYPE", V.validate_polymatroid, True, {0: F(0), 1: F(1)})
    expect_refusal("POLYMATROID_DOMAIN", V.validate_polymatroid, 1, {0: F(0)})
    expect_refusal("POLYMATROID_TYPE", V.validate_polymatroid, 1, {0: F(0), 1: 1})
    expect_refusal("POLYMATROID_EMPTY", V.validate_polymatroid, 1, {0: F(1, 9), 1: F(1)})
    expect_refusal("POLYMATROID_MONO", V.validate_polymatroid, 1, {0: F(0), 1: F(-1, 9)})
    expect_refusal("R5_POLYMATROID_NON_SUBMODULAR", V.validate_polymatroid, 2, {0: F(0), 1: F(1), 2: F(1), 3: F(3)})
    expect(V.rref_rank_q([]) == 0 and V.rref_rank_q([(1, 1), (2, 2)]) == 1, "rref rank")
    expect_refusal("RREF_INT_TYPE", V.rref_rank_q, [(F(1), 0)])
    expect(all(V.lean_closed_form_rank(m) == h[m] for m in range(64)), "closed form")


def test_depolarizing() -> None:
    V.validate_depolarizing(4, F(1))
    V.validate_depolarizing(2, F(1, 10**6))
    expect_refusal("DEPOL_TYPE", V.depol_matrix, True, F(1, 2))
    expect_refusal("DEPOL_DIM", V.depol_matrix, 0, F(1, 2))
    expect_refusal("DEPOL_TYPE", V.depol_matrix, 2, 1)
    expect_refusal("DEPOL_GAMMA_RANGE", V.validate_depolarizing, 3, F(-1, 10**6))
    expect_refusal("DEPOL_GAMMA_RANGE", V.validate_depolarizing, 3, F(1) + F(1, 10**6))
    expect_refusal("R5_CHANNEL_NO_STRICT_CONTRACTION", V.validate_depolarizing, 3, F(0))
    expect_refusal("PARTC_DEPOL_PROBE", V.validate_depolarizing, 1, F(1, 2))
    expect(V.perm_matrix([1, 0]) == [[F(0), F(1)], [F(1), F(0)]], "perm matrix")


def test_bet_tree() -> None:
    one = F(1)
    mart = {"wealth": one, "children": [(F(1, 2), {"wealth": F(2)}), (F(1, 2), {"wealth": F(0)})]}
    expect(V.check_ville_bound(mart, one, F(2)) == F(1, 2), "martingale is tight at T = 2")
    expect_refusal("BETTREE_WEALTH_TYPE", V.validate_supermartingale, {"wealth": 1}, one)
    expect_refusal("BETTREE_Z_TYPE", V.validate_supermartingale, {"wealth": one}, 1)
    expect_refusal("BETTREE_NEG_WEALTH", V.validate_supermartingale, {"wealth": F(-1, 9)}, one)
    expect_refusal("BETTREE_ROOT_EXCEEDS_Z", V.validate_supermartingale, {"wealth": one + F(1, 9)}, one)
    expect_refusal("BETTREE_P_TYPE", V.validate_supermartingale, {"wealth": one, "children": [(1, {"wealth": one})]}, one)
    expect_refusal("BETTREE_NEG_WEIGHT", V.validate_supermartingale,
                   {"wealth": one, "children": [(F(-1), {"wealth": one}), (F(2), {"wealth": F(0)})]}, one)
    expect_refusal("BETTREE_WEIGHT_SUM", V.validate_supermartingale,
                   {"wealth": one, "children": [(F(1, 2), {"wealth": one})]}, one)
    expect_refusal("R5_BETTREE_SUBMARTINGALE_VIOLATION", V.validate_supermartingale,
                   {"wealth": one, "children": [(F(1, 2), {"wealth": F(2) + F(1, 9)}), (F(1, 2), {"wealth": F(0)})]}, one)
    expect_refusal("BETTREE_T_TYPE", V.check_ville_bound, mart, one, 2)
    expect_refusal("BETTREE_T_POS", V.check_ville_bound, mart, one, F(0))
    expect(V.hit_prob({"wealth": one}, one) == 1 and V.stopped_expect({"wealth": one}, F(2)) == 1, "leaf")


def test_recurrences() -> None:
    seq3 = V.recurrence([1, 1], [F(2), F(-1)], 9)
    V.validate_period3(seq3)
    V.validate_period3([F(0)] * 6)
    expect(V.hankel3_det([F(v) for v in (1, 0, 0, 1, 2)], 0) == -1, "hankel value")
    expect_refusal("DSI_LEN", V.validate_period3, seq3[:5])
    expect_refusal("DSI_TYPE", V.validate_period3, [1] * 6)
    bumped = seq3[:-1] + [seq3[-1] + F(1, 10**6)]
    expect_refusal("R5_DSI_NONPERIODIC_SURROGATE", V.validate_period3, bumped)
    expect(not V.ok_periodic(V.recurrence([1, 2], [F(1), F(0)], 6), 2), "repeated root -1 is not periodic")


def test_suites_run() -> None:
    expect(V.verify_part_a() == {"part_a_checks": 17}, "part A")
    expect(V.verify_part_b() == {"part_b_checks": 8}, "part B")
    expect(V.verify_part_c() == {"part_c_checks": 20}, "part C")
    expect(V.verify_part_d() == {"part_d_checks": 12}, "part D")
    codes = V.verify_r5_must_fail_controls()
    expect(len(codes) == 9 and len(set(codes)) == 9 and all(c.startswith("R5_") for c in codes), "nine R5 codes")


# -----------------------------------------------------------------------------
# 4. Lean static audit
# -----------------------------------------------------------------------------

def test_lean_stripper() -> None:
    strip = V.strip_lean_comments_and_strings
    expect(strip("a /- x /- y -/ z -/ b") == "a" + " " * 19 + "b", "nested block comment")
    expect(strip("a /-- doc\n -/ b") == "a" + " " * 8 + "\n" + " " * 4 + "b", "doc comment keeps newline")
    expect(strip("a -- c\nb") == "a" + " " * 5 + "\nb", "line comment")
    expect(strip('x "s -- /- \\" q" y') == "x" + " " * 16 + "y", "string with escapes and comment markers")
    expect(strip("f '\"' h' a'.b") == "f" + " " * 5 + "h' a'.b", "char literal vs primed identifiers")
    expect(strip("'x'") == "   ", "char literal at start")
    expect(strip("x '") == "x '", "lone quote kept")
    expect_refusal("LEAN_UNTERMINATED_COMMENT", strip, "a /- b /- c -/")
    expect_refusal("LEAN_UNTERMINATED_STRING", strip, 'a "b')
    expect_refusal("LEAN_UNTERMINATED_STRING", strip, 'a "b\\"')


def test_banned_tokens() -> None:
    V.scan_banned_lean("#print axioms Foo.bar\ntheorem t : True := trivial\n", "ok")
    banned = ["sor" + "ry", "adm" + "it", "ax" + "iom foo : True", "native_" + "decide", "un" + "safe def",
              "@[implemented_" + "by x] def", "@[ext" + "ern \"c\"] def", "opa" + "que x : Nat", "part" + "ial def f",
              "mac" + "ro \"x\" : term => `(1)", "el" + "ab \"x\" : term => pure", "Class" + "ical.em p",
              "Lean.ofReduce" + "Bool", "Lean.trust" + "Compiler", "by_" + "cases h : p", "by_" + "contra h",
              "Int.le_" + "total a b", "import Math" + "lib", "import Le" + "an.Elab"]
    for tok in banned:
        expect_refusal("LEAN_BANNED_TOKEN", V.scan_banned_lean, "theorem t := by\n  " + tok + "\n", tok)
    V.scan_banned_lean(V.strip_lean_comments_and_strings("-- sor" + "ry\n/- ax" + "iom -/\n\"by_" + "cases\""), "comments")


def test_decl_parser() -> None:
    code = "\n".join([
        "namespace A", "def f : Nat := 1", "private theorem g : True := trivial", "section",
        "@[simp] theorem h : True := trivial", "protected theorem B.k : True := trivial", "end",
        "instance instFoo : Inhabited Nat := ⟨0⟩", "  theorem indented : True := trivial", "abbrev T := Nat",
        "end A", "theorem top : True := trivial",
    ])
    decls = V.parse_lean_decls(code)
    expect(decls == [("def", "A.f", False), ("theorem", "A.g", True), ("theorem", "A.h", False),
                     ("theorem", "A.B.k", False), ("instance", "A.instFoo", False), ("abbrev", "A.T", False),
                     ("theorem", "top", False)], f"decls {decls}")
    expect_refusal("LEAN_ANONYMOUS_DECL", V.parse_lean_decls, "instance : Inhabited Nat := ⟨0⟩")
    expect_refusal("LEAN_UNBALANCED_END", V.parse_lean_decls, "end A")
    expect_refusal("LEAN_UNBALANCED_END", V.parse_lean_decls, "namespace A\nend B")
    expect_refusal("LEAN_UNBALANCED_END", V.parse_lean_decls, "namespace A")
    text = V.render_verify_axioms([("M", decls)])
    expect(V.expected_axiom_targets(text) == ["A.f", "A.h", "A.B.k", "A.instFoo", "A.T", "top"], "render roundtrip")
    expect(V.SPDX in text and "import StrassenSpectrumDSI" in text, "render header")


# -----------------------------------------------------------------------------
# 5. Fixture bundles: hygiene, receipt binding, live pipeline with a fake runner
# -----------------------------------------------------------------------------

def make_bundle(tmp: Path) -> None:
    for rel in V.bundle_files(HERE):
        dst = tmp / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / rel, dst)
    write_receipt(tmp)


def write_receipt(root: Path) -> None:
    text = "<!-- " + V.SPDX + " -->\n# Receipt\n\n" + V.render_manifest_table(V.compute_manifest(root))
    (root / V.RECEIPT_NAME).write_text(text, encoding="utf-8", newline="")


def edit(path: Path, old: str, new: str) -> None:
    text = path.read_text(encoding="utf-8")
    expect(old in text, f"fixture anchor missing in {path.name}: {old!r}")
    path.write_text(text.replace(old, new, 1), encoding="utf-8", newline="")


def append(path: Path, extra: str) -> None:
    with open(path, "a", encoding="utf-8", newline="") as fh:
        fh.write(extra)


def hygiene_case(mutate, code: str) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        make_bundle(root)
        mutate(root)
        expect_refusal(code, V.verify_bundle_hygiene, root)


LEAN_MOD = "StrassenSpectrumDSI/RatQ.lean"


def test_hygiene() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        make_bundle(root)
        res = V.verify_bundle_hygiene(root)
        expect(res["lean_files"] == 7 and res["exported_declarations"] == res["audited_declarations"], "baseline")
        expect(res["exported_theorems"] == 197 and res["exported_declarations"] == 292, f"counts {res}")
        expect(res["private_declarations"] == 11 and res["files_scanned"] == 15, f"counts {res}")
        append(root / LEAN_MOD, "\n-- a comment mentioning sor" + "ry and ax" + "iom is fine\n")
        V.verify_bundle_hygiene(root)

    hygiene_case(lambda r: edit(r / "lake-manifest.json", '"packages": []', '"packages": [{"name": "x"}]'),
                 "HYGIENE_PURE_INIT_MANIFEST")
    hygiene_case(lambda r: edit(r / "lake-manifest.json", '"name": "StrassenSpectrumDSI"', '"name": "Other"'),
                 "HYGIENE_MANIFEST_NAME")
    hygiene_case(lambda r: edit(r / "lake-manifest.json", '"packages": []', '"packages": [], "packages": []'),
                 "HYGIENE_JSON_DUPLICATE_KEY")
    hygiene_case(lambda r: edit(r / "lean-toolchain", "v4.36.0", "v4.35.0"), "HYGIENE_TOOLCHAIN")
    hygiene_case(lambda r: append(r / LEAN_MOD, "\r\n"), "HYGIENE_CRLF")
    hygiene_case(lambda r: (r / "notes.bin").write_bytes(b"\xff\xfe"), "HYGIENE_UNEXPECTED_FILE")
    hygiene_case(lambda r: (r / "extra.md").write_bytes(b"<!-- " + V.SPDX.encode() + b" -->\n\xff\n"), "HYGIENE_NOT_UTF8")
    hygiene_case(lambda r: os.symlink(r / "LICENSE", r / "link.md"), "HYGIENE_SYMLINK")
    for needle in ("/ho" + "me/user/x", "/Us" + "ers/user/x", "/ro" + "ot/x", "$HO" + "ME/x", "~" + "/x"):
        hygiene_case(lambda r, needle=needle: append(r / "ATTRIBUTION.md", needle + "\n"), "HYGIENE_LEAK")
    hygiene_case(lambda r: append(r / V.RECEIPT_NAME, "/ho" + "me/user\n"), "HYGIENE_LEAK")
    hygiene_case(lambda r: edit(r / V.RECEIPT_NAME, V.SPDX, "license"), "HYGIENE_SPDX")
    hygiene_case(lambda r: edit(r / "lakefile.toml", "# " + V.SPDX + "\n", ""), "HYGIENE_SPDX")
    hygiene_case(lambda r: edit(r / "ATTRIBUTION.md", V.SPDX, "license"), "HYGIENE_SPDX")
    hygiene_case(lambda r: (r / LEAN_MOD).unlink(), "HYGIENE_LEAN_FILE_SET")
    hygiene_case(lambda r: (r / "Extra.lean").write_text("/-\n" + V.SPDX + "\n-/\n", encoding="utf-8"),
                 "HYGIENE_LEAN_FILE_SET")
    hygiene_case(lambda r: append(r / LEAN_MOD, "\ntheorem t : 1 = 1 := by sor" + "ry\n"), "LEAN_BANNED_TOKEN")
    hygiene_case(lambda r: append(r / "VerifyAxioms.lean", "\n#print axioms Bogus.name\n"),
                 "LEAN_VERIFY_AXIOMS_COVERAGE")
    hygiene_case(lambda r: edit(r / "VerifyAxioms.lean", "#print axioms StrassenSpectrumDSI.RatQ.le_total\n", ""),
                 "LEAN_VERIFY_AXIOMS_COVERAGE")
    hygiene_case(lambda r: append(r / "VerifyAxioms.lean", "#print axioms StrassenSpectrumDSI.RatQ.le_total\n"),
                 "LEAN_VERIFY_AXIOMS_DUPLICATE")
    hygiene_case(lambda r: edit(r / LEAN_MOD, "\nend RatQ\n", "\ntheorem le_refl : True := trivial\nend RatQ\n"),
                 "LEAN_DUPLICATE_DECL")
    hygiene_case(lambda r: edit(r / LEAN_MOD, "instance instDecidableLt", "instance"), "LEAN_ANONYMOUS_DECL")


def test_read_text_strict() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp) / "x.md"
        p.write_bytes(b"ok\n")
        expect(V.read_text_strict(p, "x") == "ok\n", "utf-8 read")
        p.write_bytes(b"\xc3\x28")
        expect_refusal("HYGIENE_NOT_UTF8", V.read_text_strict, p, "x")
        p.write_bytes(b"a\rb")
        expect_refusal("HYGIENE_CRLF", V.read_text_strict, p, "x")
    expect(V.json_pairs_no_duplicates([("a", 1)]) == {"a": 1}, "json pairs")
    expect_refusal("HYGIENE_JSON_DUPLICATE_KEY", V.json_pairs_no_duplicates, [("a", 1), ("a", 2)])


def test_receipt_binding() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        make_bundle(root)
        expect(V.check_receipt_manifest(root) == 14, "14 files pinned")
        files = V.bundle_files(root)
        expect(V.RECEIPT_NAME not in files and "LICENSE" in files and "lean-toolchain" in files, "file set")
        append(root / "ATTRIBUTION.md", "edit\n")
        expect_refusal("RECEIPT_HASH_MISMATCH", V.check_receipt_manifest, root)
        write_receipt(root)
        V.check_receipt_manifest(root)
        append(root / V.RECEIPT_NAME, "| `ghost.md` | `" + "0" * 64 + "` |\n")
        expect_refusal("RECEIPT_FILE_SET", V.check_receipt_manifest, root)
        write_receipt(root)
        row = "| `LICENSE` | `" + V.sha256_file(root / "LICENSE") + "` |\n"
        append(root / V.RECEIPT_NAME, row)
        expect_refusal("RECEIPT_DUPLICATE_ROW", V.check_receipt_manifest, root)
        (root / V.RECEIPT_NAME).unlink()
        expect_refusal("RECEIPT_MISSING", V.check_receipt_manifest, root)
        (root / "__pycache__").mkdir()
        (root / "__pycache__" / "x.pyc").write_bytes(b"\x00")
        expect("__pycache__/x.pyc" not in V.bundle_files(root), "pycache excluded")


GOOD_AXIOMS = ("'A.a' depends on axioms: [propext, Quot.sound]\n"
               "'A.b' depends on axioms: [propext]\n"
               "'A.c' does not depend on any axioms\n"
               "'A.d' depends on axioms: [propext,\n Quot.sound]\n")


def test_axiom_audit() -> None:
    names = ["A.a", "A.b", "A.c", "A.d"]
    parsed = V.parse_axiom_output(GOOD_AXIOMS)
    expect(parsed == {"A.a": {"propext", "Quot.sound"}, "A.b": {"propext"}, "A.c": set(),
                      "A.d": {"propext", "Quot.sound"}}, f"parse {parsed}")
    hist = V.check_axiom_audit(0, GOOD_AXIOMS, names)
    expect(hist == {"[propext, Quot.sound]": 2, "[propext]": 1, "[]": 1}, f"histogram {hist}")
    expect_refusal("LIVE_LEAN_RC", V.check_axiom_audit, 1, GOOD_AXIOMS, names)
    expect_refusal("AXIOM_SET_MISMATCH", V.check_axiom_audit, 0, GOOD_AXIOMS, names + ["A.e"])
    expect_refusal("AXIOM_SET_MISMATCH", V.check_axiom_audit, 0, GOOD_AXIOMS, names[:3])
    for bad_ax in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Foo.myAxiom"):
        out = GOOD_AXIOMS + f"'A.e' depends on axioms: [propext,\n {bad_ax},\n Quot.sound]\n"
        expect_refusal("FORBIDDEN_AXIOM", V.check_axiom_audit, 0, out, names + ["A.e"])
    expect_refusal("AXIOM_UNPARSED_LINE", V.parse_axiom_output, "error: unknown constant\n")
    expect_refusal("AXIOM_UNPARSED_LINE", V.parse_axiom_output, "'A.a' depends on nothing\n")
    expect_refusal("AXIOM_DUPLICATE_LINE", V.parse_axiom_output, GOOD_AXIOMS + "'A.c' does not depend on any axioms\n")
    expect_refusal("AXIOM_DUPLICATE_LINE", V.parse_axiom_output, GOOD_AXIOMS + "'A.a' depends on axioms: [propext]\n")
    V.check_lake_build(0, "Build completed successfully (14 jobs).\n")
    expect_refusal("LEAN_BUILD_RC", V.check_lake_build, 1, "")
    expect_refusal("LEAN_BUILD_DIAGNOSTICS", V.check_lake_build, 0, "warning: unused variable\n")
    expect_refusal("LEAN_BUILD_DIAGNOSTICS", V.check_lake_build, 0, "error: x\n")


def fake_runner(axiom_text: str, build_text: str = "Build completed successfully.\n"):
    calls: list[list[str]] = []

    def runner(cmd, cwd, timeout):
        calls.append(list(cmd))
        return (0, build_text) if cmd == ["lake", "build"] else (0, axiom_text)
    return runner, calls


def test_live_pipeline() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        make_bundle(root)
        names = V.expected_axiom_targets((root / "VerifyAxioms.lean").read_text(encoding="utf-8"))
        good = "".join(f"'{n}' depends on axioms: [propext, Quot.sound]\n" for n in names)
        runner, calls = fake_runner(good)
        summary = V.build_summary(root, True, runner)
        expect(summary["status"] == "PASS", "live run reports PASS")
        expect(calls == [["lake", "build"], ["lake", "env", "lean", "VerifyAxioms.lean"]], f"build first {calls}")
        expect(summary["lean_live"]["axiom_lines_verified"] == 292, "292 axiom lines")
        expect(summary["r5_must_fail_count"] == 9 and summary["receipt_sha256_files_verified"] == 14, "summary")
        static = V.build_summary(root, False, runner)
        expect(static["status"] == "STATIC_ONLY_UNVERIFIED" and static["lean_live"] == "SKIPPED", "static never PASS")
        runner_w, _ = fake_runner(good, "⚠ [3/14] Built X\nwarning: declaration uses 'sorry'\n")
        expect_refusal("LEAN_BUILD_DIAGNOSTICS", V.build_summary, root, True, runner_w)
        runner_c, _ = fake_runner(good.replace("[propext, Quot.sound]", "[propext, Classical.choice, Quot.sound]", 1))
        expect_refusal("FORBIDDEN_AXIOM", V.build_summary, root, True, runner_c)
        runner_m, _ = fake_runner(good.split("\n", 1)[1])
        expect_refusal("AXIOM_SET_MISMATCH", V.build_summary, root, True, runner_m)


# -----------------------------------------------------------------------------
# 6. Gate injection
# -----------------------------------------------------------------------------

def _lean_text() -> str:
    return (HERE / LEAN_MOD).read_text(encoding="utf-8")


def suite_args(fixture: Path) -> dict[str, tuple[tuple, dict]]:
    z2_sample = [(0, 2), (3, 0), (1, 1), (1, 0), (0, 0)]
    K = [[F(1, 2), F(1, 3), F(1, 5)], [F(1, 2), F(2, 3), F(4, 5)]]
    p, q = [F(7, 10), F(1, 5), F(1, 10)], [F(1, 4), F(1, 2), F(1, 4)]
    h6 = V.linear_rank_polymatroid(V.SUBSPACES_STRICT)
    tree = {"wealth": F(1), "children": [(F(1, 2), {"wealth": F(3, 2)}), (F(1, 2), {"wealth": F(1, 2)})]}
    tmpfile = fixture / "ATTRIBUTION.md"

    def raise_a():
        raise V.VerificationError("A", "probe")

    return {
        "expect_must_fail": (("A", raise_a), {}),
        "check_catalytic_soundness": ((V.Z2, V.z2_aug, (0, 2), (3, 0), (1, 1), z2_sample), {}),
        "check_strassen_certificate": ((V.Z2, (0, 1), (2, 0), (1, 1), (1, 1), (0, 0), (0, 0), 1, 1, [V.z2_aug], 3), {}),
        "amortization_horizon": ((F(3), F(2), F(4)), {}),
        "check_asymptotic_amortization": ((F(2), F(2), F(1), lambda n: True, 3), {}),
        "check_rank_certificate": ((V.STRASSEN_U, V.STRASSEN_V, V.STRASSEN_W, V.TEST_MATRICES[:2]), {}),
        "check_profile_bound": ((7, 2), {}),
        "verify_part_a": ((), {}),
        "validate_col_stochastic": ((K,), {}),
        "chi2_div": ((p, q), {}),
        "chi2_div_zero_rows": (([F(1), F(0)], [F(1, 2), F(0)]), {}),
        "chi2_dpi_drop_exact": ((K, p, q), {}),
        "check_chi2_dpi": ((K, p, q), {}),
        "validate_polymatroid": ((6, h6), {}),
        "verify_part_b": ((), {}),
        "depol_matrix": ((3, F(1, 2)), {}),
        "validate_depolarizing": ((3, F(1, 2)), {}),
        "verify_part_c": ((), {}),
        "validate_supermartingale": ((tree, F(1)), {}),
        "check_ville_bound": ((tree, F(1), F(3, 2)), {}),
        "validate_period3": ((V.recurrence([1, 1], [F(2), F(-1)], 8),), {}),
        "verify_part_d": ((), {}),
        "verify_r5_must_fail_controls": ((), {}),
        "strip_lean_comments_and_strings": (('a /- b -/ "c" d',), {}),
        "scan_banned_lean": (("theorem t : True := trivial",), {"label": "x"}),
        "parse_lean_decls": (("namespace A\nsection\ndef f := 1\nend\nend A\n",), {}),
        "read_text_strict": ((tmpfile, "x"), {}),
        "parse_receipt_manifest": (((fixture / V.RECEIPT_NAME).read_text(encoding="utf-8"),), {}),
        "check_receipt_manifest": ((fixture,), {}),
        "json_pairs_no_duplicates": (([("a", 1)],), {}),
        "verify_bundle_hygiene": ((fixture,), {}),
        "check_lake_build": ((0, "ok"), {}),
        "axiom_records": ((GOOD_AXIOMS,), {}),
        "parse_axiom_output": ((GOOD_AXIOMS,), {}),
        "check_axiom_audit": ((0, GOOD_AXIOMS, ["A.a", "A.b", "A.c", "A.d"]), {}),
    }


# Number of distinct gated call sites per function, by predicate (pinned against the source).
GATE_MANIFEST: dict[str, dict[str, int]] = {
    'expect_must_fail': {'ok_eq': 1},
    'check_catalytic_soundness': {'ok_le': 1, 'ok_lt': 1, 'ok_spectral_point': 1, 'ok_sr_le': 1},
    'check_strassen_certificate': {'ok_at_least': 2, 'ok_eq': 1, 'ok_le': 1, 'ok_sr_le': 4},
    'amortization_horizon': {'ok_le': 1, 'ok_lt': 2},
    'check_asymptotic_amortization': {'ok_all_nonneg': 1, 'ok_le': 1, 'ok_true': 2},
    'check_rank_certificate': {'ok_eq': 6},
    'check_profile_bound': {'ok_le': 1, 'ok_spectral_point': 1, 'ok_sr_le': 1},
    'verify_part_a': {'ok_eq': 4, 'ok_sr_le': 4},
    'validate_col_stochastic': {'ok_col_sums_one': 1, 'ok_matrix_nonneg': 1, 'ok_rectangular': 1},
    'chi2_div': {'ok_all_pos': 1, 'ok_same_len': 1},
    'chi2_div_zero_rows': {'ok_all_nonneg': 1, 'ok_same_len': 1, 'ok_zero_rows_consistent': 1},
    'chi2_dpi_drop_exact': {'ok_all_pos': 1},
    'check_chi2_dpi': {'ok_all_pos': 1, 'ok_eq': 3, 'ok_le': 1},
    'validate_polymatroid': {'ok_eq': 2, 'ok_monotone_set_fn': 1, 'ok_submodular': 1},
    'verify_part_b': {'ok_eq': 10, 'ok_lt': 4},
    'depol_matrix': {'ok_at_least': 1},
    'validate_depolarizing': {'ok_eq': 1, 'ok_lt': 2, 'ok_row_sums_one': 1, 'ok_unit_interval': 1, 'ok_vec_eq': 2},
    'verify_part_c': {'ok_eq': 12, 'ok_lt': 2, 'ok_row_sums_one': 1, 'ok_vec_eq': 5},
    'validate_supermartingale': {'ok_all_nonneg': 1, 'ok_eq': 1, 'ok_le': 3},
    'check_ville_bound': {'ok_le': 3, 'ok_lt': 1},
    'validate_period3': {'ok_at_least': 1, 'ok_eq': 1, 'ok_periodic': 1, 'ok_vec_eq': 1},
    'verify_part_d': {'ok_eq': 1, 'ok_periodic': 6},
    'verify_r5_must_fail_controls': {'ok_col_sums_one': 2, 'ok_eq': 5, 'ok_lt': 5, 'ok_matrix_nonneg': 1, 'ok_monotone_set_fn': 1,
                                     'ok_row_sums_one': 1, 'ok_spectral_point': 1, 'ok_sr_le': 3, 'ok_vec_eq': 3},
    'strip_lean_comments_and_strings': {'ok_eq': 1, 'ok_true': 1},
    'scan_banned_lean': {'ok_no_match': 1},
    'parse_lean_decls': {'ok_at_least': 2, 'ok_eq': 2},
    'read_text_strict': {'ok_eq': 1},
    'parse_receipt_manifest': {'ok_no_duplicates': 1},
    'check_receipt_manifest': {'ok_eq': 2, 'ok_true': 1},
    'json_pairs_no_duplicates': {'ok_no_duplicates': 1},
    'verify_bundle_hygiene': {'ok_eq': 5, 'ok_no_duplicates': 2, 'ok_no_match': 1, 'ok_true': 3},
    'check_lake_build': {'ok_eq': 1, 'ok_no_match': 1},
    'axiom_records': {'ok_true': 1},
    'parse_axiom_output': {'ok_true': 2},
    'check_axiom_audit': {'ok_eq': 2, 'ok_subset': 1},
}


def run_with_hook(name: str, args: tuple, kwargs: dict, hook):
    preds = [n for n in dir(V) if n.startswith("ok_") and callable(getattr(V, n))]
    originals = {n: getattr(V, n) for n in preds}

    def wrap(pred, orig):
        def wrapper(*a, **k):
            frame = sys._getframe(1)
            res = orig(*a, **k)
            return hook(pred, frame.f_lineno, res) if frame.f_code.co_name == name else res
        return wrapper

    for n in preds:
        setattr(V, n, wrap(n, originals[n]))
    try:
        return getattr(V, name)(*args, **kwargs)
    finally:
        for n in preds:
            setattr(V, n, originals[n])


def discover_sites(name: str, args: tuple, kwargs: dict) -> list[tuple[str, int]]:
    sites: list[tuple[str, int]] = []

    def record(pred, line, res):
        sites.extend([] if (pred, line) in sites else [(pred, line)])
        return res

    run_with_hook(name, args, kwargs, record)
    return sites


def gated_functions_in_source() -> dict[str, int]:
    """Function name -> number of `require(...)` calls whose first argument is an ok_* gate.

    Also checks that EVERY `require` call in the verifier is gated by an `ok_*` predicate.
    """
    tree = ast.parse((HERE / "verify_strassen_spectrum_dsi.py").read_text(encoding="utf-8"))
    counts: dict[str, int] = {}
    for fn in [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)]:
        for node in ast.walk(fn):
            is_req = isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "require"
            arg0 = node.args[0] if is_req and node.args else None
            n_gates = 0 if arg0 is None else sum(1 for sub in ast.walk(arg0)
                                                 if isinstance(sub, ast.Name) and sub.id.startswith("ok_"))
            expect(not is_req or n_gates > 0, f"ungated require in {fn.name} at line {getattr(node, 'lineno', '?')}")
            counts[fn.name] = counts.get(fn.name, 0) + n_gates
    return {k: v for k, v in counts.items() if v > 0}


def test_gate_injection() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        fixture = Path(tmp)
        make_bundle(fixture)
        suites = suite_args(fixture)
        source_gated = gated_functions_in_source()
        expect(set(source_gated) == set(suites), f"gated functions not covered: {set(source_gated) ^ set(suites)}")
        expect(set(GATE_MANIFEST) == set(suites), "GATE_MANIFEST covers every gated function")
        for name, (args, kwargs) in suites.items():
            sites = discover_sites(name, args, kwargs)
            counts = dict(Counter(pred for pred, _ in sites))
            expect(counts == GATE_MANIFEST[name], f"{name}: gate manifest mismatch {counts}")
            expect(len(sites) == source_gated[name], f"{name}: {len(sites)} sites run vs {source_gated[name]} in source")
            for site in sites:
                def invert(pred, line, res, site=site):
                    return (not res) if (pred, line) == site else res
                try:
                    run_with_hook(name, args, kwargs, invert)
                except V.VerificationError:
                    continue
                raise TestFailure(f"{name}: inverted gate {site} did not refuse")


def main() -> None:
    tests = [test_primitives, test_predicates, test_semiring_models, test_catalytic_soundness,
             test_strassen_certificate, test_amortization, test_rank_certificate, test_chi2, test_polymatroid,
             test_depolarizing, test_bet_tree, test_recurrences, test_suites_run, test_lean_stripper,
             test_banned_tokens, test_decl_parser, test_hygiene, test_read_text_strict, test_receipt_binding,
             test_axiom_audit, test_live_pipeline, test_gate_injection]
    for t in tests:
        t()
    print(f"OK: {len(tests)} test groups passed")


if __name__ == "__main__":
    main()
