#!/usr/bin/env python3
"""Adversarial mutation suite (>=18 mutants) for the qLDPC Z-torsion audit
and CHALICE / ZenMargin / Wilkinson-tube exact-operator bridge.

Zero floats, zero bare asserts, passes byte-identically under:
  python3 -I -B tests/test_mutations.py
  python3 -I -O -B tests/test_mutations.py
  python3 -I -B -W error tests/test_mutations.py
"""

from __future__ import annotations

import copy
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
import tempfile

_STUDY_ROOT = Path(__file__).resolve().parent.parent
_PY_DIR = _STUDY_ROOT / "python"
if str(_PY_DIR) not in sys.path:
    sys.path.insert(0, str(_PY_DIR))

import hnf_modular_oracle as oracle
import margin_stability_bridge as bridge
import qldpc_specs as specs
import verify_all as vall
import z_snf_torsion_audit as audit


class MutationSuiteError(RuntimeError):
    """Raised when an adversarial mutant survives or a baseline check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise MutationSuiteError(msg)


def expect_raises(fn, exc_types, label: str) -> None:
    try:
        fn()
    except exc_types:
        return
    raise MutationSuiteError(f"MUTANT SURVIVED ({label}): expected {exc_types}")


def run_all_mutations() -> int:
    killed = 0

    # Baseline small code record for targeted tamper tests: GB_24_2_6 (tor=[8], k_q=0, k_f2=2)
    gb24_spec = next(sp for sp in specs.CATALOG_2BGA if sp.name == "GB_24_2_6")
    gb24_rec = audit.audit_single_code(gb24_spec, verify_small_dist=True)
    # Baseline non-abelian separation witness: D_12 with Tor(H_0)=[], Tor(H_1)=[3]
    d12_spec = specs.TORSION_ASYM_WITNESSES[0]
    d12_rec = audit.audit_single_code(d12_spec, verify_small_dist=True)

    # M01: Chain identity violation (flip sign in d1 so d1 @ d2 != 0)
    def m01() -> None:
        G = specs.build_group(gb24_spec.family, gb24_spec.params)
        d1, d2 = specs.build_chain_z(G, gb24_spec.sa, gb24_spec.sb)
        d1[0][0] += 2
        audit.verify_chain_identity_z(d1, d2)

    expect_raises(m01, audit.AuditError, "M01_chain_identity")
    killed += 1

    # M02: Oracle catches tampered prime-power exponent (change Z/8 -> Z/4 in ed_h0!)
    #      Note: F_2 rank CANNOT distinguish Z/8 from Z/4 — ONLY Z/2^eZ prime-power oracle catches this!
    def m02() -> None:
        bad = copy.deepcopy(gb24_rec)
        bad["tor_h0"] = [4]
        bad["ed_h0"] = [4]
        oracle.verify_code_against_oracle(bad, run_q_rref=False)

    expect_raises(m02, oracle.OracleError, "M02_oracle_zpe_exponent_8_vs_4")
    killed += 1

    # M03: Oracle catches tampered odd-prime torsion (drop 3-torsion in D_12 witness)
    def m03() -> None:
        bad = copy.deepcopy(d12_rec)
        bad["tor_h1"] = []
        bad["ed_h1"] = []
        oracle.verify_code_against_oracle(bad, run_q_rref=False)

    expect_raises(m03, oracle.OracleError, "M03_oracle_uct_odd_prime_drop")
    killed += 1

    # M04: Oracle catches tampered Q-rank (inflate snf_d1 length)
    def m04() -> None:
        bad = copy.deepcopy(gb24_rec)
        bad["snf_d1"] = list(bad["snf_d1"]) + [1]
        oracle.verify_code_against_oracle(bad, run_q_rref=True)

    expect_raises(m04, oracle.OracleError, "M04_oracle_q_rank_tamper")
    killed += 1

    # M05: Oracle catches tampered PFL77 torsion ([23] instead of [23, 23])
    def m05() -> None:
        pfl_mat = specs.build_pfl77_pairing_witness()
        bad_rec = {"free_rank": 2, "torsion_factors": [23]}
        oracle.verify_pfl77_against_oracle(pfl_mat, bad_rec)

    expect_raises(m05, oracle.OracleError, "M05_oracle_pfl77_torsion_tamper")
    killed += 1

    # M06: Oracle catches corrupted PFL77 matrix entry destroying Z_23^2 torsion
    def m06() -> None:
        pfl_mat = specs.build_pfl77_pairing_witness()
        pfl_mat[206][206] += 1
        good_rec = {"free_rank": 2, "torsion_factors": [23, 23]}
        oracle.verify_pfl77_against_oracle(pfl_mat, good_rec)

    expect_raises(m06, oracle.OracleError, "M06_oracle_pfl77_matrix_tamper")
    killed += 1

    # M07: Exact distance mismatch rejected on small code
    def m07() -> None:
        bad_sp = specs.CodeSpec(
            gb24_spec.name, gb24_spec.group_label, gb24_spec.family, gb24_spec.params,
            gb24_spec.sa, gb24_spec.sb, gb24_spec.weight, gb24_spec.girth,
            gb24_spec.n, gb24_spec.k_f2, gb24_spec.d_x + 1, gb24_spec.d_z, gb24_spec.tier,
        )
        audit.audit_single_code(bad_sp, verify_small_dist=True)

    expect_raises(m07, audit.AuditError, "M07_wrong_certified_distance")
    killed += 1

    # M08: Exact k_f2 mismatch rejected
    def m08() -> None:
        bad_sp = specs.CodeSpec(
            gb24_spec.name, gb24_spec.group_label, gb24_spec.family, gb24_spec.params,
            gb24_spec.sa, gb24_spec.sb, gb24_spec.weight, gb24_spec.girth,
            gb24_spec.n, gb24_spec.k_f2 + 2, gb24_spec.d_x, gb24_spec.d_z, gb24_spec.tier,
        )
        audit.audit_single_code(bad_sp, verify_small_dist=False)

    expect_raises(m08, audit.AuditError, "M08_wrong_k_f2")
    killed += 1

    # M09: Invalid semidirect action (c^l != 1 mod m) rejected
    def m09() -> None:
        specs.grp_semidirect(7, 3, 3)  # 3^3 = 27 = 6 != 1 mod 7

    expect_raises(m09, specs.SpecError, "M09_invalid_semidirect_action")
    killed += 1

    # M10: Exact Mann-Whitney U DP matches brute-force enumeration over all C(10, 4) subsets with ties!
    xs = [Fraction(2), Fraction(4), Fraction(4), Fraction(10)]
    ys = [Fraction(0), Fraction(2), Fraction(4), Fraction(6), Fraction(6), Fraction(8)]
    mw = audit.exact_mann_whitney_u(xs, ys)
    pooled = xs + ys
    obs_2u = sum((2 if a > b else (1 if a == b else 0)) for a in xs for b in ys)
    require(mw["u_obs"] == Fraction(obs_2u, 2), "M10 brute-force U mismatch")
    tot = 0
    ge_cnt = 0
    two_cnt = 0
    mean_2u = len(xs) * len(ys)  # exact mean of 2*U is n1 * n2
    obs_dev = abs(obs_2u - mean_2u)
    for idxs in combinations(range(len(pooled)), len(xs)):
        s_set = set(idxs)
        g1 = [pooled[i] for i in idxs]
        g2 = [pooled[i] for i in range(len(pooled)) if i not in s_set]
        u2 = sum((2 if a > b else (1 if a == b else 0)) for a in g1 for b in g2)
        tot += 1
        if u2 >= obs_2u:
            ge_cnt += 1
        if abs(u2 - mean_2u) >= obs_dev:
            two_cnt += 1
    require(mw["p_one_sided_ge"] == Fraction(ge_cnt, tot), "M10 brute-force one-sided p mismatch")
    require(mw["p_two_sided"] == Fraction(two_cnt, tot), "M10 brute-force two-sided p mismatch")
    killed += 1

    # M11: Exact Holm-Bonferroni step-down monotonicity & capping at 1
    raw_ps = [Fraction(1, 100), Fraction(2, 100), Fraction(4, 100), Fraction(50, 100)]
    holm = audit.holm_bonferroni_exact(raw_ps)
    require(
        holm == [Fraction(4, 100), Fraction(6, 100), Fraction(8, 100), Fraction(50, 100)],
        f"M11 Holm exact mismatch: {holm}",
    )
    # Non-monotone product case: p = [0.02, 0.021, 0.9] -> [0.06, max(0.06, 0.042)=0.06, 0.9]
    holm2 = audit.holm_bonferroni_exact([Fraction(20, 1000), Fraction(21, 1000), Fraction(9, 10)])
    require(
        holm2 == [Fraction(6, 100), Fraction(6, 100), Fraction(9, 10)],
        f"M11 Holm step-down monotonicity failed: {holm2}",
    )
    killed += 1

    # M12: CHALICE spectral norm PSD verifier rejects under-estimated rho (4 < ||[[3,4],[4,-3]]||_2 = 5)
    def m12() -> None:
        E = ((Fraction(3), Fraction(4)), (Fraction(4), Fraction(-3)))
        bridge.verify_sym_2x2_spectral_norm_exact(E, Fraction(4))

    expect_raises(m12, bridge.BridgeError, "M12_chalice_underestimated_rho")
    killed += 1

    # M13: CHALICE PSD verifier rejects asymmetric matrix passed to symmetric checker
    def m13() -> None:
        E_asym = ((Fraction(0), Fraction(4)), (Fraction(0), Fraction(0)))
        bridge.verify_sym_2x2_spectral_norm_exact(E_asym, Fraction(4))

    expect_raises(m13, bridge.BridgeError, "M13_chalice_asymmetric_reject")
    killed += 1

    # M14: CHALICE safe-accept bound fails if rho_A is replaced by spectral radius on asymmetric E
    E_asym = ((Fraction(0), Fraction(4)), (Fraction(0), Fraction(0)))
    d_vec = (Fraction(1), Fraction(1))
    require(bridge.quad_form(d_vec, E_asym) == Fraction(4) > Fraction(0), "M14 asymmetric trap check failed")
    killed += 1

    # M15: ZenMargin overshoot rejects single-element score vector (< 2 scores)
    def m15() -> None:
        bridge.zenmargin_overshoot((Fraction(5),), (Fraction(0),))

    expect_raises(m15, bridge.BridgeError, "M15_zenmargin_len1")
    killed += 1

    # M16: Static hygiene rejects bare assert in temporary python file
    def m16() -> None:
        with tempfile.TemporaryDirectory(prefix="mut_assert_") as td:
            p = Path(td)
            for i in range(5):
                (p / f"ok_{i}.py").write_text("x = 1\n", encoding="utf-8")
            (p / "bad.py").write_text("assert 1 == 1\n", encoding="utf-8")
            vall.verify_static_hygiene(p)

    expect_raises(m16, vall.VerifyError, "M16_static_hygiene_bare_assert")
    killed += 1

    # M17: Static hygiene rejects float literal in temporary python file
    def m17() -> None:
        with tempfile.TemporaryDirectory(prefix="mut_float_") as td:
            p = Path(td)
            for i in range(5):
                (p / f"ok_{i}.py").write_text("x = 1\n", encoding="utf-8")
            (p / "bad.py").write_text("x = 0.5\n", encoding="utf-8")
            vall.verify_static_hygiene(p)

    expect_raises(m17, vall.VerifyError, "M17_static_hygiene_float_literal")
    killed += 1

    # M18: Static hygiene rejects CRLF line endings
    def m18() -> None:
        with tempfile.TemporaryDirectory(prefix="mut_crlf_") as td:
            p = Path(td)
            for i in range(5):
                (p / f"ok_{i}.py").write_text("x = 1\n", encoding="utf-8")
            (p / "bad.py").write_bytes(b"x = 1\r\n")
            vall.verify_static_hygiene(p)

    expect_raises(m18, vall.VerifyError, "M18_static_hygiene_crlf")
    killed += 1

    # M19: SHA256SUMS verifier rejects single-bit content tamper
    def m19() -> None:
        with tempfile.TemporaryDirectory(prefix="mut_sha_") as td:
            p = Path(td)
            (p / "a.txt").write_text("hello\n", encoding="utf-8")
            (p / "SHA256SUMS").write_text("0" * 64 + "  a.txt\n", encoding="utf-8")
            vall.verify_sha256sums(p)

    expect_raises(m19, vall.VerifyError, "M19_sha256_tamper")
    killed += 1

    # M20: Z/p^eZ prime-power oracle catches exact Z/28 (= Z/4 (+) Z/7) vs Z/14 (= Z/2 (+) Z/7)
    bb180_spec = next(sp for sp in specs.CATALOG_2BGA if sp.name == "BB_180_14_15_w8")
    bb180_rec = audit.audit_single_code(bb180_spec, verify_small_dist=False)

    def m20() -> None:
        bad = copy.deepcopy(bb180_rec)
        # BB_180_14_15_w8 has tor = [2,2,2,2,2,2,28] => ed = [2,2,2,2,2,2,4,7]
        # Tamper 4 -> 2 (invisible to F_2 and F_7 ranks, caught ONLY by Z/2^eZ!)
        idx4 = bad["ed_h0"].index(4)
        bad["ed_h0"][idx4] = 2
        bad["ed_h0"].sort()
        oracle.verify_code_against_oracle(bad, run_q_rref=False)

    expect_raises(m20, oracle.OracleError, "M20_oracle_bb180_z28_vs_z14")
    killed += 1

    require(killed == 20, f"expected 20 killed mutants, got {killed}")
    print(f"Adversarial mutation suite: {killed}/20 mutants killed (PASS)")
    return 0


if __name__ == "__main__":
    raise SystemExit(run_all_mutations())
