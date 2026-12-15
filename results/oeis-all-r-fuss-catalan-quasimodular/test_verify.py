#!/usr/bin/env python3
"""Independent test suite for `verify.py` (zero bare asserts, exact-Q only)."""

from __future__ import annotations

import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import verify  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def test_direct_hanna_low_columns() -> None:
    b0, r0 = verify.solve_hanna_bivariate_direct(0, 6, 8)
    b1, r1 = verify.solve_hanna_bivariate_direct(1, 6, 8)
    zero = verify.biv_zero(6, 8)
    require(r0 == zero and r1 == zero, "Direct Hanna residuals nonzero")
    # Column 3 for any r is C_3^{(r+1)} + Sigma_1; at x^1..x^4 sigma_1 = [1, 3, 4, 7]
    require(b0[3][:5] == [Fraction(1), Fraction(1), Fraction(3), Fraction(4), Fraction(7)], "A355350 col 3 mismatch")
    require(b1[3][:5] == [Fraction(5), Fraction(1), Fraction(3), Fraction(4), Fraction(7)], "A355360 col 3 mismatch")
    # Column 4 is C_4^{(r+1)} + (4r + 3) Sigma_1
    require(b0[4][:4] == [Fraction(1), Fraction(3), Fraction(9), Fraction(12)], "A355350 col 4 mismatch")
    require(b1[4][:4] == [Fraction(14), Fraction(7), Fraction(21), Fraction(28)], "A355360 col 4 mismatch")


def test_fractional_r_special_roots() -> None:
    psi = verify.build_psi_table(8, 4)
    # Even k: F_{-(k+2)/(2k), k} = 0 identically for k = 2, 4, 6, 8
    for k in (2, 4, 6, 8):
        r_star = Fraction(-(k + 2), 2 * k)
        val = verify.master_formula_qm(r_star, k, psi)
        require(val == {}, f"F_{{-(k+2)/(2k), {k}}} did not vanish identically")
    # Odd k: F_{-(k+2)/(2k), k} is purely homogeneous of weight k - 1
    for k in (3, 5, 7):
        r_star = Fraction(-(k + 2), 2 * k)
        val = verify.master_formula_qm(r_star, k, psi)
        require(len(val) > 0, f"F_{{-(k+2)/(2k), {k}}} unexpectedly zero")
        for (a, b, c) in val:
            require(2 * a + 4 * b + 6 * c == k - 1, f"Non-homogeneous weight at odd k={k}")


def test_cli_json_and_selftest() -> None:
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(ROOT / "verify.py"), "--json", "--selftest"],
        check=True,
        capture_output=True,
        text=True,
    )
    payload = json.loads(proc.stdout)
    require(payload["status"] == "PASS", "CLI status != PASS")
    require(payload["four_way_columns"]["errors"] == 0, "Four-way errors != 0")
    require(payload["four_way_columns"]["four_way_exact_coeff_checks"] == 9 * 8 * 25, "Unexpected check count")
    require(payload["selftest"]["mutants_killed"] == 10, "Expected 10 killed mutants")
    require(payload["k13_ramanujan_delta"]["decomp1_delta_coeff"] == "-109967/150450048000", "Decomp 1 coeff mismatch")
    require(payload["k13_ramanujan_delta"]["decomp2_delta_coeff"] == "32539/40120012800", "Decomp 2 coeff mismatch")
    wp = payload["weierstrass_exp_and_padic_p2"]
    require(wp["weierstrass_log_H_verified_up_to_m"] == 10, "Weierstrass log H range mismatch")
    for p_str in ("13", "17", "19"):
        require(wp["witnesses"][p_str]["vp_scaled"] == [-1, 1, -1, 1], f"p={p_str} scaled vp mismatch")
        require(wp["witnesses"][p_str]["vp_unscaled"] == [0, 2, 0, 2], f"p={p_str} unscaled vp mismatch")
    require(wp["witnesses"]["15"]["dim_S_14"] == 0, "k=15 dim S_14 != 0")
    require(wp["witnesses"]["21"]["v7_cusp_scaled"] == [0, 0], "k=21 v_7 counterexample mismatch")
    require(wp["witnesses"]["21"]["v3_v5_aDelta"] == [-6, -2], "k=21 v_3/v_5 counterexample mismatch")


def main() -> int:
    test_direct_hanna_low_columns()
    test_fractional_r_special_roots()
    test_cli_json_and_selftest()
    print(json.dumps({"test_verify": "PASS", "tests_run": 3}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
