#!/usr/bin/env python3
"""Unit test suite for the GaugeSterbenzFrobenius exact Z/Q cross-oracle.

Zero floats, zero bare asserts, stdlib-only.
"""
from __future__ import annotations

import ast
import hashlib
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_gauge_sterbenz_frobenius as oracle


class TestGaugeSterbenzFrobeniusOracle(unittest.TestCase):
    def test_ast_purity_both_files(self) -> None:
        here = Path(__file__).resolve().parent
        for name in ("verify_gauge_sterbenz_frobenius.py", "test_gauge_sterbenz_frobenius.py"):
            src = (here / name).read_text("utf-8")
            tree = ast.parse(src, filename=name)
            for node in ast.walk(tree):
                self.assertFalse(isinstance(node, ast.Assert), f"Bare assert in {name}")
                self.assertFalse(
                    isinstance(node, ast.Constant) and isinstance(node.value, float),
                    f"Float literal in {name}",
                )
                self.assertFalse(
                    isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Name)
                    and node.func.id == "float",
                    f"float() call in {name}",
                )

    def test_thm1_key_bias_gauge(self) -> None:
        res = oracle.verify_thm1_key_bias_gauge()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["pure_softmax_o_exp"], "42/43")
        self.assertEqual(res["gauge_corrected_error"], "0")
        self.assertEqual(res["naive_centering_error"], "5376/8023")
        self.assertEqual(res["rope_rot3_dot"], "-394/125")

    def test_thm2_heteroscedastic_commutator(self) -> None:
        res = oracle.verify_thm2_heteroscedastic_commutator()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["witness_d_bar"], "113/4")
        self.assertEqual(res["witness_offdiag_frob_sq"], "27651/4")
        self.assertEqual(res["cayley_z_new"], ["15/17", "-8/17"])
        self.assertEqual(res["cayley_m_new"], ["8/17", "15/17"])

    def test_thm3_bf16_sterbenz(self) -> None:
        res = oracle.verify_thm3_bf16_sterbenz()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["sterbenz_same_binade_exact"], 16384)
        self.assertEqual(res["sterbenz_cross_binade_exact"], 8256)
        self.assertEqual(res["even_lsb_wipeout_max_delta"], "1/256")
        self.assertEqual(res["odd_lsb_tie_overshoot"], "2")
        self.assertEqual(res["weight_sum_defect"], "1/512")
        self.assertEqual(res["raw_const_error"], "3/1024")
        self.assertEqual(oracle.bf16_round_exact(Fraction(0)), Fraction(0))
        self.assertEqual(oracle.bf16_round_exact(Fraction(-1, 3)), Fraction(-171, 512))

    def test_thm4_advantage_sign_preservation(self) -> None:
        res = oracle.verify_thm4_advantage_sign_preservation()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["witness_0_of_8_mean"], "-7/16")
        self.assertEqual(res["witness_0_of_8_wrong_adv"], "7/16")
        self.assertEqual(res["binary_0_of_8_inverted"], "254/256")
        self.assertEqual(res["ternary_6561_violations"], "0/6561")

    def test_thm5_frobenius_annihilation(self) -> None:
        res = oracle.verify_thm5_frobenius_annihilation()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["p3_char0_delta3"], 6)
        self.assertEqual(res["p3_char0_endpoint_diff"], 285)
        self.assertEqual(res["hasse_schmidt_checks"] + res["f2_iterated_checks"], 126)

    def test_report_deterministic_json(self) -> None:
        r1 = json.dumps(oracle.build_report(), indent=2, sort_keys=True)
        r2 = json.dumps(oracle.build_report(), indent=2, sort_keys=True)
        self.assertEqual(r1, r2)
        h1 = hashlib.sha256(r1.encode("utf-8")).hexdigest()
        h2 = hashlib.sha256(r2.encode("utf-8")).hexdigest()
        self.assertEqual(h1, h2)


if __name__ == "__main__":
    unittest.main()
