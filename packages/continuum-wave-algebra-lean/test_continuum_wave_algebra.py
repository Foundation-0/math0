#!/usr/bin/env python3
"""Unit test suite for the ContinuumWaveAlgebra exact-Q cross-oracle.

Zero floats, zero bare asserts, stdlib-only.
"""
from __future__ import annotations

import ast
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_continuum_wave_algebra as oracle


class TestContinuumWaveAlgebraOracle(unittest.TestCase):
    def test_ast_purity_both_files(self) -> None:
        here = Path(__file__).resolve().parent
        for name in ("verify_continuum_wave_algebra.py", "test_continuum_wave_algebra.py"):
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

    def test_suite1_wishart_mobius(self) -> None:
        res = oracle.verify_suite1_wishart_mobius()
        self.assertEqual(res["fixed_point"], "17/20")
        self.assertEqual(res["high_kappa_0_1_2"], ["1000", "23000/20003", "469000/460009"])
        self.assertEqual(res["unit_kappa_0_1_2"], ["1000", "3020/23", "9460/469"])
        self.assertEqual(res["critical_f1_5_of_2"], "2/11")
        self.assertEqual(res["supercritical_f2_123_of_4"], ["2/3", "1/4", "1/9"])
        self.assertGreaterEqual(res["contraction_grid_checks"], 90)

    def test_suite2_strang_splitting(self) -> None:
        res = oracle.verify_suite2_strang_splitting()
        self.assertEqual(res["cayley2x2_comm_01"], "36")
        self.assertEqual(res["hadamard2x2_comm_01"], "-2")
        self.assertEqual(res["hadamard2x2_double_comm_00"], "4")
        self.assertEqual(res["cayley3x3_comm_01"], "-6")
        self.assertEqual(res["cayley3x3_double_comm_00"], "-24")
        self.assertEqual(res["bch_joint_coeffs"], ["-1/24", "1/12"])
        self.assertEqual(res["bch_asym_coeff"], "1/8")

    def test_suite3_chiral_cayley(self) -> None:
        res = oracle.verify_suite3_chiral_cayley()
        self.assertEqual(res["frame_triple_det"], "7")
        self.assertEqual(res["frame_cayley_menger_5x5"], "392")
        self.assertEqual(res["Q7_triple_det"], "7")
        self.assertEqual(res["R9_triple_det"], "-7")
        self.assertEqual(res["so3_parametric_families_checked"], 8)
        self.assertEqual(res["o3_improper_families_checked"], 8)

    def test_suite4_orthogonal_radial(self) -> None:
        res = oracle.verify_suite4_orthogonal_radial()
        self.assertEqual(res["sphere_fixed_point_z1"], ["-2/3", "2/3", "-1/3"])
        self.assertEqual(res["oblique_comm_9Pp_D_01"], "6")
        self.assertEqual(res["oblique_leakage_u_dot_Dx0"], "-6")
        self.assertEqual(res["oblique_x1"], ["-22/3", "10/3", "1/3"])
        self.assertEqual(res["oblique_x2"], ["-242/9", "74/9", "47/9"])
        self.assertEqual(res["oblique_cross_x0_x1"], ["4", "8", "8"])

    def test_determinism_and_digest(self) -> None:
        r1 = oracle.run_all()
        r2 = oracle.run_all()
        self.assertEqual(r1, r2)
        self.assertEqual(len(r1["oracle_sha256"]), 64)
        self.assertEqual(json.dumps(r1, sort_keys=True), json.dumps(r2, sort_keys=True))


if __name__ == "__main__":
    unittest.main()
