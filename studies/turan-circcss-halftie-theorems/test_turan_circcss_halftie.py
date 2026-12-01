"""Assertion-free unit, negative-control, and AST-hygiene tests for
turan_circcss_halftie_verify.py. Zero stdout bytes on pass.
"""
from __future__ import annotations

import ast
import os
from pathlib import Path
import re
import stat
import sys
import unittest

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import turan_circcss_halftie_verify as v  # noqa: E402


class TestTuranCircCSSHalfTie(unittest.TestCase):
    def _expect_fail(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(v.ExactMathFail) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_exact_vs_oracle_and_check_pass(self) -> None:
        res = v.run_check(live_lean=False)
        self.assertTrue(res["overall_pass"])
        self.assertTrue(all(res["checks"].values()))
        self.assertTrue(v.strict_json_eq(v.exact_summary(), v.oracle_summary()))

    def test_turan_hasse_and_paley(self) -> None:
        t = v.turan_power_sums([(3, 4), (0, 5)], 5, 4)
        self.assertTrue(t["ceiling_ok"])
        self.assertEqual(v.hasse_ap(13), -4)
        v.require_ramanujan(1, 2)
        for p in v.PALEY_PRIMES:
            rep = v.paley_report(p)
            self.assertTrue(rep["srg_identity"])
            self.assertTrue(rep["symmetric_regular"])
            self.assertTrue(rep["eigen_quadratic_identity"])
            self.assertTrue(rep["ramanujan"])
            self.assertTrue(v.strict_json_eq(rep, v._paley_oracle(p)))

    def test_refuses_corrupted_paley_eigen_certificate(self) -> None:
        p = 13
        qr = {(x * x) % p for x in range(1, p)}
        A = [[1 if (j - i) % p in qr else 0 for j in range(p)] for i in range(p)]
        sym_reg, eig = v._paley_eigen_cert(A, p)
        self.assertTrue(sym_reg)
        self.assertTrue(eig)
        A[0][1] ^= 1
        sym_reg_bad, eig_bad = v._paley_eigen_cert(A, p)
        self.assertFalse(sym_reg_bad)
        self.assertFalse(eig_bad)

    def test_bb144_css_and_halftie_3329(self) -> None:
        bb = v.bb144_report()
        self.assertEqual(bb["n"], 144)
        self.assertEqual(bb["entries"], 5184)
        self.assertEqual(bb["nonzero"], 0)
        self.assertEqual(bb["rank_x"], 66)
        self.assertEqual(bb["rank_z"], 66)
        self.assertEqual(bb["k"], 12)
        ht = v.half_tie_scan(3329)
        self.assertEqual(ht["witnesses"], [832])
        self.assertTrue(ht["naive_eq_rhu_all"])
        self.assertFalse(ht["plus_eq_rhu_all"])
        self.assertEqual(v.require_half_tie_witness(3329, 832), (0, 1))

    def test_refuses_off_radius_turan(self) -> None:
        self._expect_fail("NOT_ON_RADIUS", v.turan_power_sums, [(3, 5)], 5, 2)
        self._expect_fail("BAD_RADIUS", v.turan_power_sums, [(0, 0)], 0, 1)
        self._expect_fail("NOT_ON_RADIUS", v._turan_oracle, [(3, 5)], 5, 2)
        self._expect_fail("BAD_RADIUS", v._turan_oracle, [(0, 0)], 0, 1)

    def test_refuses_violated_ramanujan_and_non_paley(self) -> None:
        self._expect_fail("RAMANUJAN_BOUND_VIOLATED", v.require_ramanujan, 5, 5)
        self._expect_fail("NOT_PALEY_MODULUS", v.paley_report, 7)
        self._expect_fail("NOT_PALEY_MODULUS", v._paley_oracle, 7)

    def test_refuses_corrupted_bb144_bit(self) -> None:
        A, B = v.bb_matrices(12, 6, [("x", 3), ("y", 1), ("y", 2)], [("y", 3), ("x", 1), ("x", 2)])
        HX, HZ = v.css_pair(A, B)
        HX[0][0] ^= 1
        self._expect_fail("CSS_COMMUTATION_FAIL", v.require_css, HX, HZ)

    def test_refuses_shifted_halftie_witness_and_bad_modulus(self) -> None:
        self._expect_fail("NOT_HALF_TIE_WITNESS", v.require_half_tie_witness, 3329, 831)
        self._expect_fail("NOT_HALF_TIE_WITNESS", v.require_half_tie_witness, 3329, 833)
        self._expect_fail("EVEN_MODULUS", v.half_tie_scan, 3328)
        self._expect_fail("EVEN_MODULUS", v._half_tie_oracle, 3328)
        self._expect_fail("BAD_MODULUS", v.half_tie_scan, 1)
        self._expect_fail("BAD_MODULUS", v._half_tie_oracle, 1)
        self._expect_fail("BAD_MODULUS", v.half_tie_scan, -1)
        self._expect_fail("BAD_MODULUS", v._half_tie_oracle, -1)

    def test_strict_json_eq_rejects_bool_int_confusion(self) -> None:
        self.assertFalse(v.strict_json_eq({"a": True}, {"a": 1}))
        self.assertFalse(v.strict_json_eq([True], [1]))

    def test_study_ast_and_hygiene(self) -> None:
        slash = chr(47)
        rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
        rx_users = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
        for p in sorted(STUDY_DIR.rglob("*")):
            self.assertFalse(p.is_symlink())
            self.assertNotIn(p.name, ("__pycache__", ".lake"))
            self.assertNotIn(p.suffix, (".pyc", ".pyo"))
            st = os.lstat(p)
            if stat.S_ISDIR(st.st_mode):
                continue
            self.assertTrue(stat.S_ISREG(st.st_mode))
            raw = p.read_bytes()
            self.assertNotIn(b"\r", raw)
            txt = raw.decode("utf-8")
            self.assertIsNone(rx_home.search(txt))
            self.assertIsNone(rx_users.search(txt))
            if p.suffix == ".py":
                tree = ast.parse(txt, filename=str(p))
                for node in ast.walk(tree):
                    self.assertNotIsInstance(node, ast.Assert)
                    if isinstance(node, ast.Constant):
                        self.assertNotIsInstance(node.value, float)
                    self.assertNotIsInstance(node, (ast.Div, ast.Pow))


if __name__ == "__main__":
    unittest.main(verbosity=0)
