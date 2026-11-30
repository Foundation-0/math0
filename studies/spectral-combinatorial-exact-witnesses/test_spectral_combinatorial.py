#!/usr/bin/env python3
"""
Unit, Refusal, Strict-I/O, Lean 4.36.0 Companion, and 3x -I Parity Tests for
Spectral & Combinatorial Pure-Z/Q Exact Witnesses.

Zero bare asserts, zero float literals, zero unseeded RNG, zero host path leaks.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_SC_TEST_DIR = Path(__file__).resolve().parent
if str(_SC_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(_SC_TEST_DIR))

import spectral_combinatorial_oracles as sc_oracles  # noqa: E402
from spectral_combinatorial_oracles import OracleFailure  # noqa: E402
import spectral_combinatorial_verify as sc_ver  # noqa: E402


def _sc_copy_lean_pkg(dst: Path) -> None:
    for fname in (sc_ver.SC_LEAN_FILE_NAME, "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(_SC_TEST_DIR / fname, dst / fname)


class TestSpectralCombinatorialWitnesses(unittest.TestCase):
    """Comprehensive deterministic exact-math, Lean 4.36.0, and safe-I/O test suite."""

    def test_all_pure_q_oracles_and_controls(self) -> None:
        res = sc_oracles.run_all_pure_q_oracles()
        spec_r = res["spectral_rank_bounds"]
        self.assertEqual(spec_r["rank"], 4)
        self.assertEqual(spec_r["lambda2"], 17)
        self.assertEqual(spec_r["unrestricted_p4_search_max_n"], 102)
        self.assertEqual(spec_r["le_96v_gt16_count"], 0)
        self.assertEqual(spec_r["le_101v_integer_ge17_count"], 0)
        self.assertEqual(spec_r["unique_le_102v_integer_ge17"], [34, 17, 17, 34])
        self.assertEqual(spec_r["minimal_asymmetric_p4_refuter"]["vertices"], 97)
        self.assertEqual(spec_r["minimal_symmetric_p4_refuter"]["vertices"], 98)
        self.assertEqual(res["vandermonde_permanent"]["fourier_minor_35x35_mod_37"], 5)
        self.assertEqual(res["vandermonde_permanent"]["permanent_37_mod_1369"], 1110)
        self.assertEqual(res["sun_prime_three_counterexample"]["p3_n1_quotient"], "43696784/1875")
        self.assertEqual(res["chromatic_cycle_clique_bound"]["c6_gap_at_9_4"], "-3869325/524288")
        self.assertEqual(res["chromatic_cycle_clique_bound"]["even_cycles_count"], 58)
        self.assertEqual(res["chromatic_cycle_clique_bound"]["even_cycles_failing_at_9_4"], "6..120 (58/58)")
        self.assertNotIn(2, res["pisano_pair"]["missing_order_two_0_neg2_m1_400_counts"])
        self.assertEqual(res["apery_spectrum_kb"]["status"], "PASS")
        self.assertTrue(res["apery_spectrum_kb"]["full_spectrum_cross_checked"])
        self.assertEqual(res["trinomial_cube_ratios"]["newton_certificates"], 10)
        self.assertEqual(res["neighboring_products_plus_one"]["status"], "PASS")
        self.assertEqual(res["rank_two_prime_power"]["sharp_prime_powers"], [5, 7, 25])
        cw = res["classical_witnesses_and_obstructions"]
        self.assertEqual(cw["status"], "PASS")
        self.assertEqual(cw["quotient_obstruction_inertia"], [2, 0, 2])
        self.assertEqual(cw["full_102v_adjacency_inertia"], [2, 98, 2])

    def test_spectral_and_exact_la_negative_controls(self) -> None:
        A102 = sc_oracles.build_p4_blowup_adj((34, 17, 17, 34))
        A102[0][1] = 1
        A102[1][0] = 1
        self.assertGreater(sc_oracles.rref_rank_fraction(A102), 4)

        A96 = sc_oracles.build_p4_blowup_adj((32, 16, 16, 32))
        M96 = [[A96[i][j] - (16 if i == j else 0) for j in range(96)] for i in range(96)]
        self.assertEqual(sc_oracles.ldl_inertia_exact(M96), (1, 1, 94))
        self.assertEqual(sc_oracles.rref_rank_fraction(A96), 4)

        self.assertEqual(sc_oracles.ldl_inertia_exact([[0, 1], [1, 0]]), (1, 0, 1))
        self.assertEqual(sc_oracles.ldl_inertia_exact([[0, 0], [0, 0]]), (0, 2, 0))

        with self.assertRaises(OracleFailure) as ctx_sym:
            sc_oracles.ldl_inertia_exact([[0, 1], [0, 0]])
        self.assertEqual(ctx_sym.exception.code, "NOT_SYMMETRIC")

        for bad_mat, exp_code in (
            ([], "EMPTY_MATRIX"),
            ([[]], "EMPTY_MATRIX"),
            ([[1, 2], [3]], "RAGGED_MATRIX"),
            ([[True]], "EXACT_TYPE_REQUIRED"),
        ):
            with self.assertRaises(OracleFailure) as c_rref:
                sc_oracles.rref_rank_fraction(bad_mat)  # type: ignore[arg-type]
            self.assertEqual(c_rref.exception.code, exp_code)

        for bad_ldl, exp_code in (
            ([], "EMPTY_MATRIX"),
            ([[1, 2]], "NON_SQUARE_MATRIX"),
            ([[Fraction(1, 2), 0], [0, True]], "EXACT_TYPE_REQUIRED"),
        ):
            with self.assertRaises(OracleFailure) as c_ldl:
                sc_oracles.ldl_inertia_exact(bad_ldl)  # type: ignore[arg-type]
            self.assertEqual(c_ldl.exception.code, exp_code)

        one_half_float = Fraction(1, 2).__float__()
        with self.assertRaises(OracleFailure) as c_flt:
            sc_oracles.rref_rank_fraction([[one_half_float]])  # type: ignore[list-item]
        self.assertEqual(c_flt.exception.code, "EXACT_TYPE_REQUIRED")

        with self.assertRaises(OracleFailure) as c_fl:
            sc_oracles.faddeev_leverrier_charpoly_int([[1, 2]])
        self.assertEqual(c_fl.exception.code, "NON_SQUARE_MATRIX")

        with self.assertRaises(OracleFailure) as c_mm:
            sc_oracles.mat_mul_int([[1, 2]], [[1, 2]])
        self.assertEqual(c_mm.exception.code, "MATMUL_DIM_MISMATCH")

        for bad_mat, bad_mod, exp_code in (
            ([], 5, "EMPTY_MATRIX"),
            ([[1, 2]], 5, "NON_SQUARE_MATRIX"),
            ([[True]], 5, "EXACT_TYPE_REQUIRED"),
            ([[1]], 1, "INVALID_MODULUS"),
            ([[1]], True, "INVALID_MODULUS"),
        ):
            with self.assertRaises(OracleFailure) as c_ry:
                sc_oracles.ryser_permanent_mod(bad_mat, bad_mod)  # type: ignore[arg-type]
            self.assertEqual(c_ry.exception.code, exp_code)

        with self.assertRaises(OracleFailure) as c_pis:
            sc_oracles.pisano_b_minus1_zeros(True, 2)  # type: ignore[arg-type]
        self.assertEqual(c_pis.exception.code, "EXACT_TYPE_REQUIRED")

        with self.assertRaises(OracleFailure) as c_ev:
            sc_oracles.eventual_pisano_zero_count(0, -2, -5)
        self.assertEqual(c_ev.exception.code, "INVALID_MODULUS")

    def test_lean_companion_static_tamper_and_live_4360(self) -> None:
        has_lean = shutil.which("lean") is not None
        info = sc_ver.sc_audit_lean_package(_SC_TEST_DIR, run_live_lean=has_lean)
        self.assertEqual(info["public_theorems"], 12)
        self.assertEqual(info["zero_axiom_theorems"], 11)
        self.assertEqual(info["propext_only_theorems"], 1)
        self.assertEqual(info["classical_choice_theorems"], 0)
        self.assertEqual(info["sorry_axiom_theorems"], 0)

        # Static tamper refusals
        with tempfile.TemporaryDirectory(prefix="sc_lean_tamper_") as td:
            root = Path(td)
            _sc_copy_lean_pkg(root)

            # Mutate Lean source with sorry & missing #print axioms
            lean_p = root / sc_ver.SC_LEAN_FILE_NAME
            orig_lean = lean_p.read_text(encoding="utf-8")
            lean_p.write_text(orig_lean + "\ntheorem bad_t : False := sorry\n", encoding="utf-8")
            with self.assertRaises(OracleFailure) as c_lean:
                sc_ver.sc_audit_lean_package(root, run_live_lean=False)
            self.assertEqual(c_lean.exception.code, "LEAN_TRUST_ESCAPE")

            # Mutate lake-manifest.json with non-empty packages
            _sc_copy_lean_pkg(root)
            (root / "lake-manifest.json").write_text('{"packages": [{"name": "mathlib"}]}\n', encoding="utf-8")
            with self.assertRaises(OracleFailure) as c_mf:
                sc_ver.sc_audit_lean_package(root, run_live_lean=False)
            self.assertEqual(c_mf.exception.code, "NONEMPTY_PACKAGES")

            # Reject unexpected axiom line in mock live output
            _sc_copy_lean_pkg(root)
            bad_res = {
                "version_rc": 0,
                "version_output": "Lean (version 4.36.0, release)\n",
                "build_rc": 0,
                "build_output": "",
                "axiom_rc": 0,
                "axiom_stderr": "",
                "axiom_stdout": "\n".join(
                    f"'{k}' depends on axioms: [Classical.choice]" for k in sc_ver.SC_EXPECTED_AXIOM_MAP
                )
                + "\n",
            }
            with self.assertRaises(OracleFailure) as c_ax:
                sc_ver.sc_audit_lean_package(root, live_runner=lambda _b: bad_res)
            self.assertEqual(c_ax.exception.code, "FORBIDDEN_AXIOM")

    def test_safe_io_cli_refusals_and_hygiene(self) -> None:
        with tempfile.TemporaryDirectory(prefix="sc_io_test_") as td:
            root = Path(td)
            real_dir = root / "real"
            real_dir.mkdir()
            reg = real_dir / "ok.json"
            sc_ver.sc_write_lf_text(reg, '{"a": 1}\n')
            self.assertEqual(sc_ver.sc_read_strict_json_nofollow(reg)["a"], 1)

            # Reject float JSON, duplicate key, CRLF, FIFO, symlink
            flt = real_dir / "flt.json"
            sc_ver.sc_write_lf_text(flt, '{"x": 1.5}\n')
            with self.assertRaises(OracleFailure) as c_f:
                sc_ver.sc_read_strict_json_nofollow(flt)
            self.assertEqual(c_f.exception.code, "JSON_FLOAT_FORBIDDEN")

            dup = real_dir / "dup.json"
            sc_ver.sc_write_lf_text(dup, '{"k": 1, "k": 2}\n')
            with self.assertRaises(OracleFailure) as c_d:
                sc_ver.sc_read_strict_json_nofollow(dup)
            self.assertEqual(c_d.exception.code, "JSON_DUPLICATE_KEY")

            crlf = real_dir / "crlf.txt"
            crlf.write_bytes(b"a\r\nb\n")
            with self.assertRaises(OracleFailure) as c_cr:
                sc_ver.sc_read_regular_utf8_nofollow(crlf)
            self.assertEqual(c_cr.exception.code, "CRLF_FORBIDDEN")

            fifo_p = real_dir / "p.fifo"
            os.mkfifo(fifo_p)
            with self.assertRaises(OracleFailure) as c_fifo:
                sc_ver.sc_read_regular_utf8_nofollow(fifo_p)
            self.assertEqual(c_fifo.exception.code, "FILE_NOT_REGULAR")

            sym_p = real_dir / "sym.json"
            os.symlink(reg, sym_p)
            with self.assertRaises(OracleFailure) as c_sy:
                sc_ver.sc_read_regular_utf8_nofollow(sym_p)
            self.assertEqual(c_sy.exception.code, "SYMLINK_FORBIDDEN")

            # Bool/int strict equality check
            self.assertFalse(sc_ver.sc_strict_json_equal({"a": True}, {"a": 1}))
            self.assertFalse(sc_ver.sc_strict_json_equal({"a": False}, {"a": 0}))

        # Reject abbreviated/unknown CLI flags (fail-closed)
        self.assertEqual(sc_ver.sc_main(["--chec"]), 2)
        self.assertEqual(sc_ver.sc_main(["--unknown-flag"]), 2)

        # AST zero bare asserts, zero float literals, zero cross-file duplicate top-level defs
        top_defs: dict[str, str] = {}
        for py_path in sorted(_SC_TEST_DIR.glob("*.py")):
            src, _ = sc_ver.sc_read_regular_utf8_nofollow(py_path)
            tree = ast.parse(src, filename=py_path.name)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, msg=f"bare assert in {py_path.name}")
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"float literal in {py_path.name}:{getattr(node, 'lineno', 0)}")
            for node in tree.body:
                if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    self.assertNotIn(node.name, top_defs, msg=f"duplicate top-level {node.name}")
                    top_defs[node.name] = py_path.name

    def test_certificate_and_3x_i_parity(self) -> None:
        cert_path = _SC_TEST_DIR / sc_ver.SC_CERT_NAME
        self.assertTrue(cert_path.is_file(), f"missing certificate {cert_path}")
        verify_script = str(_SC_TEST_DIR / "spectral_combinatorial_verify.py")
        has_lean = shutil.which("lean") is not None
        modes = (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"])
        outs: list[bytes] = []
        extra = ["--live-lean"] if has_lean else []
        for flags in modes:
            proc = subprocess.run(
                [sys.executable, *flags, verify_script, *extra, "--check", "--json"],
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=f"flags={flags} stderr={proc.stderr!r}")
            self.assertEqual(proc.stderr, b"")
            outs.append(proc.stdout)
        self.assertEqual(outs[0], outs[1])
        self.assertEqual(outs[1], outs[2])


if __name__ == "__main__":
    unittest.main()
