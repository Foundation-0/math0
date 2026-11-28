#!/usr/bin/env python3
"""
Unit, Refusal, Strict-I/O, Lean 4.36.0 Companion, and 3x -I Parity Tests for
Ultrametric, 2-Adic, and Tensor-Rank Pure-Z/Q Exact Witnesses.

Zero bare asserts, zero float literals, zero unseeded RNG, zero host path leaks.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_UT_TEST_DIR = Path(__file__).resolve().parent
if str(_UT_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(_UT_TEST_DIR))

from safe_io import (  # noqa: E402
    ExactMathError,
    check_dir_nofollow,
    parse_strict_json_nofollow,
    read_regular_utf8_nofollow,
    write_lf_text,
)
from small_index_mirage_detector import (  # noqa: E402
    ag4_spread_z2_log_concave,
    detect_threshold_recrossing_mirage,
    detect_two_adic_congruence_mirage,
    karatsuba_exact_steps,
    run_mirage_benchmark_suite,
    s2_int,
    v2_int,
    weighted_catalan_dp,
)
from ultrametric_tensor_oracles import (  # noqa: E402
    ceil_root_4,
    curved_gen_kappa_q,
    exact_boosting_game_value,
    laurent_add,
    laurent_val_0,
    omega_rect_q,
    padic_val_mod,
    rev_base,
    roller_coaster_t_brute,
    roller_coaster_t_dp,
    run_all_exact_oracles,
    spfa_min_cost_flow_exact,
    tree_hop_dist,
)
import ultrametric_tensor_verify as ut_ver  # noqa: E402


def _ut_copy_lean_pkg(dst: Path) -> None:
    for fname in (ut_ver.UT_LEAN_FILE_NAME, "lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(_UT_TEST_DIR / fname, dst / fname)


class TestUltrametricTensorRankWitnesses(unittest.TestCase):
    """Comprehensive deterministic exact-math, mirage detector, Lean 4.36.0, and safe-I/O tests."""

    def test_all_exact_oracles_four_pillars(self) -> None:
        res = run_all_exact_oracles()
        u_or = res["ultrametrica_oracles"]
        self.assertEqual(u_or["status"], "PASS")
        self.assertTrue(u_or["monna_128_slab_bijection_verified"])
        self.assertEqual(u_or["tutte_coxeter_girth"], 8)
        self.assertEqual(u_or["tutte_coxeter_girth8_45_edges_spfa_sum"], "-30")
        self.assertEqual(u_or["k4_telescoping_formula_sum"], "-4")
        self.assertEqual(u_or["k4_girth3_weighted_spfa_sum"], "7061/1980")
        self.assertNotEqual(Fraction(u_or["k4_girth3_weighted_spfa_sum"]), Fraction(-4))

        d_or = res["dyck_and_combinatorial_oracles"]
        self.assertEqual(d_or["status"], "PASS")
        self.assertEqual(d_or["exhaustive_mod_2p12_solutions"], 0)
        self.assertTrue(d_or["parity_excluded_c_outside_3_11"])
        self.assertEqual(d_or["l3_minus_c3_exact"], 57344)
        self.assertEqual(d_or["siblings"]["had_16_3_subsets_solved"], 8008)
        self.assertEqual(d_or["siblings"]["had_16_3_max_val_t6"], "-3/7")
        self.assertEqual(d_or["siblings"]["sylvester_h16_s0_val_t6"], "-1/3")
        self.assertEqual(d_or["siblings"]["half_integral_lp_full_configs"], 36)
        self.assertEqual(d_or["siblings"]["roller_coaster_n17_t"], 798783)

        t_or = res["tensor_rank_and_curvature_walls"]
        self.assertEqual(t_or["status"], "PASS")
        self.assertEqual(t_or["boundary_81_closure"]["status"], "CLOSED_AS_LOWER_BOUND_ANCHOR")
        self.assertEqual(t_or["euclidean_flat_triangles"][0]["analytic_cauchy_mean_width"], "6")
        self.assertEqual(t_or["cat0_tripod_witness"]["det_G"], -4)
        self.assertEqual(t_or["cat0_tripod_witness"]["cn_slack"], "2")
        self.assertEqual(t_or["cat0_tripod_witness"]["oam_cited_tripod_shared_rate"], "8/3")
        self.assertEqual(t_or["structural_walls"]["a16_gf2_parity_rank"], 5)
        self.assertEqual(t_or["structural_walls"]["a16_codewords"], 2048)
        self.assertEqual(t_or["structural_walls"]["a16_secded_dmin"], 4)

        c_or = res["classical_laurent_and_duality"]
        self.assertEqual(c_or["status"], "PASS")
        self.assertEqual(c_or["thabit_n3_exception_r3"], 287)
        self.assertEqual(c_or["quotient_lp_flow_conservation"], {"0": "2", "1": "5", "2": "-7"})

    def test_ultrametric_curvature_controls_and_helper_guards(self) -> None:
        self.assertGreater(abs(2 - 0), max(abs(1 - 0), abs(2 - 1)))
        for x, y in ((0, 64), (1, 127), (17, 49), (5, 5)):
            d_t = tree_hop_dist(2, 7, rev_base(2, 7, x), rev_base(2, 7, y))
            d_v = 2 * (7 - padic_val_mod(2, 7, x - y))
            self.assertEqual(d_t, d_v)
        self.assertEqual(ceil_root_4(256**9), 262144)
        self.assertLess(131072, ceil_root_4(256**9))
        self.assertEqual(ceil_root_4(81**9), 19683)
        self.assertEqual(omega_rect_q(Fraction(1), Fraction(1), Fraction(1, 2)), Fraction(2))
        self.assertEqual(omega_rect_q(Fraction(1), Fraction(1), Fraction(3, 5)), Fraction(121, 60))

        with self.assertRaises(TypeError):
            ceil_root_4(True)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            rev_base(True, 2, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            padic_val_mod(True, 2, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            tree_hop_dist(2, True, 0, 1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            omega_rect_q(True, Fraction(1), Fraction(1))  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            curved_gen_kappa_q(True, Fraction(1), Fraction(2), Fraction(2))  # type: ignore[arg-type]
        with self.assertRaises(ExactMathError):
            padic_val_mod(1, 2, 1)
        with self.assertRaises(ExactMathError):
            tree_hop_dist(2, 2, 5, 0)
        with self.assertRaises(ExactMathError):
            omega_rect_q(Fraction(-1), Fraction(1), Fraction(1))

        # Signed measure / ragged cost / out-of-range col guards
        with self.assertRaises(ExactMathError):
            spfa_min_cost_flow_exact([Fraction(2), Fraction(-1)], [Fraction(1)], [[Fraction(0)], [Fraction(1)]])
        with self.assertRaises(ExactMathError):
            spfa_min_cost_flow_exact([Fraction(1)], [Fraction(1)], [[Fraction(0), Fraction(1)]])
        with self.assertRaises(ExactMathError):
            exact_boosting_game_value([[1, -1]], (0, 5))
        with self.assertRaises(ExactMathError):
            exact_boosting_game_value([[1, -1], [1]], (0,))

    def test_small_index_mirage_detector_and_edge_guards(self) -> None:
        bench = run_mirage_benchmark_suite()
        self.assertEqual(bench["status"], "PASS")
        self.assertTrue(bench["k2_full_2_40"]["mirage_detected"])
        self.assertEqual(bench["k2_full_2_40"]["longest_plateau_end"], 18)
        self.assertEqual(bench["k2_full_2_40"]["failure"]["n"], 19)
        self.assertEqual(bench["k2_full_2_40"]["failure"]["conflict_with_n"], 3)
        self.assertEqual(bench["k2_truncated_2_18_warning"]["status"], "SHORT_WINDOW_CONGRUENCE_WARNING")
        self.assertEqual(bench["k2_shifted_4_60"]["status"], "HORIZON_CONSISTENT_UNPROVED")
        self.assertEqual(len(bench["survey_k1_to_k22_n60"]), 22)
        self.assertEqual(
            [r["k"] for r in bench["survey_k1_to_k22_n60"] if r["n_ge_2_mirage"]],
            [2, 6, 10, 14, 18, 22],
        )
        self.assertEqual(bench["karatsuba_full_1_to_512"]["false_plateau_end"], 64)
        ag4 = bench["ag4_spread_z2_sweep"]
        self.assertEqual(ag4["source_family"], "ag4_spread_rank7_zpoly_exact")
        self.assertEqual(ag4["ag4_q2_brute_force_anchor"]["parallelism_spreads_used"], 7)
        self.assertEqual(ag4["ag4_q2_brute_force_anchor"]["m_values_exact_matched"], 8)

        short_high = detect_two_adic_congruence_mirage({24: 2, 25: 1, 26: 3, 27: 1}, n_min=24, n_max=27)
        self.assertEqual(short_high["status"], "SHORT_WINDOW_CONGRUENCE_WARNING")
        self.assertTrue(short_high["short_window_warning"])
        self.assertEqual(short_high["checked_count"], 4)

        with self.assertRaises(ExactMathError) as ctx_eq:
            detect_two_adic_congruence_mirage({5: 1}, n_min=5, n_max=5)
        self.assertEqual(ctx_eq.exception.code, "INVALID_RANGE")

        both_opp_fail = detect_two_adic_congruence_mirage({2: 1, 3: 2, 4: 5, 5: 6}, n_min=2, n_max=5)
        self.assertTrue(both_opp_fail["mirage_detected"])
        self.assertIsNotNone(both_opp_fail["failure"])

        with self.assertRaises(ExactMathError):
            detect_two_adic_congruence_mirage({2: True, 3: 1}, n_min=2, n_max=3)  # type: ignore[dict-item]
        with self.assertRaises(ExactMathError):
            detect_two_adic_congruence_mirage({2: 1, 3: 5000}, n_min=2, n_max=3)
        with self.assertRaises(ExactMathError):
            detect_threshold_recrossing_mirage({1: 1, 2: 0}, start_n=1, end_n=2)  # type: ignore[dict-item]
        with self.assertRaises(ExactMathError):
            weighted_catalan_dp(lambda _h: True, 2)  # type: ignore[arg-type, return-value]
        with self.assertRaises(ExactMathError):
            karatsuba_exact_steps(100001)
        with self.assertRaises(ExactMathError):
            ag4_spread_z2_log_concave(True)  # type: ignore[arg-type]

        mono = detect_threshold_recrossing_mirage({n: True for n in range(1, 20)}, start_n=1, end_n=19)
        self.assertFalse(mono["mirage_detected"])
        self.assertEqual(mono["status"], "MONOTONE_CROSSOVER_IN_HORIZON")

        c_dp = weighted_catalan_dp(lambda _h: 1, 5)
        l_dp = weighted_catalan_dp(lambda h: (2 * h + 1) ** 4, 5)
        self.assertEqual(v2_int(l_dp[3] - c_dp[3]) - s2_int(3), 11)
        perm8 = [3, 7, 2, 8, 1, 6, 4, 5]
        self.assertEqual(roller_coaster_t_dp(perm8), roller_coaster_t_brute(perm8))

    def test_safe_io_rejects_symlinks_fifos_surrogates_and_stale_pwd(self) -> None:
        with tempfile.TemporaryDirectory(prefix="ut_safe_io_test_") as td:
            root = Path(td)
            real_dir = root / "real_dir"
            real_dir.mkdir()
            reg = real_dir / "ok.json"
            write_lf_text(reg, '{"a": 1}\n')
            self.assertEqual(parse_strict_json_nofollow(reg)["a"], 1)

            flt = real_dir / "flt.json"
            write_lf_text(flt, '{"x": 1.5}\n')
            with self.assertRaises(ExactMathError) as ctx_f:
                parse_strict_json_nofollow(flt, allow_float=False)
            self.assertEqual(ctx_f.exception.code, "JSON_FLOAT_FORBIDDEN")

            dup = real_dir / "dup.json"
            write_lf_text(dup, '{"k": 1, "k": 2}\n')
            with self.assertRaises(ExactMathError) as ctx_d:
                parse_strict_json_nofollow(dup)
            self.assertEqual(ctx_d.exception.code, "JSON_DUPLICATE_KEY")

            crlf = real_dir / "crlf.txt"
            crlf.write_bytes(b"line1\r\nline2\n")
            with self.assertRaises(ExactMathError) as ctx_cr:
                read_regular_utf8_nofollow(crlf)
            self.assertEqual(ctx_cr.exception.code, "CRLF_FORBIDDEN")

            with self.assertRaises(ExactMathError) as ctx_sur:
                write_lf_text(real_dir / "sur.txt", "bad-\ud800-surrogate")
            self.assertEqual(ctx_sur.exception.code, "INVALID_UTF8")

            with self.assertRaises(ExactMathError) as ctx_big:
                write_lf_text(real_dir / "big.txt", "0123456789", max_bytes=4)
            self.assertEqual(ctx_big.exception.code, "FILE_TOO_LARGE")

            fifo_p = real_dir / "pipe.fifo"
            os.mkfifo(fifo_p)
            with self.assertRaises(ExactMathError) as ctx_fifo:
                read_regular_utf8_nofollow(fifo_p)
            self.assertEqual(ctx_fifo.exception.code, "FILE_NOT_REGULAR")

            sym_leaf = real_dir / "sym.json"
            os.symlink(reg, sym_leaf)
            with self.assertRaises(ExactMathError) as ctx_sy:
                read_regular_utf8_nofollow(sym_leaf)
            self.assertEqual(ctx_sy.exception.code, "SYMLINK_FORBIDDEN")

            sym_dir = root / "sym_dir"
            os.symlink(real_dir, sym_dir)
            with self.assertRaises(ExactMathError) as ctx_ad:
                check_dir_nofollow(sym_dir)
            self.assertEqual(ctx_ad.exception.code, "SYMLINK_FORBIDDEN")

            old_cwd = os.getcwd()
            old_pwd = os.environ.get("PWD")
            try:
                os.chdir(real_dir)
                os.environ["PWD"] = str(root / "missing_stale_pwd")
                txt_rel, _ = read_regular_utf8_nofollow(Path("ok.json"))
                self.assertIn('"a": 1', txt_rel)
                os.environ["PWD"] = str(sym_dir)
                with self.assertRaises(ExactMathError) as ctx_lpwd:
                    read_regular_utf8_nofollow(Path("ok.json"))
                self.assertEqual(ctx_lpwd.exception.code, "SYMLINK_FORBIDDEN")
            finally:
                os.chdir(old_cwd)
                if old_pwd is None:
                    os.environ.pop("PWD", None)
                else:
                    os.environ["PWD"] = old_pwd

    def test_lean_companion_hygiene_and_3x_i_parity(self) -> None:
        f_p = {-2: Fraction(3), 1: Fraction(5)}
        g_p = {-2: Fraction(-3), 0: Fraction(2)}
        self.assertEqual(laurent_val_0(laurent_add(f_p, g_p)), 0)

        has_lean = shutil.which("lean") is not None
        info = ut_ver.ut_audit_lean_package(_UT_TEST_DIR, run_live_lean=has_lean)
        self.assertEqual(info["public_theorems"], 12)
        self.assertEqual(info["zero_axiom_theorems"], 1)
        self.assertEqual(info["propext_only_theorems"], 4)
        self.assertEqual(info["propext_and_quot_sound_theorems"], 7)
        self.assertEqual(info["classical_choice_theorems"], 0)
        self.assertEqual(info["sorry_axiom_theorems"], 0)

        # Static tamper refusal
        with tempfile.TemporaryDirectory(prefix="ut_lean_tamper_") as td:
            root = Path(td)
            _ut_copy_lean_pkg(root)
            bad_res = {
                "version_rc": 0,
                "version_output": "Lean (version 4.36.0, release)\n",
                "build_rc": 0,
                "build_output": "",
                "axiom_rc": 0,
                "axiom_stderr": "",
                "axiom_stdout": "\n".join(
                    f"'{k}' depends on axioms: [Classical.choice]" for k in ut_ver.UT_EXPECTED_AXIOM_MAP
                )
                + "\n",
            }
            with self.assertRaises(ExactMathError) as c_ax:
                ut_ver.ut_audit_lean_package(root, live_runner=lambda _b: bad_res)
            self.assertEqual(c_ax.exception.code, "FORBIDDEN_AXIOM")

        self.assertEqual(ut_ver.ut_main(["--chec"]), 2)
        self.assertEqual(ut_ver.ut_main(["--unknown-flag"]), 2)

        # Cross-directory zero AST_DUP_DEF, zero bare assert, zero float literal across ALL studies/ promoted Python files
        studies_root = _UT_TEST_DIR.parent
        promoted_dirs = (
            studies_root / "spectral-combinatorial-exact-witnesses",
            studies_root / "ultrametric-tensor-rank-witnesses",
        )
        top_defs: dict[str, str] = {}
        for d in promoted_dirs:
            for py_path in sorted(d.glob("*.py")):
                src_txt, _ = read_regular_utf8_nofollow(py_path)
                tree = ast.parse(src_txt, filename=py_path.name)
                for node in ast.walk(tree):
                    self.assertNotIsInstance(node, ast.Assert, msg=f"bare assert in {py_path}")
                    if isinstance(node, ast.Constant) and isinstance(node.value, float):
                        self.fail(f"float literal in {py_path}:{getattr(node, 'lineno', 0)}")
                for node in tree.body:
                    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                        self.assertNotIn(node.name, top_defs, msg=f"duplicate top-level {node.name}")
                        top_defs[node.name] = str(py_path.relative_to(studies_root))

        cert_path = _UT_TEST_DIR / ut_ver.UT_CERT_NAME
        self.assertTrue(cert_path.is_file(), f"missing certificate {cert_path}")
        verify_script = str(_UT_TEST_DIR / "ultrametric_tensor_verify.py")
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
