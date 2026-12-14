#!/usr/bin/env python3
"""Exact unit tests, AST/hygiene checks, ISO C11 parity, and 56 elementary single-site source mutants."""

from __future__ import annotations

import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from typing import Callable, Dict, List, Tuple

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import erh_tensor_verify as ev


def _load_mutated_module(src: str, target: str, replacement: str) -> Dict[str, object]:
    count = src.count(target)
    if count != 1:
        raise AssertionError(f"Mutation target matched {count} times instead of 1: {target!r}")
    mutated = src.replace(target, replacement, 1)
    ns: Dict[str, object] = {"__name__": "erh_tensor_mutant"}
    exec(compile(mutated, "erh_tensor_mutant.py", "exec"), ns)
    return ns


class TestErhTensor(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cert_path = os.path.join(SCRIPT_DIR, "certificate.json")
        with open(cert_path, "rb") as fh:
            cls.cert_bytes = fh.read()
        cls.cert = json.loads(cls.cert_bytes.decode("utf-8"))
        cls.primes_small = ev._sieve_primes(850)

    def test_placed_tensor_split_core(self) -> None:
        sp = ev.verify_placed_tensor_split()
        self.assertEqual(sp["num_directions"], 20)
        self.assertEqual(sp["direction_radius"], 65)
        self.assertEqual(sp["balanced_sum_x"], 0)
        self.assertEqual(sp["balanced_sum_y"], 0)
        self.assertEqual(sp["collinear_py_invariance_checks"], 20)
        self.assertEqual(sp["collinear_py_invariance_failures"], 0)
        cases = sp["cases"]
        self.assertEqual(len(cases), 4)
        by_name = {c["name"]: c for c in cases}
        self.assertEqual(by_name["wall_overlap"]["lhs_submod_gap"], 1230)
        self.assertEqual(by_name["disjoint_cones"]["lhs_submod_gap"], 0)
        self.assertEqual(by_name["asymmetric_triangle_hull"]["lhs_submod_gap"], 3221)
        self.assertEqual(by_name["collinear_1d_flat"]["lhs_submod_gap"], 417)
        for rec in cases:
            self.assertEqual(rec["identity_residual"], 0)
            self.assertEqual(rec["submodular_nonneg"], 1)
            self.assertEqual(rec["minkowski_add_residual"], 0)
            self.assertEqual(rec["trans_inv_residual"], 0)

    def test_infimal_convolution_monoid_core(self) -> None:
        ic = ev.verify_infimal_convolution()
        self.assertEqual(ic["prefix_grid_len"], 16)
        self.assertEqual(ic["prefix_subadd_pairs_checked"], 136)
        self.assertEqual(ic["cyclic_grid_len"], 12)
        self.assertEqual(ic["cyclic_subadd_pairs_checked"], 144)
        for key in (
            "prefix_comm_failures",
            "prefix_assoc_failures",
            "prefix_id_left_failures",
            "prefix_id_right_failures",
            "prefix_mono_failures",
            "prefix_distrib_min_failures",
            "prefix_subadd_failures",
            "cyclic_comm_failures",
            "cyclic_assoc_failures",
            "cyclic_id_left_failures",
            "cyclic_mono_failures",
            "cyclic_distrib_min_failures",
            "cyclic_subadd_failures",
        ):
            self.assertEqual(ic[key], 0, f"Non-zero failure count for {key}")

    def test_algebraic_constants_and_foote_murty_groups(self) -> None:
        al = ev.verify_algebraic_constants_and_groups()
        fm = {r["group"]: r for r in al["foote_murty_groups"]}
        self.assertEqual(set(fm.keys()), {"C3", "S3", "D4", "A4", "S4"})
        expected_adm = {"C3": 64, "S3": 92, "D4": 2308, "A4": 668, "S4": 3844}
        expected_poles = {"C3": 0, "S3": 28, "D4": 1284, "A4": 412, "S4": 2820}
        for grp, adm in expected_adm.items():
            rec = fm[grp]
            self.assertEqual(rec["admissible_tuples"], adm)
            self.assertEqual(rec["negative_order_pole_tuples"], expected_poles[grp])
            self.assertEqual(rec["bound_violations"], 0)
            self.assertEqual(rec["vanishing_violations"], 0)
            self.assertEqual(rec["max_ratio_num"], 1)
            self.assertEqual(rec["max_ratio_den"], 1)

        de = al["delta_excess"]
        self.assertEqual(de["margin_27_1000"], 588144100)
        self.assertEqual(de["sandwich_low_ok"], 1)
        self.assertEqual(de["sandwich_high_ok"], 1)

        mg = {r["T"]: r for r in al["mirror_gain"]}
        self.assertEqual(mg[2]["cleared_margin"], 1)
        self.assertEqual(mg[5]["cleared_margin"], 16)
        self.assertEqual(mg[10]["cleared_margin"], 81)
        for t_val in (2, 5, 10):
            self.assertEqual(mg[t_val]["bracket_ok"], 1)

        rc = al["ruzsa_algebraic_core"]
        self.assertEqual(rc["defect_failures"], 0)
        self.assertEqual(rc["lagrange_k4_failures"], 0)
        self.assertEqual(rc["lagrange_k5_failures"], 0)

    def test_chebotarev_ruzsa_braid_and_certificate_match(self) -> None:
        live = ev.build_certificate()
        self.assertEqual(live["metadata"]["pi_limit"], 78498)
        self.assertEqual(ev.render_certificate_json(live).encode("utf-8"), self.cert_bytes)

        ch = live["chebotarev_ruzsa_braid"]
        self.assertEqual(len(ch["fields"]), 4)
        for frec in ch["fields"]:
            self.assertEqual(frec["fp_irred_mismatches_le500"], 0)
            self.assertEqual(frec["envelope_pass"], 1)
            self.assertEqual(len(frec["windows"]), 7)
            for win in frec["windows"]:
                self.assertEqual(win["first_inert_verified_irred"], 1)
                self.assertGreater(win["first_inert_prime"], win["x"])
                self.assertLessEqual(win["first_inert_prime"], win["x"] + win["h"])

        nulls = ch["matched_density_null"]
        self.assertEqual(nulls["seeds"], 32)
        self.assertGreater(nulls["biased_23_30_min_max_count_bps"], 10000)

        for ctrl in ch["cubic_norm_inert_vs_split_controls"]:
            self.assertEqual(ctrl["inert_zeros"], 1)
            self.assertEqual(ctrl["split_zeros"], ctrl["split_expected_3p2_3p_1"])

        self.assertEqual(ch["s3_p7_delta3_identities_checked"], 2058)
        self.assertEqual(ch["s3_p7_delta3_failures"], 0)
        ft = ch["four_term_k7_p5_exhaustive"]
        self.assertEqual(ft["cases_checked"], 2_000_000)
        self.assertEqual(ft["zero_diff_total"], 1200)
        self.assertEqual(ft["outside_one_cell"], 0)

    def test_ruzsa_weyl_u2_probe(self) -> None:
        u2 = ev.verify_ruzsa_weyl_u2_probe()
        self.assertEqual(u2["u2_monotone_shrink_k7_q101_to_q199"], 1)
        self.assertEqual(u2["cross_fiber_4ap_total"], 0)
        by_lbl = {g["label"]: g for g in u2["groups"]}
        self.assertEqual(by_lbl["K7_p5_q101"]["ap4_nt"], 0)
        self.assertGreater(by_lbl["K7_p5_q101"]["null_ap4_nt"], 300)
        self.assertGreater(by_lbl["K7_p5_q199"]["null_ap4_nt"], 15 * by_lbl["K7_p5_q199"]["ap4_nt"])
        self.assertGreater(by_lbl["S3_p7_q101"]["null_ap4_nt"], 12 * by_lbl["S3_p7_q101"]["ap4_nt"])
        # Deterministic forced-rejection regression check (first word 0 < 2^64 % 3 = 1 rejected)
        st1, z1 = ev._splitmix64(0x61C8864680B583EB)
        self.assertEqual((st1, z1), (0, 0))
        st2, val2 = ev._splitmix64_bounded(0x61C8864680B583EB, 3)
        self.assertEqual((st2, val2), (0x9E3779B97F4A7C15, 1))
        for grp in u2["groups"]:
            self.assertEqual(grp["ap4_cross_fiber"], 0)
            self.assertGreaterEqual(grp["u2_4_num"], 0)
            # Confirm SplitMix64 Fisher-Yates empirical parity balance (45%..55% odd indices)
            n_ord = int(grp["group_order"])
            k_sz = int(grp["set_size"])
            _, st = ev._splitmix64((0x9E3779B97F4A7C15 ^ (int(grp["p"]) * 10007 + int(grp["q"]))) & ev.MASK64)
            perm = list(range(n_ord))
            for idx in range(n_ord - 1, 0, -1):
                st, j_idx = ev._splitmix64_bounded(st, idx + 1)
                perm[idx], perm[j_idx] = perm[j_idx], perm[idx]
            odd_cnt = sum(1 for val in perm[:k_sz] if (val & 1) == 1)
            self.assertGreater(100 * odd_cnt, 45 * k_sz)
            self.assertLess(100 * odd_cnt, 55 * k_sz)

    def test_cli_3x_isolated_determinism(self) -> None:
        verifier = os.path.join(SCRIPT_DIR, "erh_tensor_verify.py")
        outs: List[bytes] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, verifier, "--check", "--json"],
                check=True,
                capture_output=True,
            )
            outs.append(proc.stdout)
        self.assertEqual(outs[0], self.cert_bytes)
        self.assertEqual(outs[0], outs[1])
        self.assertEqual(outs[0], outs[2])

    def test_strict_iso_c11_o3_and_sanitizers_byte_parity(self) -> None:
        gcc = shutil.which("gcc")
        self.assertIsNotNone(gcc, "gcc is required for ISO C11 parity verification")
        src_c = os.path.join(SCRIPT_DIR, "src", "erh_tensor_cert.c")
        with tempfile.TemporaryDirectory() as td:
            bin_o3 = os.path.join(td, "erh_tensor_cert_o3")
            bin_san = os.path.join(td, "erh_tensor_cert_san")
            subprocess.run(
                [gcc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O3", src_c, "-o", bin_o3],
                check=True,
            )
            subprocess.run(
                [
                    gcc,
                    "-std=c11",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-pedantic",
                    "-O1",
                    "-g",
                    "-fsanitize=address,undefined",
                    "-fno-sanitize-recover=all",
                    "-fno-omit-frame-pointer",
                    src_c,
                    "-o",
                    bin_san,
                ],
                check=True,
            )
            p_chk = subprocess.run([bin_o3, "--check"], check=True, capture_output=True, text=True)
            self.assertIn("ERH_TENSOR_C11_CHECK_PASS=1", p_chk.stdout)
            p_o3 = subprocess.run([bin_o3, "--json"], check=True, capture_output=True)
            p_san = subprocess.run([bin_san, "--json"], check=True, capture_output=True)
            self.assertEqual(p_o3.stdout, self.cert_bytes)
            self.assertEqual(p_san.stdout, self.cert_bytes)

    def test_ast_c11_lean_and_file_hygiene(self) -> None:
        slash = chr(47)
        rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
        rx_users = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
        rx_secret = re.compile(
            r"(?:hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}|"
            r"github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
        )
        for fname in ("erh_tensor_verify.py", "test_erh_tensor.py"):
            fpath = os.path.join(SCRIPT_DIR, fname)
            with open(fpath, "r", encoding="utf-8") as fh:
                txt = fh.read()
            self.assertNotIn("\r", txt)
            self.assertIsNone(rx_home.search(txt))
            self.assertIsNone(rx_users.search(txt))
            self.assertIsNone(rx_secret.search(txt))
            tree = ast.parse(txt, filename=fname)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"Bare assert in {fname}")
                self.assertNotIsInstance(node, ast.Div, f"True division in {fname}")
                self.assertNotIsInstance(node, ast.Pow, f"Power operator in {fname}")
                if isinstance(node, ast.Constant):
                    self.assertNotIsInstance(node.value, float, f"Float literal in {fname}")

        c_path = os.path.join(SCRIPT_DIR, "src", "erh_tensor_cert.c")
        with open(c_path, "r", encoding="utf-8") as fh:
            c_txt = fh.read()
        self.assertNotIn("\r", c_txt)
        for bad_c in (r"\b__int128\b", r"\bdouble\b", r"\bfloat\b", r"math\.h"):
            self.assertIsNone(re.search(bad_c, c_txt), f"Forbidden C11 token {bad_c}")

        lean_path = os.path.join(SCRIPT_DIR, "ErhTensor.lean")
        verify_path = os.path.join(SCRIPT_DIR, "VerifyAxioms.lean")
        log_path = os.path.join(SCRIPT_DIR, "axiom_audit.log")
        self.assertTrue(os.path.exists(lean_path), "ErhTensor.lean is required")
        with open(lean_path, "r", encoding="utf-8") as fh:
            lean_txt = fh.read()
        for bad_l in (
            r"\bsorry\b",
            r"\badmit\b",
            r"\bnative_decide\b",
            r"^axiom\s",
            r"^import\s+Mathlib",
            r"^\s*(?:local\s+)?macro\b",
            r"^\s*(?:local\s+)?notation\b",
            r"^\s*(?:local\s+)?elab\b",
        ):
            self.assertIsNone(re.search(bad_l, lean_txt, flags=re.MULTILINE), f"Forbidden Lean token {bad_l}")
        thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)\b", lean_txt, flags=re.MULTILINE)
        self.assertGreater(len(thms), 0)
        with open(verify_path, "r", encoding="utf-8") as fh:
            v_txt = fh.read()
        checked = re.findall(r"^#print axioms ErhTensor\.([A-Za-z0-9_']+)\b", v_txt, flags=re.MULTILINE)
        self.assertEqual(checked, thms)
        with open(log_path, "r", encoding="utf-8") as fh:
            log_lines = [ln for ln in fh.read().splitlines() if ln.strip()]
        self.assertEqual(len(log_lines), len(thms))
        for ln in log_lines:
            self.assertTrue(ln.endswith(" does not depend on any axioms"), f"Non-zero axiom line: {ln}")

    def test_fifty_six_genuine_single_site_source_mutants_all_killed(self) -> None:
        src_path = os.path.join(SCRIPT_DIR, "erh_tensor_verify.py")
        with open(src_path, "r", encoding="utf-8") as fh:
            src = fh.read()

        base_split = self.cert["placed_tensor_split"]
        base_ic = self.cert["infimal_convolution_monoid"]
        base_alg = self.cert["algebraic_constants_and_groups"]
        base_u2_g1 = self.cert["ruzsa_weyl_u2_probe"]["groups"][0]
        base_primes_600 = self.primes_small

        def run_split(ns: Dict[str, object]) -> bool:
            fn: Callable[[], Dict[str, object]] = ns["verify_placed_tensor_split"]  # type: ignore[assignment]
            return fn() != base_split

        def run_ic(ns: Dict[str, object]) -> bool:
            fn: Callable[[], Dict[str, object]] = ns["verify_infimal_convolution"]  # type: ignore[assignment]
            return fn() != base_ic

        def run_alg(ns: Dict[str, object]) -> bool:
            fn: Callable[[], Dict[str, object]] = ns["verify_algebraic_constants_and_groups"]  # type: ignore[assignment]
            return fn() != base_alg

        def run_u2_g1(ns: Dict[str, object]) -> bool:
            rej = ns["_verify_splitmix64_rejection"]
            rej()  # type: ignore[operator]
            fn = ns["_probe_u2_group"]
            out = fn("K7_p5_q101", 5, 101, 1, -2, -1, 21)  # type: ignore[operator]
            return out != base_u2_g1

        def run_cheb_helpers(ns: Dict[str, object]) -> bool:
            sieve = ns["_sieve_primes"]
            if sieve(850) != base_primes_600:  # type: ignore[operator]
                return True
            is_in = ns["_is_inert_field"]
            has_r = ns["_poly_has_root_fp"]
            cnorm = ns["cubic_norm_mod"]
            fields = (
                ("K7", 1, -2, -1, 7),
                ("K9", 0, -3, 1, 3),
                ("K13", 1, -4, 1, 13),
                ("S3_x3m2", 0, 0, -2, 6),
            )
            for fid, c2, c1, c0, ram in fields:
                for p in base_primes_600:
                    if p > 120 or ram % p == 0:
                        continue
                    if is_in(fid, p) != (not has_r(c2, c1, c0, p)):  # type: ignore[operator]
                        return True
            for u0 in range(5):
                for u1 in range(5):
                    for u2 in range(5):
                        if cnorm(u0, u1, u2, 1, -2, -1, 5) != ev.cubic_norm_mod(u0, u1, u2, 1, -2, -1, 5):  # type: ignore[operator]
                            return True
            return False

        # 56 genuine single-site source-code mutations across all 5 verification modules
        mutants: Tuple[Tuple[str, str, str, Callable[[Dict[str, object]], bool]], ...] = (
            # Group 1: Placed-tensor split (12 mutants)
            ("sp01_support_lt", "        if v > best:", "        if v < best:", run_split),
            ("sp02_support_sub", "        v = x * px + y * py", "        v = x * px - y * py", run_split),
            ("sp03_mean_width_sub", "        total += w * support_fn(pts, px, py)", "        total -= w * support_fn(pts, px, py)", run_split),
            ("sp04_split_max", "        m = ha if ha < hb else hb", "        m = ha if ha > hb else hb", run_split),
            ("sp05_split_add", "        diff = m - hu", "        diff = m + hu", run_split),
            ("sp06_split_ge", "        if diff > 0:", "        if diff < 0:", run_split),
            ("sp07_mink_scale", "            out.append((ax + bx, ay + by))", "            out.append((ax + 2 * bx, ay + by))", run_split),
            ("sp08_dir_norm", "        if w < 0 or px * px + py * py != 4225:", "        if w < 0 or px * px + py * py != 4224:", run_split),
            ("sp09_lhs_gap_sign", "        lhs_gap = w_ua + w_ub - w_u - w_uab", "        lhs_gap = w_ua + w_ub - w_u + w_uab", run_split),
            ("sp10_dir_balance", "    (1, 65, 0),", "    (2, 65, 0),", run_split),
            ("sp11_trans_shift", "        a_trans = tuple((x + 7, y - 11) for x, y in a_pts)", "        a_trans = tuple((2 * x + 7, y - 11) for x, y in a_pts)", run_split),
            ("sp12_col_y", "    col_set = ((-4, 0), (0, 0), (5, 0))", "    col_set = ((-4, 0), (0, 1), (5, 0))", run_split),
            # Group 2: Infimal convolution monoid (10 mutants)
            ("ic01_tadd_sub", "    return a + b", "    return a - b", run_ic),
            ("ic02_tmin_gt", "    return a if a < b else b", "    return a if a > b else b", run_ic),
            ("ic03_prefix_gt", "            if cand < best:\n                best = cand\n        out[x] = best\n    return out\n\n\ndef _inf_conv_cyclic", "            if cand > best:\n                best = cand\n        out[x] = best\n    return out\n\n\ndef _inf_conv_cyclic", run_ic),
            ("ic04_prefix_range", "        for y in range(x + 1):", "        for y in range(x):", run_ic),
            ("ic05_prefix_idx", "            cand = _t_add(f[y], g[x - y])", "            cand = _t_add(f[y], g[y])", run_ic),
            ("ic06_cyclic_mod", "            z = (x - y) % m", "            z = (x + y) % m", run_ic),
            ("ic07_cyclic_gt", "            cand = _t_add(f[y], g[z])\n            if cand < best:", "            cand = _t_add(f[y], g[z])\n            if cand > best:", run_ic),
            ("ic08_delta_one", "    delta = [0] + [INF_SENTINEL] * (n - 1)", "    delta = [1] + [INF_SENTINEL] * (n - 1)", run_ic),
            ("ic09_dc_one", "    dc = [0] + [INF_SENTINEL] * (m - 1)", "    dc = [1] + [INF_SENTINEL] * (m - 1)", run_ic),
            ("ic10_mono_shift", "    f2 = [v + 2 if v < INF_SENTINEL else INF_SENTINEL for v in f]", "    f2 = [v % 2 if v < INF_SENTINEL else INF_SENTINEL for v in f]", run_ic),
            # Group 3: Foote-Murty, Delta, Mirror Gain, Ruzsa Algebraic Core (16 mutants)
            ("al01_fm_c3_cond", "                if n0 >= 0 and n1 >= 0 and n2 >= 0:", "                if n0 >= -1 and n1 >= 0 and n2 >= 0:", run_alg),
            ("al02_fm_s3_mk", "                    mk = n0 + n1 + 2 * n2\n", "                    mk = n0 + n1 + n2\n", run_alg),
            ("al03_fm_d4_mk", "                            mk = n0 + n1 + n2 + n3 + 2 * n4", "                            mk = n0 + n1 + n2 + n3 + n4", run_alg),
            ("al04_fm_a4_mk", "                        mk = n0 + n1 + n2 + 3 * n3", "                        mk = n0 + n1 + n2 + 2 * n3", run_alg),
            ("al05_fm_s4_mk", "                            mk = n0 + n1 + 2 * n2 + 3 * n3 + 3 * n4", "                            mk = n0 + n1 + 2 * n2 + 2 * n3 + 3 * n4", run_alg),
            ("al06_delta_pq", "    p_d, q_d = 27, 500", "    p_d, q_d = 28, 500", run_alg),
            ("al07_delta_coeff", "    margin_27_1000 = t_inner * t_inner - 320 * p_d * p_d * q_d * q_d", "    margin_27_1000 = t_inner * t_inner - 321 * p_d * p_d * q_d * q_d", run_alg),
            ("al08_s10_hi", "    s10_hi = Fraction(31622777, 10_000_000)", "    s10_hi = Fraction(31622776, 10_000_000)", run_alg),
            ("al09_s5_lo", "    s5_lo = Fraction(22360679, 10_000_000)", "    s5_lo = Fraction(22360680, 10_000_000)", run_alg),
            ("al10_mirror_t2", "        (2, 36286, 36287, 14142135, 14142136, 22360679, 22360680),", "        (2, 36285, 36287, 14142135, 14142136, 22360679, 22360680),", run_alg),
            ("al11_mirror_cleared", "        cleared_diff = 2 * (t_val * t_val + 1) - (t_val + 1) * (t_val + 1)", "        cleared_diff = 2 * (t_val * t_val + 1) - (t_val - 1) * (t_val + 1)", run_alg),
            ("al12_defect_e", "                e = a + b - c", "                e = a + b + c", run_alg),
            ("al13_defect_rhs", "                    rhs = (c - a) * (b - c) * q_coeff", "                    rhs = (c - a) * (b + c) * q_coeff", run_alg),
            ("al14_lag4_w0", "        w0 = -(a2 - a1) * (a3 - a1) * (a3 - a2)", "        w0 = (a2 - a1) * (a3 - a1) * (a3 - a2)", run_alg),
            ("al15_lag4_vand", "        vand = (a1 - a0) * (a2 - a0) * (a3 - a0) * (a2 - a1) * (a3 - a1) * (a3 - a2)", "        vand = -(a1 - a0) * (a2 - a0) * (a3 - a0) * (a2 - a1) * (a3 - a1) * (a3 - a2)", run_alg),
            ("al16_lag5_no_alt", "            prod = 1 if (idx % 2 == 0) else -1", "            prod = 1", run_alg),
            # Group 4: Chebotarev, Cubic Norm, Sieve, Frobenius rules (11 mutants)
            ("ch01_sieve_start", "            start = i * i", "            start = i * i + i", run_cheb_helpers),
            ("ch02_sieve_bound", "    for i in range(2, r + 1):", "    for i in range(2, r):", run_cheb_helpers),
            ("ch03_poly_root", "        val = ((((x + c2) * x + c1) * x) + c0) % p", "        val = ((((x + c2) * x + c1) * x) - c0) % p", run_cheb_helpers),
            ("ch04_cnorm_a01", "    a01, a11, a21 = -c0 * u2, u0 - c1 * u2, u1 - c2 * u2", "    a01, a11, a21 = c0 * u2, u0 - c1 * u2, u1 - c2 * u2", run_cheb_helpers),
            ("ch05_cnorm_a02", "    a02 = -c0 * u1 + c2 * c0 * u2", "    a02 = -c0 * u1 - c2 * c0 * u2", run_cheb_helpers),
            ("ch06_cnorm_a12", "    a12 = -c1 * u1 + (c2 * c1 - c0) * u2", "    a12 = -c1 * u1 + (c2 * c1 + c0) * u2", run_cheb_helpers),
            ("ch07_cnorm_det", "        - a01 * (a10 * a22 - a12 * a20)", "        + a01 * (a10 * a22 - a12 * a20)", run_cheb_helpers),
            ("ch08_inert_k7", "        return p != 7 and (p % 7) in (2, 3, 4, 5)", "        return p != 7 and (p % 7) in (2, 3, 4, 1)", run_cheb_helpers),
            ("ch09_inert_k9", "        return p != 3 and (p % 9) in (2, 4, 5, 7)", "        return p != 3 and (p % 9) in (1, 4, 5, 7)", run_cheb_helpers),
            ("ch10_inert_k13", "        return p != 13 and (p % 13) not in (1, 5, 8, 12)", "        return p != 13 and (p % 13) not in (1, 5, 8, 11)", run_cheb_helpers),
            ("ch11_inert_s3", "        return p >= 5 and (p % 3 == 1) and (pow(2, (p - 1) // 3, p) != 1)", "        return p >= 5 and (p % 3 == 1) and (pow(2, (p - 1) // 3, p) == 1)", run_cheb_helpers),
            # Group 5: Ruzsa-Weyl U^2 vs 4-AP probe & rejection sampling (7 mutants)
            ("u201_phase_linear", "            r = (y * y * p - pv * q) % pq", "            r = (y * p - pv * q) % pq", run_u2_g1),
            ("u202_window_mul", "            if 2 * alpha_den * d0 < pq:", "            if alpha_den * d0 < pq:", run_u2_g1),
            ("u203_u24_sub", "    u24_num = n_tot * energy - sz * sz * sz * sz", "    u24_num = n_tot * energy + sz * sz * sz * sz", run_u2_g1),
            ("u204_ap3_step", "            y2 = (2 * y1 - y0) % q\n            if in_a[vi2 * q + y2]:", "            y2 = (2 * y1 + y0) % q\n            if in_a[vi2 * q + y2]:", run_u2_g1),
            ("u205_ap4_step", "                y3 = (3 * y1 - 2 * y0) % q\n                if in_a[vi3 * q + y3]:", "                y3 = (3 * y1 - y0) % q\n                if in_a[vi3 * q + y3]:", run_u2_g1),
            ("u206_sm64_const", "    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64", "    z = ((z ^ (z >> 27)) * 0x94D049BB133111ED) & MASK64", run_u2_g1),
            ("u207_rej_bypass", "        if z >= rem:", "        if z >= 0:", run_u2_g1),
        )

        self.assertEqual(len(mutants), 56)
        killed = 0
        survivors: List[str] = []
        for name, target, replacement, check_fn in mutants:
            ns = _load_mutated_module(src, target, replacement)
            is_killed = False
            try:
                is_killed = check_fn(ns)
            except (RuntimeError, ValueError, ZeroDivisionError):
                is_killed = True
            if is_killed:
                killed += 1
            else:
                survivors.append(name)

        self.assertEqual(survivors, [], f"Surviving mutants: {survivors}")
        self.assertEqual(killed, 56)


if __name__ == "__main__":
    unittest.main()
