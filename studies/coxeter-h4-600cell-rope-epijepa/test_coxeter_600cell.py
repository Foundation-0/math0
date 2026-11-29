#!/usr/bin/env python3
"""Coxeter H4 600-Cell / V720 / RoPE-Hopf / EpiJEPA Unit & Mutation-Kill Test Suite.

Zero bare `assert`s (`unittest.TestCase` only), zero floats, zero `unix_home_path`
leaks, LF-only, R4-clean under `-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import shutil
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_coxeter_600cell as verifier


def _copy_study_minimal(dst: Path) -> None:
    dst.joinpath("Coxeter600CellHopfEpiJEPA").mkdir(parents=True, exist_ok=True)
    for rel in (
        "README.md",
        "coxeter_600cell_spec.md",
        "Coxeter600CellHopfEpiJEPA.lean",
        "Coxeter600CellHopfEpiJEPA/Poly.lean",
        "VerifyAxioms.lean",
        "axiom_audit.log",
        "lake-manifest.json",
        "lakefile.toml",
        "lean-toolchain",
        "verify_coxeter_600cell.py",
        "test_coxeter_600cell.py",
    ):
        src = STUDY_DIR.joinpath(rel)
        if src.is_file():
            shutil.copy2(src, dst.joinpath(rel))


def _make_fake_runner(
    axiom_text: str,
    ver_rc: int = 0,
    ver_out: str = "Lean (version 4.36.0, Release)\n",
    build_rc: int = 0,
    chk_rc: int = 0,
    ax_rc: int = 0,
):
    def _runner(cmd: list[str], cwd: Path, timeout: int = 180) -> tuple[int, str, str]:
        if cmd[:2] == ["lean", "--version"]:
            return ver_rc, ver_out, ""
        if cmd[:2] == ["lake", "build"]:
            return build_rc, "", "build failed" if build_rc != 0 else ""
        if "leanchecker" in cmd:
            return chk_rc, "", "checker failed" if chk_rc != 0 else ""
        if "VerifyAxioms.lean" in cmd:
            return ax_rc, axiom_text, "ax failed" if ax_rc != 0 else ""
        raise verifier.VerifyError(f"Unexpected cmd: {cmd}")

    return _runner


class TestCoxeterPrimitivesAndIO(unittest.TestCase):
    def test_int_pow_and_frac_pow(self) -> None:
        self.assertEqual(verifier.int_pow(2, 0), 1)
        self.assertEqual(verifier.int_pow(2, 10), 1024)
        self.assertEqual(verifier.int_pow(3, 5), 243)
        self.assertEqual(verifier.frac_pow(Fraction(3, 2), 3), Fraction(27, 8))
        with self.assertRaisesRegex(verifier.VerifyError, "strict int"):
            verifier.int_pow(True, 2)
        with self.assertRaisesRegex(verifier.VerifyError, "strict int"):
            verifier.int_pow(2, True)
        with self.assertRaisesRegex(verifier.VerifyError, "nonneg exponent"):
            verifier.int_pow(2, -1)
        with self.assertRaisesRegex(verifier.VerifyError, "Fraction base"):
            verifier.frac_pow(3, 2)

    def test_parse_bounded_int_edges(self) -> None:
        self.assertEqual(verifier.parse_bounded_int(" 42 "), 42)
        self.assertEqual(verifier.parse_bounded_int("-7"), -7)
        self.assertEqual(verifier.parse_bounded_int("1234", max_digits=4), 1234)
        self.assertTrue(verifier._strict_int_eq(1, 1))
        self.assertFalse(verifier._strict_int_eq(True, 1))
        self.assertFalse(verifier._strict_int_eq(2, 1))
        with self.assertRaisesRegex(verifier.VerifyError, "must be str"):
            verifier.parse_bounded_int(123)
        with self.assertRaisesRegex(verifier.VerifyError, "Empty integer"):
            verifier.parse_bounded_int("   ")
        with self.assertRaisesRegex(verifier.VerifyError, "Non-digit"):
            verifier.parse_bounded_int("+")
        with self.assertRaisesRegex(verifier.VerifyError, "Non-digit"):
            verifier.parse_bounded_int("12a")
        with self.assertRaisesRegex(verifier.VerifyError, "Non-digit"):
            verifier.parse_bounded_int("\u00b2")
        with self.assertRaisesRegex(verifier.VerifyError, "Non-digit"):
            verifier.parse_bounded_int("\u0663")
        with self.assertRaisesRegex(verifier.VerifyError, "exceeds max_digits"):
            verifier.parse_bounded_int("12345", max_digits=4)

    def test_read_utf8_no_crlf_and_atomic_write(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            good = root.joinpath("good.txt")
            verifier.atomic_write_text(good, "hello\n")
            self.assertEqual(verifier.read_utf8_no_crlf(good), "hello\n")
            with self.assertRaisesRegex(verifier.VerifyError, "CR forbidden"):
                verifier.atomic_write_text(good, "bad\r\n")
            bad_elf = root.joinpath("elf.bin")
            bad_elf.write_bytes(b"\x7fELF\x02\x01\x01\x00")
            with self.assertRaisesRegex(verifier.VerifyError, "ELF binary forbidden"):
                verifier.read_utf8_no_crlf(bad_elf)
            bad_cr = root.joinpath("cr.txt")
            bad_cr.write_bytes(b"a\rb\n")
            with self.assertRaisesRegex(verifier.VerifyError, "CR byte forbidden"):
                verifier.read_utf8_no_crlf(bad_cr)
            bad_utf = root.joinpath("bad.bin")
            bad_utf.write_bytes(b"\xff\xfe")
            with self.assertRaisesRegex(verifier.VerifyError, "Invalid UTF-8"):
                verifier.read_utf8_no_crlf(bad_utf)

    def test_json_strict_and_eq(self) -> None:
        parsed = verifier.load_json_strict('{"a": 1, "b": [true, "x"]}')
        self.assertTrue(verifier.strict_json_eq(parsed, {"a": 1, "b": [True, "x"]}))
        self.assertFalse(verifier.strict_json_eq(True, 1))
        self.assertFalse(verifier.strict_json_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(verifier.strict_json_eq({"a": 1}, {"b": 1}))
        self.assertFalse(verifier.strict_json_eq([1, 2], [1]))
        self.assertFalse(verifier.strict_json_eq([1, 2], [1, 3]))
        with self.assertRaisesRegex(verifier.VerifyError, "Duplicate JSON key"):
            verifier.load_json_strict('{"k": 1, "k": 2}')
        with self.assertRaisesRegex(verifier.VerifyError, "Forbidden JSON constant"):
            verifier.load_json_strict('{"k": NaN}')
        with self.assertRaisesRegex(verifier.VerifyError, "Forbidden JSON constant"):
            verifier.load_json_strict('{"k": Infinity}')
        with self.assertRaisesRegex(verifier.VerifyError, "Invalid JSON"):
            verifier.load_json_strict("{broken")

    def test_zphi_type_and_sign_guards(self) -> None:
        self.assertEqual(verifier.ZPhi(0, 0).sign(), 0)
        self.assertEqual(verifier.ZPhi(1, 0).sign(), 1)
        self.assertEqual(verifier.ZPhi(-1, 0).sign(), -1)
        self.assertEqual(verifier.ZPhi(2, -1).sign(), 1)
        self.assertEqual(verifier.ZPhi(1, -1).sign(), -1)
        self.assertEqual(verifier.ZPhi(-1, 1).sign(), 1)
        self.assertEqual(verifier.ZPhi(-2, 1).sign(), -1)
        self.assertFalse(verifier.ZPhi(1, 0) == 1)
        with self.assertRaisesRegex(verifier.VerifyError, "strict int"):
            verifier.ZPhi(True, 0)
        with self.assertRaisesRegex(verifier.VerifyError, "strict int"):
            verifier.ZPhi(0, False)
        with self.assertRaisesRegex(verifier.VerifyError, "Non-even"):
            verifier.zphi_qmul_half((verifier.Z1, verifier.Z0, verifier.Z0, verifier.Z0), (verifier.Z1, verifier.Z0, verifier.Z0, verifier.Z0))
        self.assertEqual(verifier.ZPhiSqrt2(verifier.Z0, verifier.Z0).sign(), 0)
        self.assertEqual(verifier.ZPhiSqrt2(verifier.Z1, verifier.Z0).sign(), 1)
        self.assertEqual(verifier.ZPhiSqrt2(-verifier.Z1, verifier.Z0).sign(), -1)
        self.assertEqual(verifier.ZPhiSqrt2(verifier.Z2, -verifier.Z1).sign(), 1)
        self.assertEqual(verifier.ZPhiSqrt2(verifier.Z1, -verifier.Z1).sign(), -1)
        self.assertEqual(verifier.ZPhiSqrt2(-verifier.Z1, verifier.Z1).sign(), 1)
        self.assertEqual(verifier.ZPhiSqrt2(-verifier.Z2, verifier.Z1).sign(), -1)
        self.assertEqual(-verifier.ZPhiSqrt2(verifier.Z1, verifier.Z2), verifier.ZPhiSqrt2(-verifier.Z1, -verifier.Z2))
        self.assertFalse(verifier.ZPhiSqrt2(verifier.Z1, verifier.Z0) == 1)
        with self.assertRaisesRegex(verifier.VerifyError, "must be ZPhi"):
            verifier.ZPhiSqrt2(1, verifier.Z0)
        with self.assertRaisesRegex(verifier.VerifyError, "must be ZPhi"):
            verifier.ZPhiSqrt2(verifier.Z0, 1)


class TestCoxeterFamily1Exact600CellV720(unittest.TestCase):
    def setUp(self) -> None:
        self.v120 = verifier.build_v120_x2()
        self.v0 = (verifier.Z2, verifier.Z0, verifier.Z0, verifier.Z0)
        self.v1 = (verifier.ZPHI, verifier.Z1, verifier.ZPHI_INV, verifier.Z0)
        self.v2 = (verifier.ZPHI, verifier.Z0, verifier.Z1, verifier.ZPHI_INV)
        self.v3 = (verifier.ZPHI, verifier.ZPHI_INV, verifier.Z0, verifier.Z1)
        self.cell = (self.v0, self.v1, self.v2, self.v3)
        self.w_star = (verifier.ZPhi(1, 2), verifier.Z1, verifier.Z1, verifier.Z1)
        self.gens = ((verifier.Z0, verifier.Z2, verifier.Z0, verifier.Z0), (verifier.Z0, verifier.Z0, verifier.Z2, verifier.Z0), (verifier.Z1, verifier.Z1, verifier.Z1, verifier.Z1), self.v1)
        self.v600 = verifier.build_v600_from_v120(self.v120)

    def test_family1_pass(self) -> None:
        res = verifier.verify_family1_600cell_v720()
        self.assertEqual(res["v120_count"], 120)
        self.assertEqual(res["v120_closure_pairs"], 14400)
        self.assertEqual(res["v120_tetrahedral_cells"], 600)
        self.assertEqual(res["v600_distinct_count"], 600)
        self.assertEqual(res["v720_union_count"], 720)
        self.assertEqual(res["v720_qstar_v120_hits"], 1)
        self.assertEqual(res["v720_qstar_v600_hits"], 5)
        self.assertEqual(res["w_star_max_dot_hits"], 4)
        self.assertTrue(res["v720_mc_136_obstruction_verified"])

    def test_family1_closure_and_cell_guards(self) -> None:
        with self.assertRaisesRegex(verifier.VerifyError, "cardinality mismatch"):
            verifier.verify_v120_closure_and_cells(self.v120[:119], self.gens)
        with self.assertRaisesRegex(verifier.VerifyError, "duplicate vertices"):
            verifier.verify_v120_closure_and_cells(self.v120[:119] + [self.v120[0]], self.gens)
        bad_norm = [(verifier.ZPhi(3, 0), verifier.Z0, verifier.Z0, verifier.Z0)] + self.v120[1:]
        with self.assertRaisesRegex(verifier.VerifyError, "norm\\^2 != 4"):
            verifier.verify_v120_closure_and_cells(bad_norm, self.gens)
        neg_v0 = (-self.v0[0], verifier.Z0, verifier.Z0, verifier.Z0)
        odd_golden = (verifier.ZPHI, verifier.ZPHI_INV, verifier.Z1, verifier.Z0)
        missing_anti = [odd_golden if v == neg_v0 else v for v in self.v120]
        with self.assertRaisesRegex(verifier.VerifyError, "missing antipodal"):
            verifier.verify_v120_closure_and_cells(missing_anti, self.gens)
        neg_odd = (-odd_golden[0], -odd_golden[1], -odd_golden[2], -odd_golden[3])
        v0_alt = self.v120[2]
        neg_alt = (-v0_alt[0], -v0_alt[1], -v0_alt[2], -v0_alt[3])
        broken_closure = [odd_golden if v == v0_alt else (neg_odd if v == neg_alt else v) for v in self.v120]
        with self.assertRaisesRegex(verifier.VerifyError, "2I quaternion closure"):
            verifier.verify_v120_closure_and_cells(broken_closure, self.gens)
        with self.assertRaisesRegex(verifier.VerifyError, "orbit size"):
            verifier.verify_v120_closure_and_cells(self.v120, (self.gens[0], self.gens[1]))
        with self.assertRaisesRegex(verifier.VerifyError, "exceeds packing bound"):
            verifier.verify_v120_closure_and_cells(self.v120, self.gens, max_pack_dot=verifier.Z1)
        with self.assertRaisesRegex(verifier.VerifyError, "Nearest-neighbor degree"):
            verifier.verify_v120_closure_and_cells(self.v120, self.gens, expected_nn=11)
        with self.assertRaisesRegex(verifier.VerifyError, "cell sum norm\\^2"):
            verifier.verify_v120_closure_and_cells(self.v120, self.gens, expected_cell_norm2=verifier.ZPhi(16, 25))
        with self.assertRaisesRegex(verifier.VerifyError, "Tetrahedral cell count"):
            verifier.verify_v120_closure_and_cells(self.v120, self.gens, expected_cells=599)

    def test_family1_covering_and_v720_guards(self) -> None:
        with self.assertRaisesRegex(verifier.VerifyError, "must have 4 vertices"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell[:3], self.w_star)
        bad_cell = (self.v0, self.v1, self.v2, (-self.v0[0], verifier.Z0, verifier.Z0, verifier.Z0))
        with self.assertRaisesRegex(verifier.VerifyError, "edge dot != 2\\*phi"):
            verifier.verify_covering_and_v720_bounds(self.v120, bad_cell, self.w_star)
        with self.assertRaisesRegex(verifier.VerifyError, "witness norm\\^2"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, (verifier.Z2, verifier.Z1, verifier.Z1, verifier.Z1))
        huge_v = [(verifier.ZPhi(10, 0), verifier.Z0, verifier.Z0, verifier.Z0)] + self.v120[1:]
        with self.assertRaisesRegex(verifier.VerifyError, "exceeds 2\\+4\\*phi"):
            verifier.verify_covering_and_v720_bounds(huge_v, self.cell, self.w_star)
        no_v3 = [v for v in self.v120 if v != self.v3]
        with self.assertRaisesRegex(verifier.VerifyError, "maximizing vertices"):
            verifier.verify_covering_and_v720_bounds(no_v3, self.cell, self.w_star)
        other_w = (-self.w_star[0], self.w_star[1], self.w_star[2], self.w_star[3])
        with self.assertRaisesRegex(verifier.VerifyError, "edge-midpoint"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, other_w)
        with self.assertRaisesRegex(verifier.VerifyError, "theta_cov\\) lower"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cov_lo_num=8568)
        with self.assertRaisesRegex(verifier.VerifyError, "theta_cov\\) upper"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cov_hi_num=8567)
        with self.assertRaisesRegex(verifier.VerifyError, "18 deg\\) lower"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, pack_lo_num=9046)
        with self.assertRaisesRegex(verifier.VerifyError, "18 deg\\) upper"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, pack_hi_num=9045)
        # Exact tie and strict fail on verify_chord_ratio_strict_gt (kills > -> >= AND guard deletion)
        with self.assertRaisesRegex(verifier.VerifyError, "Chord underestimate"):
            verifier.verify_chord_ratio_strict_gt(0, 0, 1, 1)
        with self.assertRaisesRegex(verifier.VerifyError, "Chord underestimate"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, chord_min_pct=124)
        with self.assertRaisesRegex(verifier.VerifyError, "Cone test ray must be nonzero"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cone_rays=((verifier.Z0, verifier.Z0, verifier.Z0, verifier.Z0),))
        with self.assertRaisesRegex(verifier.VerifyError, "global cone covering"):
            verifier.verify_covering_and_v720_bounds(self.v120, self.cell, self.w_star, cone_cov_num=verifier.ZPhi(3, 3))

    def test_family1_v600_and_v720_qstar_guards(self) -> None:
        z0s = verifier.ZPhiSqrt2(verifier.Z0, verifier.Z0)
        z1s = verifier.ZPhiSqrt2(verifier.Z1, verifier.Z0)
        z2s = verifier.ZPhiSqrt2(verifier.Z2, verifier.Z0)
        res = verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1)
        self.assertEqual(res["v600_distinct_count"], 600)
        self.assertEqual(res["v720_union_count"], 720)
        self.assertEqual(res["v720_disjoint_pairs_checked"], 72000)
        self.assertEqual(res["v720_qstar_v120_hits"], 1)
        self.assertEqual(res["v720_qstar_v600_hits"], 5)
        with self.assertRaisesRegex(verifier.VerifyError, "V600 count mismatch"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600[:599], self.v0, self.v1)
        with self.assertRaisesRegex(verifier.VerifyError, "duplicate dual centers"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600[:599] + [self.v600[0]], self.v0, self.v1)
        with self.assertRaisesRegex(verifier.VerifyError, "Cauchy-Schwarz disjointness"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=verifier.ZPhi(4, 2))
        bad_u = [(verifier.ZPhi(3, 0), verifier.Z0, verifier.Z0, verifier.Z0)] + self.v600[1:]
        with self.assertRaisesRegex(verifier.VerifyError, "dual center norm\\^2 != 8"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, bad_u, self.v0, self.v1)
        with self.assertRaisesRegex(verifier.VerifyError, "V600-V120 dot exceeds"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=verifier.ZPhi(2, 1))
        with self.assertRaisesRegex(verifier.VerifyError, "V120 hit count != 4"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, max_dual_dot=verifier.ZPhi(4, 1))
        with self.assertRaisesRegex(verifier.VerifyError, "dot exceeds unit bound"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z2s, z0s, z0s, z0s))
        with self.assertRaisesRegex(verifier.VerifyError, "hit counts != \\(1,5\\)"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z0s, z0s, z0s, z0s))
        with self.assertRaisesRegex(verifier.VerifyError, "hit counts != \\(1,5\\)"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, q_star_override=(z1s, z0s, z0s, z0s))
        with self.assertRaisesRegex(verifier.VerifyError, "algebraic bridge failed"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, expected_phi2_norm2=z0s)
        with self.assertRaisesRegex(verifier.VerifyError, "Voronoi corner lower"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, v720_lo_num=9424)
        with self.assertRaisesRegex(verifier.VerifyError, "Voronoi corner upper"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, v720_hi_num=9423)
        with self.assertRaisesRegex(verifier.VerifyError, "Machin pi upper bound"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, pi_hi_rat=Fraction(314, 100))
        atan5_hi = (
            Fraction(1, 5)
            - Fraction(1, 3 * verifier.int_pow(5, 3))
            + Fraction(1, 5 * verifier.int_pow(5, 5))
            - Fraction(1, 7 * verifier.int_pow(5, 7))
            + Fraction(1, 9 * verifier.int_pow(5, 9))
        )
        pi_machin_exact = 4 * (4 * atan5_hi - (Fraction(1, 239) - Fraction(1, 3 * verifier.int_pow(239, 3))))
        with self.assertRaisesRegex(verifier.VerifyError, "Machin pi upper bound"):
            verifier.verify_machin_taylor_cos2_136(pi_machin_exact, Fraction(9447, 10000))
        cos2_lo_exact = verifier.verify_machin_taylor_cos2_136(Fraction(355, 113), Fraction(9447, 10000))
        with self.assertRaisesRegex(verifier.VerifyError, "Machin\\+Taylor cos\\^2"):
            verifier.verify_machin_taylor_cos2_136(Fraction(355, 113), cos2_lo_exact)
        with self.assertRaisesRegex(verifier.VerifyError, "Machin\\+Taylor cos\\^2"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, angle136_num=9448)
        with self.assertRaisesRegex(verifier.VerifyError, "strictly exceed cos\\^2\\(18"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, pack_hi_num=9423)
        with self.assertRaisesRegex(verifier.VerifyError, "strictly below cos\\^2\\(13\\.6"):
            verifier.verify_v600_and_v720_voronoi_corner(self.v120, self.v600, self.v0, self.v1, angle136_num=9424)


class TestCoxeterFamily2HardwareLayout(unittest.TestCase):
    def test_family2_pass_and_guards(self) -> None:
        res = verifier.verify_family2_hardware_layout()
        self.assertEqual(res["c4_table1_bytes"], 66)
        self.assertEqual(res["v720_packet_bytes"], 64)
        self.assertEqual(res["lut_pressure_cut_factor"], 30)
        # Exact power-of-2 boundary for codebook_size <= 2^idx_bits (kills <= -> <)
        res_exact = verifier.verify_family2_hardware_layout(codebook_size=1024)
        self.assertEqual(res_exact["v720_packet_bytes"], 64)
        # uint16 packing bounds + unpack guard
        self.assertEqual(verifier.verify_uint16_packing(0, 0), 0)
        self.assertEqual(verifier.verify_uint16_packing(1023, 63), 65535)
        for bad_idx in (-1, 1024):
            with self.assertRaisesRegex(verifier.VerifyError, "10-bit range"):
                verifier.verify_uint16_packing(bad_idx, 0)
        for bad_rad in (-1, 64):
            with self.assertRaisesRegex(verifier.VerifyError, "6-bit range"):
                verifier.verify_uint16_packing(0, bad_rad)
        with self.assertRaisesRegex(verifier.VerifyError, "unpack mismatch"):
            verifier.verify_uint16_packing(5, 3, packed_override=999)
        with self.assertRaisesRegex(verifier.VerifyError, "unpack mismatch"):
            verifier.verify_uint16_packing(5, 3, packed_override=5 + 1024 * 4)
        with self.assertRaisesRegex(verifier.VerifyError, "unpack mismatch"):
            verifier.verify_uint16_packing(5, 3, packed_override=6 + 1024 * 3)
        with self.assertRaisesRegex(verifier.VerifyError, "bit count mismatch"):
            verifier.verify_family2_hardware_layout(c4_t1_bits=512)
        with self.assertRaisesRegex(verifier.VerifyError, "must fail cache-line"):
            verifier.verify_family2_hardware_layout(cache_line_bytes=66)
        with self.assertRaisesRegex(verifier.VerifyError, "cache lines != 2"):
            verifier.verify_family2_hardware_layout(cache_line_bytes=32)
        with self.assertRaisesRegex(verifier.VerifyError, "Unexpected alignment"):
            verifier.verify_family2_hardware_layout(cache_line_bytes=60)
        with self.assertRaisesRegex(verifier.VerifyError, "packet bits != 512"):
            verifier.verify_family2_hardware_layout(v720_rad_bits=5)
        with self.assertRaisesRegex(verifier.VerifyError, "not cache-line aligned"):
            verifier.verify_family2_hardware_layout(cache_line_bytes=61)
        with self.assertRaisesRegex(verifier.VerifyError, "cannot address codebook"):
            verifier.verify_family2_hardware_layout(codebook_size=1025)
        with self.assertRaisesRegex(verifier.VerifyError, "8B GQA-8"):
            verifier.verify_family2_hardware_layout(vram_8b_layers=31)
        with self.assertRaisesRegex(verifier.VerifyError, "Qwen2\\.5-3B"):
            verifier.verify_family2_hardware_layout(vram_3b_layers=35)
        with self.assertRaisesRegex(verifier.VerifyError, "exceed zero-spill"):
            verifier.verify_family2_hardware_layout(reg_cap=60)
        with self.assertRaisesRegex(verifier.VerifyError, "transposed LUT regs != 2"):
            verifier.verify_family2_hardware_layout(warp_lanes=64)
        with self.assertRaisesRegex(verifier.VerifyError, "pressure cut != 30x"):
            verifier.verify_family2_hardware_layout(antipodal_axes=58)


class TestCoxeterFamily3RoPEHopf(unittest.TestCase):
    def test_family3_pass_and_guards(self) -> None:
        res = verifier.verify_family3_rope_hopf_kbias()
        self.assertEqual(res["rope_hopf_cases_checked"], 54)
        self.assertEqual(res["sign_swap_discrepancy_q"], "-96/65")
        cl, sl = Fraction(3, 5), Fraction(4, 5)
        cr, sr = Fraction(5, 13), Fraction(12, 13)
        q = (Fraction(3, 7), Fraction(-5, 7), Fraction(11, 13), Fraction(2, 13))
        b = (Fraction(100), Fraction(-200), Fraction(300), Fraction(-400))
        qx = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7))
        with self.assertRaisesRegex(verifier.VerifyError, "must be unit norm"):
            verifier.verify_rope_hopf_case(Fraction(1), Fraction(1), cr, sr, q, b, qx)
        with self.assertRaisesRegex(verifier.VerifyError, "Two-sided quaternion RoPE"):
            verifier.verify_family3_rope_hopf_kbias(right_sign=-1)
        # Injectable operator failures isolating every identity guard
        p_r_inv_tok = (cr, -sr, Fraction(0), Fraction(0))
        bad_qmul_inv = lambda p, r: (Fraction(0), Fraction(0), Fraction(0), Fraction(0)) if r == p_r_inv_tok else verifier.q4_mul_f(p, r)
        with self.assertRaisesRegex(verifier.VerifyError, "pR\\^-1 angle-swap"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, qmul_fn=bad_qmul_inv)
        scaled_rope = lambda ca, sa, cb, sb, v: tuple(2 * x for x in verifier.rope4_f(ca, sa, cb, sb, v))
        scaled_qmul = lambda p, r: tuple(2 * x for x in verifier.q4_mul_f(p, r)) if r == (cr, sr, Fraction(0), Fraction(0)) or r == (cr, -sr, Fraction(0), Fraction(0)) else verifier.q4_mul_f(p, r)
        with self.assertRaisesRegex(verifier.VerifyError, "norm conservation"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, qmul_fn=scaled_qmul, rope_fn=scaled_rope)
        bad_hopf_left = lambda v: verifier.hopf_f(v) if v == q else (Fraction(99), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(verifier.VerifyError, "left S\\^1-fiber"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, hopf_fn=bad_hopf_left)
        q_left = verifier.q4_mul_f((cl, sl, Fraction(0), Fraction(0)), q)
        bad_hopf_right = lambda v: verifier.hopf_f(v) if (v == q or v == q_left) else (Fraction(99), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(verifier.VerifyError, "2\\*beta base-azimuth"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, hopf_fn=bad_hopf_right)
        nonlin_rope = lambda ca, sa, cb, sb, v: verifier.rope4_f(ca, sa, cb, sb, v) if v != tuple(q[i] + b[i] for i in range(4)) else (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(verifier.VerifyError, "bias independence"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, rope_fn=nonlin_rope)
        with self.assertRaisesRegex(verifier.VerifyError, "adjoint invariance"):
            verifier.verify_rope_hopf_case(cl, sl, cr, sr, q, b, qx, adjoint_sign=1)
        ca, sa = cl * cr - sl * sr, sl * cr + cl * sr
        cb, sb = cl * cr + sl * sr, sl * cr - cl * sr
        z4 = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        with self.assertRaisesRegex(verifier.VerifyError, "witness vector must be nonzero"):
            verifier.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, z4)
        with self.assertRaisesRegex(verifier.VerifyError, "must shift RoPE"):
            verifier.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, b, rope_fn=lambda a1, a2, a3, a4, v: z4)
        affine_rope = lambda a1, a2, a3, a4, v: (v[0] + Fraction(1, 3), v[1], v[2], v[3])
        with self.assertRaisesRegex(verifier.VerifyError, "quantErr\\(RoPE"):
            verifier.verify_kbias_quant_err_invariance(ca, sa, cb, sb, q, b, rope_fn=affine_rope)


class TestCoxeterFamily4AnnaEpiJEPAHeritage(unittest.TestCase):
    def test_family4_pass_and_guards(self) -> None:
        res = verifier.verify_family4_anna_epijepa_heritage()
        self.assertEqual(res["anna_antipodal_dirichlet"], 0)
        self.assertEqual(res["epijepa_gram_checks"], 12)
        self.assertEqual(res["epijepa_4x4_gap_at_eta1"], 11)
        self.assertEqual(
            verifier.det_exact_fraction([[Fraction(1), Fraction(1)], [Fraction(1), Fraction(1)]]),
            Fraction(0),
        )
        self.assertEqual(
            verifier.det_exact_fraction([[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]),
            Fraction(-1),
        )
        with self.assertRaisesRegex(verifier.VerifyError, "common sphere"):
            verifier.verify_anna_chordal(
                (Fraction(2), Fraction(0), Fraction(0), Fraction(0)),
                (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            )
        with self.assertRaisesRegex(verifier.VerifyError, "chordal Dirichlet"):
            verifier.verify_anna_chordal(
                (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
                (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
                dot_fn=lambda a, b: Fraction(99),
            )
        with self.assertRaisesRegex(verifier.VerifyError, "even n >= 4"):
            verifier.verify_family4_anna_epijepa_heritage(antipodal_rows=[(1, 1, 1, 1), (-1, -1, -1, -1)])
        with self.assertRaisesRegex(verifier.VerifyError, "non-empty rows"):
            verifier.compute_offset_share_q([])
        with self.assertRaisesRegex(verifier.VerifyError, "nonzero total energy"):
            verifier.compute_offset_share_q([(0, 0, 0, 0)])
        with self.assertRaisesRegex(verifier.VerifyError, "offset_share != 0"):
            verifier.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(verifier.VerifyError, "Shifted control offset_share"):
            verifier.verify_family4_anna_epijepa_heritage(
                shifted_rows=[(1, 1, 1, 1), (1, 1, 1, 1), (-1, -1, -1, -1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(verifier.VerifyError, "variance != 1"):
            verifier.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0)]
            )
        rows_bad_sphere = [
            (2, 2, 2, 2),
            (-1, -1, -1, -1),
            (-1, -1, -1, -1),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
            (0, 0, 0, 0),
        ]
        with self.assertRaisesRegex(verifier.VerifyError, "sphere norm\\^2 != 4"):
            verifier.verify_family4_anna_epijepa_heritage(antipodal_rows=rows_bad_sphere)
        with self.assertRaisesRegex(verifier.VerifyError, "nonzero 2x2 minor"):
            verifier.verify_family4_anna_epijepa_heritage(
                antipodal_rows=[(1, 1, 1, 1), (1, -1, 1, -1), (-1, 1, -1, 1), (-1, -1, -1, -1)]
            )
        with self.assertRaisesRegex(verifier.VerifyError, "Dirichlet energy != 0"):
            verifier.verify_dirichlet_zero([(1, 1, 1, 1), (-1, -1, -1, -1)])
        with self.assertRaisesRegex(verifier.VerifyError, "eta must be positive"):
            verifier.verify_family4_anna_epijepa_heritage(etas=(Fraction(0),))
        with self.assertRaisesRegex(verifier.VerifyError, "eta must be positive"):
            verifier.verify_family4_anna_epijepa_heritage(etas=(Fraction(-1, 2),))
        # Exact tie on det_r1 == det_or (kills < -> <= AND guard deletion!)
        with self.assertRaisesRegex(verifier.VerifyError, "EpiJEPA barrier failed"):
            verifier.verify_family4_anna_epijepa_heritage(det_fn=lambda m: Fraction(5))
        girih_good = (verifier.ZPhi(2, 0), verifier.ZPhi(0, 1), verifier.ZPhi(-1, 1), verifier.ZPhi(1, -1), verifier.ZPhi(0, -1), verifier.ZPhi(-2, 0))
        with self.assertRaisesRegex(verifier.VerifyError, "6 decagonal"):
            verifier.verify_heritage_bridge(girih_good[:5])
        with self.assertRaisesRegex(verifier.VerifyError, "Chebyshev closure"):
            verifier.verify_heritage_bridge((verifier.ZPhi(2, 0), verifier.ZPhi(0, 1), verifier.ZPhi(9, 9), verifier.ZPhi(1, -1), verifier.ZPhi(0, -1), verifier.ZPhi(-2, 0)))
        with self.assertRaisesRegex(verifier.VerifyError, "Al-Kashi 1/225"):
            verifier.verify_heritage_bridge(girih_good, kashi_r=59)
        with self.assertRaisesRegex(verifier.VerifyError, "Al-Kashi 1/625"):
            verifier.verify_heritage_bridge(girih_good, kashi_alt_r=49)
        with self.assertRaisesRegex(verifier.VerifyError, "Al-Tusi"):
            verifier.verify_heritage_bridge(girih_good, tusi_sign=-1)


class TestCoxeterLeanAuditHygieneAndArtifacts(unittest.TestCase):
    def test_lean_lexer_comments_strings_and_chars(self) -> None:
        src = (
            'def a\' := /- outer /- inner -/ still -/ "sorry \\"axiom\\"" -- sorry\n'
            'let c := \'a\'\n'
            'let d := \'\\n\'\n'
            'let e := \'\\x27\'\n'
            'let f := \'\\u0027\'\n'
            'let r1 := r#" " sorry "#\n'
            'let s1 := s!"hello { {1} } \\"world\\""\n'
            'def x := 1\n'
        )
        cleaned = verifier.strip_lean_comments_and_strings(src)
        self.assertNotIn("sorry", cleaned)
        self.assertNotIn("axiom", cleaned)
        self.assertIn("def a'", cleaned)
        self.assertIn("def x := 1", cleaned)
        # Char quote bypass, raw-string close, and interpolation bypass expose `sorry`
        self.assertIn("sorry", verifier.strip_lean_comments_and_strings('let q := \'"\' ++ sorry'))
        self.assertIn("sorry", verifier.strip_lean_comments_and_strings('let q := r#" " "# ++ sorry'))
        self.assertIn("sorry", verifier.strip_lean_comments_and_strings('def z := s!"{"}" ++ sorry}"'))
        for bad_tok in ("sorry", "decide", "dsimp", "macro", "elab", "syntax", "opaque", "grind", "@[simp]"):
            with self.assertRaisesRegex(verifier.VerifyError, "Banned Lean token"):
                verifier.check_lean_banned_tokens(f"def x := {bad_tok}\n", "bad.lean")
        with self.assertRaisesRegex(verifier.VerifyError, "Unclosed Lean block"):
            verifier.strip_lean_comments_and_strings("/- nested /- unclosed -/")
        with self.assertRaisesRegex(verifier.VerifyError, "Unclosed Lean raw string"):
            verifier.strip_lean_comments_and_strings('def x := r#" unclosed')
        with self.assertRaisesRegex(verifier.VerifyError, "Unclosed Lean string literal"):
            verifier.strip_lean_comments_and_strings('def x := "unclosed')
        with self.assertRaisesRegex(verifier.VerifyError, "Unclosed Lean interpolated string"):
            verifier.strip_lean_comments_and_strings('def x := s!"unclosed')
        with self.assertRaisesRegex(verifier.VerifyError, "Unclosed Lean string interpolation"):
            verifier.strip_lean_comments_and_strings('def x := s!"unclosed {1')

    def test_spec_parser_guards(self) -> None:
        orig_spec = STUDY_DIR.joinpath("coxeter_600cell_spec.md").read_text(encoding="utf-8")
        stats = verifier.parse_and_verify_spec(orig_spec)
        self.assertEqual(stats["constants_count"], len(verifier.EXPECTED_CONSTANTS))
        self.assertEqual(stats["kill_gates_count"], 4)
        self.assertEqual(stats["theorems_count"], 24)
        with self.assertRaisesRegex(verifier.VerifyError, "Duplicate specification constant"):
            verifier.parse_and_verify_spec(orig_spec + "\n| `v120AxisCount` | `8` | F1 | dup |\n")
        with self.assertRaisesRegex(verifier.VerifyError, "constant table mismatch"):
            verifier.parse_and_verify_spec(orig_spec.replace("| `v120TotalCount` | `120` |", "| `v120TotalCount` | `121` |"))
        with self.assertRaisesRegex(verifier.VerifyError, "missing verification gate"):
            verifier.parse_and_verify_spec(orig_spec.replace("`G2` (`family2_hardware_and_family3_rope_hopf_exact`)", "removed"))
        with self.assertRaisesRegex(verifier.VerifyError, "theorem numbering gap"):
            verifier.parse_and_verify_spec(orig_spec.replace("2. `v120_cardinality_strata_and_unit_norm`", "9. `v120_cardinality_strata_and_unit_norm`"))
        with self.assertRaisesRegex(verifier.VerifyError, "theorem inventory mismatch"):
            verifier.parse_and_verify_spec(orig_spec.replace("1. `zphi_ring_laws_and_golden_identity`", "1. `tampered_theorem`"))

    def test_axiom_log_parser_guards(self) -> None:
        good = "\n".join(f"'Coxeter600CellHopfEpiJEPA.{t}' does not depend on any axioms" for t in verifier.EXPECTED_THEOREMS) + "\n"
        self.assertEqual(verifier.parse_axiom_audit_log(good, "Coxeter600CellHopfEpiJEPA", verifier.EXPECTED_THEOREMS), verifier.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(verifier.VerifyError, "Axiom log line count"):
            verifier.parse_axiom_audit_log("", "Coxeter600CellHopfEpiJEPA", verifier.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(verifier.VerifyError, "Forbidden axiom"):
            verifier.parse_axiom_audit_log(good.replace("does not depend on any axioms", "depends on axioms: [propext]", 1), "Coxeter600CellHopfEpiJEPA", verifier.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(verifier.VerifyError, "Unexpected axiom audit line"):
            verifier.parse_axiom_audit_log(good.replace("does not depend on any axioms", "weird line", 1), "Coxeter600CellHopfEpiJEPA", verifier.EXPECTED_THEOREMS)
        with self.assertRaisesRegex(verifier.VerifyError, "module mismatch"):
            verifier.parse_axiom_audit_log(good.replace("'Coxeter600CellHopfEpiJEPA.", "'Other.", 1), "Coxeter600CellHopfEpiJEPA", verifier.EXPECTED_THEOREMS)
        swapped = list(verifier.EXPECTED_THEOREMS)
        swapped[0], swapped[1] = swapped[1], swapped[0]
        with self.assertRaisesRegex(verifier.VerifyError, "order/set mismatch"):
            verifier.parse_axiom_audit_log(good, "Coxeter600CellHopfEpiJEPA", swapped)

    def test_audit_lean_sources_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_study_minimal(root)
            res = verifier.audit_lean_sources(root)
            self.assertEqual(res["theorem_count"], 24)
            self.assertEqual(res["constants_bound"], len(verifier.EXPECTED_CONSTANTS))

            orig_tc = root.joinpath("lean-toolchain").read_text(encoding="utf-8")
            root.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.18.0\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "lean-toolchain"):
                verifier.audit_lean_sources(root)
            root.joinpath("lean-toolchain").write_text(orig_tc, encoding="utf-8")

            orig_mf = root.joinpath("lake-manifest.json").read_text(encoding="utf-8")
            root.joinpath("lake-manifest.json").write_text('{"packages": ["mathlib"]}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "packages must be"):
                verifier.audit_lean_sources(root)
            root.joinpath("lake-manifest.json").write_text(orig_mf, encoding="utf-8")

            orig_lf = root.joinpath("lakefile.toml").read_text(encoding="utf-8")
            root.joinpath("lakefile.toml").write_text("name = [\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Invalid lakefile\\.toml"):
                verifier.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text('moreLeanArgs = ["-DwarningAsError=false"]\n' + orig_lf, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "forbidden keys"):
                verifier.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text(orig_lf + '\nmoreLeanArgs = ["-DwarningAsError=false"]\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "only Coxeter600CellHopfEpiJEPA lean_lib"):
                verifier.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text('name = "Other"\n[[lean_lib]]\nname = "Other"\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "only Coxeter600CellHopfEpiJEPA lean_lib"):
                verifier.audit_lean_sources(root)
            root.joinpath("lakefile.toml").write_text(orig_lf, encoding="utf-8")

            # Inject `sorry` inside an existing proof body (preserves theorem count so ONLY banned-token check catches it!)
            orig_lean = root.joinpath("Coxeter600CellHopfEpiJEPA.lean").read_text(encoding="utf-8")
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(
                orig_lean.replace("exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hall_v, hbeq, hnd, hiff, hwords_eq⟩", "exact sorry", 1),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(verifier.VerifyError, "Banned Lean token"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text("import Mathlib\n" + orig_lean, encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Forbidden Lean import"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean + "\nimport Coxeter600CellHopfEpiJEPA.Poly\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Mid-file Lean import"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean + "\ndef zTmp : Nat := 1; import Coxeter600CellHopfEpiJEPA.Poly\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Inline/mid-file Lean import"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean + "\ndef v120TotalCount : Nat := 999\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Duplicate Lean declaration"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean.replace("def v120TotalCount : Nat := 120", "def v120TotalCount : Nat := 121"), encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Lean constant v120TotalCount"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean.replace("def v120TotalCount : Nat := 120", ""), encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Missing Lean constant"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean.replace("theorem zphi_ring_laws_and_golden_identity", "theorem renamed_thm"), encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Theorem list mismatch"):
                verifier.audit_lean_sources(root)
            root.joinpath("Coxeter600CellHopfEpiJEPA.lean").write_text(orig_lean, encoding="utf-8")

            orig_va = root.joinpath("VerifyAxioms.lean").read_text(encoding="utf-8")
            root.joinpath("VerifyAxioms.lean").write_text("import Coxeter600CellHopfEpiJEPA\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "VerifyAxioms\\.lean"):
                verifier.audit_lean_sources(root)
            root.joinpath("VerifyAxioms.lean").write_text(orig_va, encoding="utf-8")

    def test_python_hygiene_guards(self) -> None:
        self.assertEqual(verifier.audit_python_source_text("x = 1 + 2\n", "ok.py")["assert_nodes"], 0)
        home_raw = 'p = "' + chr(47) + 'ho' + 'me' + chr(47) + 'user"\n'
        users_raw = 'p = "' + chr(47) + 'Us' + 'ers' + chr(47) + 'alice"\n'
        home_fold = 'p = "' + chr(47) + 'ho" + "me' + chr(47) + 'user"\n'
        users_fold = 'p = "' + chr(47) + 'Us" + "ers' + chr(47) + 'alice"\n'
        bad_cases = (
            ("x = 1\r\n", "CR byte"),
            (home_raw, "unix_home_path"),
            (users_raw, "unix_home_path"),
            (home_fold, "Folded unix_home_path"),
            (users_fold, "Folded unix_home_path"),
            ("assert True\n", "Bare assert"),
            ("x = 1 / 2\n", "True division"),
            ("x = 2 ** 3\n", "Power"),
            ("x: int = 1\n", "AnnAssign"),
            ("if (x := 1): pass\n", "NamedExpr"),
            ("try:\n    pass\nexcept* ValueError:\n    pass\n", "Forbidden syntax TryStar"),
            ("match x:\n    case 1:\n        pass\n", "Forbidden syntax Match"),
            ("x = 1.5\n", "Float/complex"),
            ("x = 1j\n", "Float/complex"),
            ("import torch\n", "Banned import"),
            ("import operator\n", "Banned import"),
            ("import builtins\n", "Banned import"),
            ("from numpy import array\n", "Banned import"),
            ("from decimal import Decimal\n", "Banned import"),
            ("from . import foo\n", "Relative import"),
            ("from math import *\n", "Star import"),
            ("x = float(1)\n", "Banned call"),
            ("x = round(1)\n", "Banned call"),
            ("x = divmod(5, 2)\n", "Banned call"),
            ("x = __import__('math')\n", "Banned call"),
            ("x = obj.eval('1')\n", "Banned attr call"),
            ("x = (1).__truediv__(2)\n", "Banned attribute"),
            ("x = sys.modules\n", "Banned attribute"),
            ("from fractions import Fraction\nx = Fraction('0.5')\n", "String Fraction arg"),
            ("from fractions import Fraction as F\nx = F('0.5')\n", "String Fraction arg"),
            ("import fractions\nx = fractions.Fraction('0.' + '5')\n", "String Fraction arg"),
            ("def f():\n    pass\ndef f():\n    pass\n", "AST_DUP_DEF"),
            ("if True:\n    def g():\n        pass\n    def g():\n        pass\n", "AST_DUP_DEF"),
            ("try:\n    def h():\n        pass\n    def h():\n        pass\nexcept Exception:\n    pass\n", "AST_DUP_DEF"),
        )
        for snip, pat in bad_cases:
            with self.assertRaisesRegex(verifier.VerifyError, pat):
                verifier.audit_python_source_text(snip, "bad.py")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_study_minimal(root)
            root.joinpath("coxeter_600cell_spec.md").write_text("leak " + chr(47) + "ho" + "me" + chr(47) + "x\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "unix_home_path"):
                verifier.audit_study_hygiene(root)
            root.joinpath("coxeter_600cell_spec.md").write_text(STUDY_DIR.joinpath("coxeter_600cell_spec.md").read_text(encoding="utf-8"), encoding="utf-8")
            root.joinpath("lean-toolchain").write_text("leak " + chr(47) + "Us" + "ers" + chr(47) + "x\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "unix_home_path"):
                verifier.audit_study_hygiene(root)

    def test_live_lean_runner_and_artifacts_with_fake_runner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_study_minimal(root)
            ax_text = root.joinpath("axiom_audit.log").read_text(encoding="utf-8")
            ok_runner = _make_fake_runner(ax_text)

            with self.assertRaisesRegex(verifier.VerifyError, "lean --version"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ver_rc=1))
            with self.assertRaisesRegex(verifier.VerifyError, "Unexpected Lean version"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ver_out="Lean 4.18.0"))
            with self.assertRaisesRegex(verifier.VerifyError, "lake build failed"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, build_rc=1))
            with self.assertRaisesRegex(verifier.VerifyError, "leanchecker --fresh"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, chk_rc=1))
            with self.assertRaisesRegex(verifier.VerifyError, "VerifyAxioms\\.lean failed"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text, ax_rc=1))
            with self.assertRaisesRegex(verifier.VerifyError, "differs from pinned"):
                verifier.run_live_lean_verification(root, run_cmd_fn=_make_fake_runner(ax_text + "\n"))

            with self.assertRaisesRegex(verifier.VerifyError, "Subprocess failed"):
                verifier._default_run_cmd(["definitely_missing_binary_coxeter_xyz"], root, timeout=5)

            rc_w = verifier.main(["--write"], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_w, 0)
            rc_c = verifier.main(["--check"], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_c, 0)
            rc_z = verifier.main([], track_dir=root, run_cmd_fn=ok_runner)
            self.assertEqual(rc_z, 0)
            with self.assertRaisesRegex(verifier.VerifyError, "Usage:"):
                verifier.main(["--unknown"], track_dir=root, run_cmd_fn=ok_runner)

            static_v = verifier.verify_all(root, run_live_lean=False)
            self.assertFalse(static_v["payload"]["overall_pass"])
            self.assertIn("static_only_no_live_lean", verifier.render_report(static_v))
            with self.assertRaisesRegex(verifier.VerifyError, "non-PASS verdict"):
                verifier.write_artifacts(root, run_live_lean=False)

            orig_v = root.joinpath("coxeter_600cell_certificate.json").read_text(encoding="utf-8")
            root.joinpath("coxeter_600cell_certificate.json").write_text('{"tampered": true}\n', encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "coxeter_600cell_certificate\\.json differs"):
                verifier.check_artifacts(root, run_live_lean=True, run_cmd_fn=ok_runner)
            root.joinpath("coxeter_600cell_certificate.json").write_text(orig_v, encoding="utf-8")

            orig_r = root.joinpath("REPORT.md").read_text(encoding="utf-8")
            root.joinpath("REPORT.md").write_text("# tampered\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "REPORT\\.md differs"):
                verifier.check_artifacts(root, run_live_lean=True, run_cmd_fn=ok_runner)
            root.joinpath("REPORT.md").write_text(orig_r, encoding="utf-8")

            verifier.atomic_write_text(root.joinpath("coxeter_600cell_certificate.json"), verifier.dumps_json_canonical(static_v))
            verifier.atomic_write_text(root.joinpath("REPORT.md"), verifier.render_report(static_v))
            with self.assertRaisesRegex(verifier.VerifyError, "Overall verdict is not PASS"):
                verifier.check_artifacts(root, run_live_lean=False)
            verifier.atomic_write_text(root.joinpath("coxeter_600cell_certificate.json"), orig_v)
            verifier.atomic_write_text(root.joinpath("REPORT.md"), orig_r)

            extra = root.joinpath("extra_unlisted.txt")
            extra.write_text("oops\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Unlisted files"):
                verifier.check_unlisted_files(root)
            extra.unlink()

            sym_file = root.joinpath("sym_extra.txt")
            sym_file.symlink_to(root.joinpath("coxeter_600cell_spec.md"))
            with self.assertRaisesRegex(verifier.VerifyError, "Symlink file forbidden"):
                verifier.check_unlisted_files(root)
            sym_file.unlink()

            sym_dir = root.joinpath("sym_dir")
            sym_dir.symlink_to(root.joinpath("Coxeter600CellHopfEpiJEPA"))
            with self.assertRaisesRegex(verifier.VerifyError, "Symlink directory forbidden"):
                verifier.check_unlisted_files(root)
            sym_dir.unlink()

            lake_dir = root.joinpath(".lake")
            lake_dir.mkdir()
            with self.assertRaisesRegex(verifier.VerifyError, "Forbidden build/cache directory"):
                verifier.check_unlisted_files(root)
            lake_dir.rmdir()

            orig_spec = root.joinpath("coxeter_600cell_spec.md").read_text(encoding="utf-8")
            root.joinpath("coxeter_600cell_spec.md").write_text("# empty\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "constant table mismatch"):
                verifier.verify_all(root, run_live_lean=False)
            root.joinpath("coxeter_600cell_spec.md").write_text(orig_spec + "\n", encoding="utf-8")
            with self.assertRaisesRegex(verifier.VerifyError, "Specification SHA-256 mismatch"):
                verifier.verify_all(root, run_live_lean=False)
            root.joinpath("coxeter_600cell_spec.md").write_text(orig_spec, encoding="utf-8")

    def test_r5_30_must_fail_controls(self) -> None:
        killed = verifier.run_r5_controls()
        self.assertEqual(len(killed), 30)
        with self.assertRaisesRegex(verifier.VerifyError, "unexpectedly PASSED"):
            verifier.must_fail_control("should_fail_if_no_error", "anything", lambda: None)

        def _raise_other() -> None:
            raise verifier.VerifyError("actual_bar")

        with self.assertRaisesRegex(verifier.VerifyError, "raised wrong error"):
            verifier.must_fail_control("wrong_msg", "expected_foo", _raise_other)


def run_all_tests(failfast: bool = False) -> int:
    test_classes = (
        TestCoxeterPrimitivesAndIO,
        TestCoxeterFamily1Exact600CellV720,
        TestCoxeterFamily2HardwareLayout,
        TestCoxeterFamily3RoPEHopf,
        TestCoxeterFamily4AnnaEpiJEPAHeritage,
        TestCoxeterLeanAuditHygieneAndArtifacts,
    )
    suite = unittest.TestSuite([unittest.defaultTestLoader.loadTestsFromTestCase(cls) for cls in test_classes])
    result = unittest.TextTestRunner(verbosity=1, failfast=failfast).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(run_all_tests(failfast="-f" in sys.argv[1:]))
