#!/usr/bin/env python3
"""Strict non-vacuous adversarial mutation suite (>=24 mutations) and static
hygiene checks for the weight-6 girth-6 qLDPC frontier and 12-port Q[i] coupler
study.

Zero bare assert statements; passes identically under:
  python3 -I -B test_qldpc_w6.py
  python3 -I -O -B test_qldpc_w6.py
  python3 -I -B -W error test_qldpc_w6.py
"""

from __future__ import annotations

import ast
import copy
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Callable

STUDY_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(STUDY_DIR))

import qldpc_w6_verify as vmod  # noqa: E402


class TestFailure(RuntimeError):
    """Raised when a test or mutation assertion fails."""


def expect_true(cond: bool, msg: str) -> None:
    if not cond:
        raise TestFailure(msg)


def check_static_hygiene() -> None:
    # 1. Zero bare assert statements across Python verifier and test suite
    for py_name in ("qldpc_w6_verify.py", "test_qldpc_w6.py", "verify_numpy_scipy_cliff.py"):
        py_path = STUDY_DIR / py_name
        if not py_path.exists():
            continue
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=py_name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise TestFailure(f"bare assert found in {py_name}:{node.lineno}")
            if py_name == "qldpc_w6_verify.py":
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    raise TestFailure(f"float constant found in {py_name}:{node.lineno}")
                if isinstance(node, ast.Name) and node.id == "float":
                    raise TestFailure(f"float call/ref found in {py_name}:{node.lineno}")

    # 2. Zero hardware float/double, malloc, or GNU extensions in qldpc_w6_cert.c
    c_src = (STUDY_DIR / "qldpc_w6_cert.c").read_text(encoding="utf-8")
    # Strip C comments before scanning tokens
    c_nocomment = re.sub(r"/\*.*?\*/", " ", c_src, flags=re.S)
    c_nocomment = re.sub(r"//[^\n]*", " ", c_nocomment)
    forbidden = [
        (r"\bfloat\b", "float type"),
        (r"\bdouble\b", "double type"),
        (r"\bmalloc\b", "malloc"),
        (r"\bcalloc\b", "calloc"),
        (r"\brealloc\b", "realloc"),
        (r"__int128", "__int128 extension"),
        (r"__builtin_", "__builtin extension"),
        (r"<math\.h>", "math.h include"),
    ]
    for pat, label in forbidden:
        m = re.search(pat, c_nocomment)
        expect_true(m is None, f"forbidden token ({label}) found in qldpc_w6_cert.c")


def run_mutation_suite(base_cert: dict) -> int:
    def mut_schema(c: dict) -> None:
        c["schema"] = "qldpc-tampered-v0"

    def mut_drop_code(c: dict) -> None:
        c["certified_codes"].pop()

    def mut_obj1_forge_d16(c: dict) -> None:
        c["certified_codes"][0]["d_x"] = 16
        c["certified_codes"][0]["d_z"] = 16
        c["certified_codes"][0]["d"] = 16
        c["certified_codes"][0]["kd2_over_n"] = "256/15"

    def mut_obj1_wrong_k(c: dict) -> None:
        c["certified_codes"][0]["k"] = 14

    def mut_status_heuristic(c: dict) -> None:
        c["certified_codes"][5]["certification_status"] = "UPPER_BOUND_WITNESS"

    def mut_witness_flip_bit_nonzero_syndrome(c: dict) -> None:
        hx = c["certified_codes"][5]["x_witness_hex"]
        val = int(hx, 16) ^ 1
        c["certified_codes"][5]["x_witness_hex"] = f"{val:0{len(hx)}x}"

    def mut_witness_trivial_stabilizer(c: dict) -> None:
        # Replace IBM Gross X-witness with an actual X-stabilizer row (weight 6 -> padded? Even weight 12 sum of two disjoint X-stabilizers!)
        entry = c["certified_codes"][1]
        L, _, mul, inv = vmod.build_group(entry["group_kind"], entry["group_params"])
        hx_rows, _ = vmod.build_2bga(L, mul, inv, entry["sa"], entry["sb"])
        # Find two X-stabilizer rows with disjoint supports (weight 6 + 6 = 12)
        triv = 0
        for r1 in range(L):
            for r2 in range(r1 + 1, L):
                cand = hx_rows[r1] ^ hx_rows[r2]
                if cand.bit_count() == entry["d_x"]:
                    triv = cand
                    break
            if triv:
                break
        expect_true(triv != 0, "failed to construct weight-12 trivial X-stabilizer for mutation")
        nhex = (entry["n"] + 3) // 4
        entry["x_witness_hex"] = f"{triv:0{nhex}x}"

    def mut_witness_wrong_weight(c: dict) -> None:
        c["certified_codes"][2]["d_x"] = 15
        c["certified_codes"][2]["d"] = 15

    def mut_witness_out_of_range_high_bit(c: dict) -> None:
        # NA_Z15rt4Z6 n=180 (exact multiple of 4); pick GB_Z105 n=210 (nhex=53, top 2 bits unused!)
        entry = c["certified_codes"][2]
        val = int(entry["x_witness_hex"], 16) | (1 << entry["n"])
        nhex = (entry["n"] + 3) // 4
        entry["x_witness_hex"] = f"{val:0{nhex}x}"

    def mut_girth4_generator_injection(c: dict) -> None:
        # Inject generators with a 4-cycle into IBM_GROSS (sa={0,1,2}, sb={0,1,2} in Z_12 x Z_6 -> girth 4)
        c["certified_codes"][1]["sa"] = [0, 1, 2]
        c["certified_codes"][1]["sb"] = [0, 1, 2]

    def mut_fom_tamper(c: dict) -> None:
        c["certified_codes"][5]["kd2_over_n"] = "91/7"

    def mut_orbits_tamper(c: dict) -> None:
        c["certified_codes"][5]["aut_orbits"] = 2

    def mut_is_abelian_lie(c: dict) -> None:
        c["certified_codes"][5]["is_abelian"] = True

    def mut_null_seed_tamper(c: dict) -> None:
        c["matched_random_null"]["seed_hex"] = "0xdeadbeef"

    def mut_null_count_tamper(c: dict) -> None:
        c["matched_random_null"]["groups"][4]["girth_ge_6"] += 1

    def mut_null_ub_out_of_range(c: dict) -> None:
        g = c["matched_random_null"]["groups"][0]
        g["beats_gross_isd_ub_count"] = g["girth_ge_6_and_k_gt_0"] + 1

    def mut_coupler_direct_ypp_flag(c: dict) -> None:
        c["dual_plaquette_coupler_12port"]["direct_cross_plaquette_ypp_zero"] = False

    def mut_nominal_cayley_false(c: dict) -> None:
        c["dual_plaquette_coupler_12port"]["nominal_passive"]["cayley_z_y_identity_verified"] = False

    def mut_nominal_s48_tamper(c: dict) -> None:
        c["dual_plaquette_coupler_12port"]["nominal_passive"]["exact_s48_sq"] = "1/1000"

    def mut_sweep_hide_flip(c: dict) -> None:
        c["dual_plaquette_coupler_12port"]["passive_pole_sweep"][5]["f64_false_nonpassive_flip"] = False

    def mut_sweep_f64_hex_bitflip(c: dict) -> None:
        row = c["dual_plaquette_coupler_12port"]["passive_pole_sweep"][9]
        val = int(row["f64_s48_sq_hex"], 16) ^ 1
        row["f64_s48_sq_hex"] = f"0x{val:016x}"

    def mut_cliffb_forge_passive(c: dict) -> None:
        cb = c["dual_plaquette_coupler_12port"]["active_defect_false_passive_cliff"]
        cb["exact_H_passive"] = True

    def mut_cliffb_tamper_witness(c: dict) -> None:
        cb = c["dual_plaquette_coupler_12port"]["active_defect_false_passive_cliff"]
        cb["witness_e2_minus_e3_H"] = "1/10"

    def mut_cliffb_tamper_yii_int(c: dict) -> None:
        cb = c["dual_plaquette_coupler_12port"]["active_defect_false_passive_cliff"]
        cb["yii_33_exact_int"] = str(int(cb["yii_33_exact_int"]) + 1)

    mutations: list[tuple[str, Callable[[dict], None]]] = [
        ("M01_schema_tamper", mut_schema),
        ("M02_drop_code", mut_drop_code),
        ("M03_obj1_forge_d16", mut_obj1_forge_d16),
        ("M04_obj1_wrong_k", mut_obj1_wrong_k),
        ("M05_status_heuristic_downgrade", mut_status_heuristic),
        ("M06_witness_nonzero_syndrome", mut_witness_flip_bit_nonzero_syndrome),
        ("M07_witness_trivial_stabilizer", mut_witness_trivial_stabilizer),
        ("M08_witness_wrong_weight", mut_witness_wrong_weight),
        ("M09_witness_high_bit_pollution", mut_witness_out_of_range_high_bit),
        ("M10_girth4_injection", mut_girth4_generator_injection),
        ("M11_fom_rational_tamper", mut_fom_tamper),
        ("M12_aut_orbits_tamper", mut_orbits_tamper),
        ("M13_non_abelian_flag_lie", mut_is_abelian_lie),
        ("M14_null_seed_tamper", mut_null_seed_tamper),
        ("M15_null_count_tamper", mut_null_count_tamper),
        ("M16_null_ub_out_of_range", mut_null_ub_out_of_range),
        ("M17_coupler_direct_ypp_flag", mut_coupler_direct_ypp_flag),
        ("M18_nominal_cayley_false", mut_nominal_cayley_false),
        ("M19_nominal_s48_tamper", mut_nominal_s48_tamper),
        ("M20_sweep_hide_f64_flip", mut_sweep_hide_flip),
        ("M21_sweep_f64_hex_1lsb_flip", mut_sweep_f64_hex_bitflip),
        ("M22_cliffb_forge_exact_passive", mut_cliffb_forge_passive),
        ("M23_cliffb_tamper_witness", mut_cliffb_tamper_witness),
        ("M24_cliffb_tamper_yii_int", mut_cliffb_tamper_yii_int),
    ]

    # Also test direct low-level algebraic rejection invariants (M25-M28)
    # M25: broken CSS orthogonality rejected
    css_caught = False
    try:
        vmod.check_css_orthogonality([0b11], [0b01])
    except vmod.VerificationError:
        css_caught = True
    expect_true(css_caught, "M25_broken_css_orthogonality was NOT caught")

    # M26: singular Q[i] resonance Y_II rejected fail-closed
    sing_caught = False
    try:
        vmod.analyze_tile(
            [[vmod.qi(0, Fraction(9, 16)), vmod.qi(0, Fraction(15, 16))],
             [vmod.qi(0, Fraction(15, 16)), vmod.qi(0, Fraction(25, 16))]],
            check_z_cayley=False,
        )
    except vmod.VerificationError:
        sing_caught = True
    expect_true(sing_caught, "M26_singular_yii_resonance was NOT caught")

    # M27: active negative conductance injected into internal mode 2 breaks exact passivity
    act_res = vmod.analyze_tile(
        [[vmod.qi(Fraction(-1, 16), 0), vmod.qi(0, 0)],
         [vmod.qi(0, 0), vmod.qi(Fraction(1, 4), 0)]],
        check_z_cayley=False,
    )
    expect_true(
        act_res["exact_H_passive"] is False and act_res["exact_P_passive"] is False,
        "M27_active_port_injection failed to trigger non-passivity",
    )

    # M28: independent Python B&B rejects forged higher distance (d=13 on IBM Gross [[144,12,12]])
    bb_caught = False
    gross = base_cert["certified_codes"][1]
    L, _, mul, inv = vmod.build_group(gross["group_kind"], gross["group_params"])
    hx, hz = vmod.build_2bga(L, mul, inv, gross["sa"], gross["sb"])
    _, pcx, prx = vmod.gf2_rref(hx, 2 * L)
    _, orb_id, orb_rep = vmod.compute_aut_orbits(L, mul, inv, gross["sa"], gross["sb"], hx, hz)
    try:
        vmod.python_exact_bb_no_logical_lt(hz, hx, pcx, prx, 2 * L, orb_id, orb_rep, 13)
    except vmod.VerificationError:
        bb_caught = True
    expect_true(bb_caught, "M28_forged_distance_13_on_gross was NOT caught by Python B&B")

    killed = 4  # M25-M28
    for name, fn in mutations:
        mutated = copy.deepcopy(base_cert)
        fn(mutated)
        caught = False
        try:
            vmod.verify_certificate(mutated, run_bb_crosscheck=False)
        except vmod.VerificationError:
            caught = True
        expect_true(caught, f"MUTANT SURVIVED: {name}")
        killed += 1
    return killed


def main() -> int:
    check_static_hygiene()
    cert_path = STUDY_DIR / "certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    summary = vmod.verify_certificate(cert, run_bb_crosscheck=True)
    killed = run_mutation_suite(cert)
    print(json.dumps({
        "status": "ALL_TESTS_PASSED",
        "static_hygiene": "PASS",
        "mutants_killed": killed,
        "mutants_total": 28,
        "verification": summary,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
