#!/usr/bin/env python3
"""Strict adversarial mutation test suite (>= 20 mutants) for the qLDPC BP+OSD
threshold and LLR Wilkinson-tube cliff verifier.

Zero third-party dependencies, zero bare assert statements.
Passes cleanly under -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import copy
import json
import sys
import tempfile
from pathlib import Path
from typing import Any, Callable

_HERE = str(Path(__file__).resolve().parent)
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify_bposd_oracle as vo


class MutationTestFailure(RuntimeError):
    """Raised if a valid input fails or an adversarial mutant survives."""


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise MutationTestFailure(msg)


def expect_reject(fn: Callable[[], Any], label: str) -> None:
    try:
        fn()
    except vo.VerificationError:
        return
    raise MutationTestFailure(f"MUTANT SURVIVED (not rejected): {label}")


def run_all_tests(study_dir: Path) -> int:
    vec_path = study_dir / "deterministic_vectors.json"
    cert_path = study_dir / "bposd_threshold_certificate.json"

    built = vo.verify_all_codes()
    require_ok(len(built) == 7, "expected 7 verified codes")

    # Baseline valid checks must pass
    vec_summary = vo.verify_vectors(vec_path, built)
    require_ok(vec_summary["vectors_total"] == 35, "expected 35 vectors")
    require_ok(vec_summary["bp_checked"] >= 14, "expected >= 14 BP vectors")
    require_ok(vec_summary["osd_checked"] >= 21, "expected >= 21 OSD vectors")

    cert_summary = vo.verify_certificate(cert_path, built)
    require_ok(cert_summary["total_shots"] >= 500000, "expected >= 500000 total shots")

    vec_orig = json.loads(vec_path.read_text(encoding="utf-8"))
    cert_orig = json.loads(cert_path.read_text(encoding="utf-8"))

    mutants_killed = 0

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)

        def check_vec_mutant(label: str, mutator: Callable[[dict[str, Any]], None]) -> None:
            nonlocal mutants_killed
            obj = copy.deepcopy(vec_orig)
            mutator(obj)
            p = tmp / f"v_{mutants_killed}.json"
            p.write_text(json.dumps(obj), encoding="utf-8")
            expect_reject(lambda: vo.verify_vectors(p, built), label)
            mutants_killed += 1

        def check_cert_mutant(label: str, mutator: Callable[[dict[str, Any]], None]) -> None:
            nonlocal mutants_killed
            obj = copy.deepcopy(cert_orig)
            mutator(obj)
            p = tmp / f"c_{mutants_killed}.json"
            p.write_text(json.dumps(obj), encoding="utf-8")
            expect_reject(lambda: vo.verify_certificate(p, built), label)
            mutants_killed += 1

        # Find index of first BP-converged vector and first OSD-fallback vector
        bp_idx = next(i for i, v in enumerate(vec_orig["vectors"]) if v["bp_conv"])
        osd_idx = next(i for i, v in enumerate(vec_orig["vectors"]) if not v["bp_conv"])

        # M01: Corrupt vector schema
        check_vec_mutant("M01_bad_vector_schema", lambda o: o.__setitem__("schema", "bad-v0"))
        # M02: Truncate vector count below 35
        check_vec_mutant("M02_truncated_vectors", lambda o: o.__setitem__("vectors", o["vectors"][:10]))
        # M03: Flip 1 bit of syndrome s_z
        def m03(o: dict[str, Any]) -> None:
            v = o["vectors"][osd_idx]
            val = int(v["s_z_hex"], 16) ^ 1
            v["s_z_hex"] = format(val, f"0{len(v['s_z_hex'])}x")
        check_vec_mutant("M03_flip_syndrome_bit", m03)
        # M04: Flip 1 bit of decoded OSD-0 correction e_hat_osd0
        def m04(o: dict[str, Any]) -> None:
            v = o["vectors"][osd_idx]
            val = int(v["e_hat_osd0_hex"], 16) ^ 1
            v["e_hat_osd0_hex"] = format(val, f"0{len(v['e_hat_osd0_hex'])}x")
        check_vec_mutant("M04_flip_osd0_correction_bit", m04)
        # M05: Flip 1 bit of decoded OSD-CS correction
        def m05(o: dict[str, Any]) -> None:
            v = o["vectors"][osd_idx]
            val = int(v["e_hat_osdcs_hex"], 16) ^ 2
            v["e_hat_osdcs_hex"] = format(val, f"0{len(v['e_hat_osdcs_hex'])}x")
        check_vec_mutant("M05_flip_osdcs_correction_bit", m05)
        # M06: Invert logical error verdict on OSD-0
        check_vec_mutant("M06_invert_log_err_osd0",
                         lambda o: o["vectors"][osd_idx].__setitem__(
                             "log_err_osd0", not o["vectors"][osd_idx]["log_err_osd0"]
                         ))
        # M07: Invert logical error verdict on OSD-CS
        check_vec_mutant("M07_invert_log_err_osdcs",
                         lambda o: o["vectors"][osd_idx].__setitem__(
                             "log_err_osdcs", not o["vectors"][osd_idx]["log_err_osdcs"]
                         ))
        # M08: Perturb BP iteration count
        check_vec_mutant("M08_wrong_bp_iters",
                         lambda o: o["vectors"][bp_idx].__setitem__(
                             "bp_iters", int(o["vectors"][bp_idx]["bp_iters"]) + 1
                         ))
        # M09: Perturb single posterior LLR entry by 1 LSB
        def m09(o: dict[str, Any]) -> None:
            o["vectors"][osd_idx]["post_llr_i64"][0] += 1
        check_vec_mutant("M09_perturb_post_llr_lsb", m09)
        # M10: Flip 1 bit of OSD pivot-column bitset
        def m10(o: dict[str, Any]) -> None:
            v = o["vectors"][osd_idx]
            val = int(v["piv_set_hex"], 16) ^ 1
            v["piv_set_hex"] = format(val, f"0{len(v['piv_set_hex'])}x")
        check_vec_mutant("M10_flip_osd_pivset_bit", m10)
        # M11: Non-zero pivot set on BP-converged shot
        def m11(o: dict[str, Any]) -> None:
            v = o["vectors"][bp_idx]
            v["piv_set_hex"] = format(1, f"0{len(v['piv_set_hex'])}x")
        check_vec_mutant("M11_nonzero_pivset_on_bp_conv", m11)
        # M12: Corrupt certificate schema
        check_cert_mutant("M12_bad_cert_schema", lambda o: o.__setitem__("schema", "bad-cert"))
        # M13: Forge kd^2/n figure of merit
        check_cert_mutant("M13_forge_kd2_over_n",
                          lambda o: o["codes"][0].__setitem__("kd2_over_n_exact", "99/1"))
        # M14: Reduce shots below 20,000 minimum
        check_cert_mutant("M14_shots_below_20k",
                          lambda o: o["mc_indep_xz"][0].__setitem__("shots", 1000))
        # M15: Corrupt per-logical-qubit rate
        check_cert_mutant("M15_corrupt_per_lq_rate",
                          lambda o: o["mc_indep_xz"][5].__setitem__(
                              "per_lq_osdcs", float(o["mc_indep_xz"][5]["per_lq_osdcs"]) + 0.01
                          ))
        # M16: Break frame >= x_err consistency
        def m16(o: dict[str, Any]) -> None:
            row = next(r for r in o["mc_indep_xz"] if r["x_osdcs_err"] > 5)
            row["frame_osdcs_err"] = row["x_osdcs_err"] - 1
            row["frame_osdcs_rate"] = row["frame_osdcs_err"] / row["shots"]
            k = vo.CODE_SPECS[row["code"]]["k"]
            row["per_lq_osdcs"] = 1.0 - (1.0 - row["frame_osdcs_rate"]) ** (1.0 / k)
        check_cert_mutant("M16_frame_lt_x_err", m16)
        # M17: Forge Fisher exact p-value
        check_cert_mutant("M17_forge_fisher_p",
                          lambda o: o["head_to_head_vs_ibm_gross"][0].__setitem__(
                              "fisher_p_two_sided", 0.5
                          ))
        # M18: Forge Holm-Bonferroni adjusted p-value
        def m18(o: dict[str, Any]) -> None:
            idx = next(i for i, r in enumerate(o["head_to_head_vs_ibm_gross"])
                       if float(r["holm_p_adjusted"]) < 0.9)
            o["head_to_head_vs_ibm_gross"][idx]["holm_p_adjusted"] = 0.9999
        check_cert_mutant("M18_forge_holm_p", m18)
        # M19: Inject nonzero Wilkinson outside-tube inversion
        check_cert_mutant("M19_nonzero_outside_tube_inv",
                          lambda o: o["llr_wilkinson_audit"][0].__setitem__(
                              "outside_tube_inversions", 1
                          ))
        # M20: Inject nonzero Wilkinson-guard pivot flip
        check_cert_mutant("M20_nonzero_guard_piv_flip",
                          lambda o: o["llr_wilkinson_audit"][0].__setitem__(
                              "guard_pivset_flips", 1
                          ))
        # M21: Inject nonzero Wilkinson-guard discordance
        check_cert_mutant("M21_nonzero_guard_discordance",
                          lambda o: o["llr_wilkinson_audit"][0].__setitem__(
                              "guard_osd0_n01", 1
                          ))
        # M22: Forge exact paired McNemar p-value
        def m22(o: dict[str, Any]) -> None:
            idx = next(i for i, r in enumerate(o["llr_wilkinson_audit"])
                       if int(r["osd0_n01_worse"]) + int(r["osd0_n10_better"]) > 0)
            o["llr_wilkinson_audit"][idx]["mcnemar_p_osd0"] = 0.123456
        check_cert_mutant("M22_forge_mcnemar_p", m22)
        # M23: Forge underflowed exact log10(Fisher p) value
        def m23(o: dict[str, Any]) -> None:
            idx = next(i for i, r in enumerate(o["head_to_head_vs_ibm_gross"])
                       if float(r["fisher_log10_p"]) < -300.0)
            o["head_to_head_vs_ibm_gross"][idx]["fisher_log10_p"] = (
                float(o["head_to_head_vs_ibm_gross"][idx]["fisher_log10_p"]) + 0.5
            )
        check_cert_mutant("M23_forge_fisher_log10_p", m23)

    # M24: Direct algebraic CSS orthogonality violation mutant
    gross = built["IBM_GROSS_144_12_12"]
    bad_hx = list(gross["hx"])
    bad_hx[0] ^= 1
    bad_ortho = all(((rx & rz).bit_count() & 1) == 0 for rx in bad_hx for rz in gross["hz"])
    require_ok(not bad_ortho, "M24_css_ortho_mutant_survived")
    mutants_killed += 1

    # Direct Wilkinson-tube boundary sanity check (not counted toward mutant tally)
    for eps in (1, 4, 16):
        li, lj = 100, 100 + 2 * eps + 1
        require_ok(li + eps < lj - eps, "tube_interior_sanity_failed")
        li2, lj2 = 100, 100 + 2 * eps - 1
        require_ok(li2 + eps > lj2 - eps, "tube_sharpness_sanity_failed")

    print(json.dumps({
        "status": "PASS",
        "mutants_killed": mutants_killed,
        "vectors_verified": vec_summary["vectors_total"],
        "total_mc_shots_verified": cert_summary["total_shots"],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    study = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    sys.exit(run_all_tests(study))
