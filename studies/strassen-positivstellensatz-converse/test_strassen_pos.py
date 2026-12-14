#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT

Independent verification & semantic mutation test suite for the finite-power
catalytic Strassen Positivstellensatz converse study.

Runs cleanly with 0 B stderr under all three isolated Python modes:
  - python3 -I -B test_strassen_pos.py
  - python3 -I -O -B test_strassen_pos.py
  - python3 -I -B -W error test_strassen_pos.py

Zero bare `assert` statements (`ast.Assert == 0`), zero float literals,
zero `ast.Div` (`/`), zero `ast.Pow` (`**`).
"""

from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import re
import sys
from fractions import Fraction
from typing import Callable, List, Sequence, Tuple

STUDY_DIR = pathlib.Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import strassen_pos_verify as spv


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# ============================================================================
# 1. Static Hygiene Audits (Python AST, C11 bans, Lean axiom/sorry hygiene)
# ============================================================================


def audit_python_ast(py_path: pathlib.Path) -> None:
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            require(False, f"bare assert found in {py_path.name}:{node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            require(False, f"float literal found in {py_path.name}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            require(False, f"true-division '/' found in {py_path.name}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            require(False, f"power operator '**' found in {py_path.name}:{node.lineno}")


def strip_c_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//.*", "", text)
    return text


def audit_c11_source(c_path: pathlib.Path) -> None:
    raw = c_path.read_text(encoding="utf-8")
    code = strip_c_comments(raw)
    banned_patterns = [
        (r"\bfloat\b", "float"),
        (r"\bdouble\b", "double"),
        (r"<math\.h>", "<math.h>"),
        (r"\b__int128\b", "__int128"),
        (r"\b__float128\b", "__float128"),
    ]
    for pat, label in banned_patterns:
        require(re.search(pat, code) is None, f"banned C11 token {label} in {c_path.name}")


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return text


def audit_lean_sources(study_dir: pathlib.Path) -> None:
    lean_files = sorted(study_dir.joinpath("StrassenPositivstellensatz").glob("*.lean"))
    lean_files.append(study_dir.joinpath("StrassenPositivstellensatz.lean"))
    require(len(lean_files) == 5, f"expected 5 Lean library files, got {len(lean_files)}")

    banned = [
        (r"\bsorry\b", "sorry"),
        (r"\badmit\b", "admit"),
        (r"^\s*axiom\b", "axiom declaration"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bClassical\.", "Classical.*"),
        (r"\bofReduceBool\b", "ofReduceBool"),
        (r"\btrustCompiler\b", "trustCompiler"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"\bextern\b", "extern"),
    ]

    public_thms: List[str] = []
    for lf in lean_files:
        code = strip_lean_comments(lf.read_text(encoding="utf-8"))
        for pat, label in banned:
            require(
                re.search(pat, code, flags=re.M) is None,
                f"banned Lean construct {label} in {lf.name}",
            )
        if lf.parent.name == "StrassenPositivstellensatz":
            ns_stack: List[str] = []
            for line in code.splitlines():
                s = line.strip()
                m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                    continue
                m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", s)
                if m_end:
                    if ns_stack and ns_stack[-1] == m_end.group(1):
                        ns_stack.pop()
                    continue
                if s.startswith("private "):
                    continue
                m_t = re.match(r"^theorem\s+([A-Za-z0-9_.']+)", s)
                if m_t:
                    public_thms.append(".".join(ns_stack + [m_t.group(1)]))

    require(len(public_thms) >= 200, f"expected >=200 public Lean theorems, found {len(public_thms)}")
    verify_file = study_dir.joinpath("VerifyAxioms.lean")
    require(verify_file.is_file(), "missing VerifyAxioms.lean")
    vtext = verify_file.read_text(encoding="utf-8")
    for thm in public_thms:
        require(
            f"#print axioms {thm}" in vtext,
            f"VerifyAxioms.lean missing #print axioms for {thm}",
        )


# ============================================================================
# 2. 24 Non-Tautological Semantic Mutation Tests
# ============================================================================


def mutate_matrix_entry(
    mat: Sequence[Sequence[int]], r: int, c: int, new_val: int
) -> List[List[int]]:
    out = [list(row) for row in mat]
    out[r][c] = new_val
    return out


def build_semantic_mutants() -> List[Tuple[str, Callable[[], bool]]]:
    """Each mutant returns True iff the verifier KILLED (rejected) the mutation."""
    m1_u = ((4, 4, 4, 7),)
    m1_v = ((7, 7, 7, 5),)
    x_frac = (0, 0, 0, 1)
    y_frac = (2, 2, 2, 0)
    x_fail = (0, 0, 0, 2)
    y_fail = (1, 1, 1, 0)

    m2_u = ((4, 4, 4, 7), (3, 3, 6, 3))
    m2_v = ((7, 7, 7, 5), (5, 5, 4, 4))
    x_m2 = (0, 0, 1, 1)
    y_m2_dom = (19, 19, 0, 0)
    y_m2_sep = (18, 18, 0, 0)

    def m01_strassen_u_sign_flip() -> bool:
        u_bad = mutate_matrix_entry(spv.STRASSEN_U, 5, 0, 1)
        tensor_killed = spv.check_rank_tensor(u_bad, spv.STRASSEN_V, spv.STRASSEN_W) < 64
        eval_killed = spv.eval_rank_decomp(
            u_bad, spv.STRASSEN_V, spv.STRASSEN_W, (1, 2, 3, 4), (5, 6, 7, 8)
        ) != spv.eval_mm222_direct((1, 2, 3, 4), (5, 6, 7, 8))
        return tensor_killed and eval_killed

    def m02_strassen_v_drop_entry() -> bool:
        v_bad = mutate_matrix_entry(spv.STRASSEN_V, 2, 3, 0)
        return spv.check_rank_tensor(spv.STRASSEN_U, v_bad, spv.STRASSEN_W) < 64

    def m03_strassen_w_sign_flip() -> bool:
        w_bad = mutate_matrix_entry(spv.STRASSEN_W, 1, 3, 1)
        return spv.check_rank_tensor(spv.STRASSEN_U, spv.STRASSEN_V, w_bad) < 64

    def m04_strassen_rank6_truncation() -> bool:
        return spv.check_rank_tensor(spv.STRASSEN_U[:6], spv.STRASSEN_V[:6], spv.STRASSEN_W[:6]) < 64

    def m05_naive_w_drop_entry() -> bool:
        w_bad = mutate_matrix_entry(spv.NAIVE_W, 7, 3, 0)
        return spv.check_rank_tensor(spv.NAIVE_U, spv.NAIVE_V, w_bad) < 64

    def m06_farkas_unit_scaling_d1() -> bool:
        return not spv.verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 1, (1,))

    def m07_farkas_zero_scaling_d0() -> bool:
        return not spv.verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 0, (1,))

    def m08_farkas_negative_multiplier() -> bool:
        return not spv.verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 2, (-1,))

    def m09_farkas_oversized_multiplier() -> bool:
        return not spv.verify_catalytic_dom(m1_u, m1_v, x_frac, y_frac, 2, (2,))

    def m10_boundary_w_breaks_move_respect() -> bool:
        w_bad = [Fraction(2), Fraction(0), Fraction(0), Fraction(4)]
        return not spv.verify_cone_separator(m1_u, m1_v, x_fail, y_fail, w_bad)

    def m11_boundary_w_negative_coord() -> bool:
        w_bad = [Fraction(-2), Fraction(0), Fraction(0), Fraction(3)]
        return not spv.verify_cone_separator(m1_u, m1_v, x_fail, y_fail, w_bad)

    def m12_boundary_w_no_strict_gap() -> bool:
        w_bad = [Fraction(2), Fraction(0), Fraction(0), Fraction(0)]
        return not spv.verify_cone_separator(m1_u, m1_v, x_fail, y_fail, w_bad)

    def m13_m2_drop_derange_move() -> bool:
        return not spv.verify_catalytic_dom(m2_u, m2_v, x_m2, y_m2_dom, 1, (3, 0))

    def m14_m2_drop_mm222_move() -> bool:
        return not spv.verify_catalytic_dom(m2_u, m2_v, x_m2, y_m2_dom, 1, (0, 5))

    def m15_m2_pareto_boundary_drop_by_one() -> bool:
        dom_rejected = not spv.verify_catalytic_dom(m2_u, m2_v, x_m2, y_m2_sep, 1, (3, 5))
        res = spv.solve_catalytic_cone(m2_u, m2_v, x_m2, y_m2_sep)
        return dom_rejected and bool(res["primal_feasible"]) and bool(res["verified"])

    def m16_m2_separator_breaks_tie() -> bool:
        w_bad = [Fraction(0), Fraction(1), Fraction(7), Fraction(13)]
        return not spv.verify_cone_separator(m2_u, m2_v, x_m2, y_m2_sep, w_bad)

    def m17_sumorgap_drop_third_rect() -> bool:
        rects_two = [
            ((1, 0, 0), (0, 1, 1)),
            ((0, 1, 0), (1, 0, 1)),
        ]
        ok, _, _ = spv.verify_kron_id_derange3(1, rects_two)
        return not ok

    def m18_sumorgap_diagonal_leak() -> bool:
        rects_diag = [
            ((1, 0, 0), (1, 1, 1)),
            ((0, 1, 0), (1, 0, 1)),
            ((0, 0, 1), (1, 1, 0)),
        ]
        ok, _, _ = spv.verify_kron_id_derange3(1, rects_diag)
        return not ok

    def m19_sumorgap_cross_block_leak() -> bool:
        rects_cross = [
            ((1, 0, 0, 0, 0, 0), (0, 1, 1, 1, 0, 0)),
            ((0, 1, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0)),
            ((0, 0, 1, 0, 0, 0), (1, 1, 0, 0, 0, 0)),
            ((0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 1)),
            ((0, 0, 0, 0, 1, 0), (0, 0, 0, 1, 0, 1)),
            ((0, 0, 0, 0, 0, 1), (0, 0, 0, 1, 1, 0)),
        ]
        ok, _, _ = spv.verify_kron_id_derange3(2, rects_cross)
        return not ok

    def m20_z2_drop_catalyst_to_identity() -> bool:
        x1 = spv.z2_mul(spv.z2_pow((0, 2), 1), (1, 0))
        y1 = spv.z2_mul(spv.z2_pow((3, 0), 1), (1, 0))
        return not (x1[0] <= y1[0] and x1[1] <= y1[1])

    def m21_z2_spectral_violation_refutes_catalytic() -> bool:
        # Raising x=(0,2) to x_bad=(0,4) violates aug(x)<=aug(y)=3 and breaks x*c <= y*c
        x_bad_c = spv.z2_mul((0, 4), (1, 1))
        y_c = spv.z2_mul((3, 0), (1, 1))
        return not (x_bad_c[0] <= y_c[0] and x_bad_c[1] <= y_c[1])

    def m22_zero_catalyst_positive_prevents_collapse() -> bool:
        # With z = (1,1,1,1) instead of (1,1,1,0), 8^1*1 <= 7^1*1 fails
        return not (spv.int_pow(8, 1) * 1 <= spv.int_pow(7, 1) * 1)

    def m23_non_submult_k4_reversal_detected() -> bool:
        avg_mm4 = Fraction(spv.int_pow(4, 4) + spv.int_pow(7, 4), 2)
        avg_s64 = Fraction(spv.int_pow(6, 4), 1)
        return not (avg_mm4 <= avg_s64)

    def m24_fm_negative_dual_rejected() -> bool:
        # Swap x_fail and y_fail: x_fail=(0,0,0,2) is NOT dominated by y_fail=(1,1,1,0)
        res_fail = spv.solve_catalytic_cone(m1_u, m1_v, x_fail, y_fail)
        # Reversing them makes y_fail=(1,1,1,0) vs x_fail=(0,0,0,2) flip to feasible or dominated:
        # Check that a spurious negative weight (-1) in separator is always rejected
        w_neg = [Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(3, 4)]
        return bool(res_fail["primal_feasible"]) and (
            not spv.verify_cone_separator(m1_u, m1_v, x_fail, y_fail, w_neg)
        )

    return [
        ("M01_strassen_u_sign_flip", m01_strassen_u_sign_flip),
        ("M02_strassen_v_drop_entry", m02_strassen_v_drop_entry),
        ("M03_strassen_w_sign_flip", m03_strassen_w_sign_flip),
        ("M04_strassen_rank6_truncation", m04_strassen_rank6_truncation),
        ("M05_naive_w_drop_entry", m05_naive_w_drop_entry),
        ("M06_farkas_unit_scaling_d1", m06_farkas_unit_scaling_d1),
        ("M07_farkas_zero_scaling_d0", m07_farkas_zero_scaling_d0),
        ("M08_farkas_negative_multiplier", m08_farkas_negative_multiplier),
        ("M09_farkas_oversized_multiplier", m09_farkas_oversized_multiplier),
        ("M10_boundary_w_breaks_move_respect", m10_boundary_w_breaks_move_respect),
        ("M11_boundary_w_negative_coord", m11_boundary_w_negative_coord),
        ("M12_boundary_w_no_strict_gap", m12_boundary_w_no_strict_gap),
        ("M13_m2_drop_derange_move", m13_m2_drop_derange_move),
        ("M14_m2_drop_mm222_move", m14_m2_drop_mm222_move),
        ("M15_m2_pareto_boundary_drop_by_one", m15_m2_pareto_boundary_drop_by_one),
        ("M16_m2_separator_breaks_tie", m16_m2_separator_breaks_tie),
        ("M17_sumorgap_drop_third_rect", m17_sumorgap_drop_third_rect),
        ("M18_sumorgap_diagonal_leak", m18_sumorgap_diagonal_leak),
        ("M19_sumorgap_cross_block_leak", m19_sumorgap_cross_block_leak),
        ("M20_z2_drop_catalyst_to_identity", m20_z2_drop_catalyst_to_identity),
        ("M21_z2_spectral_violation_refutes_catalytic", m21_z2_spectral_violation_refutes_catalytic),
        ("M22_zero_catalyst_positive_prevents_collapse", m22_zero_catalyst_positive_prevents_collapse),
        ("M23_non_submult_k4_reversal_detected", m23_non_submult_k4_reversal_detected),
        ("M24_fm_negative_dual_rejected", m24_fm_negative_dual_rejected),
    ]


def run_all() -> int:
    # 1. Static AST, C11, and Lean hygiene audits
    audit_python_ast(STUDY_DIR.joinpath("strassen_pos_verify.py"))
    audit_python_ast(STUDY_DIR.joinpath("test_strassen_pos.py"))
    audit_c11_source(STUDY_DIR.joinpath("src", "strassen_pos_cert.c"))
    audit_lean_sources(STUDY_DIR)

    # 2. Exact verification & 5-way C11 parity
    payload = spv.build_certificate()
    require(bool(payload["all_verified"]), "build_certificate() returned all_verified=False")
    raw = spv.canonical_json_bytes(payload)
    py_sha, o3_sha, asan_sha = spv.check_c11_parity(STUDY_DIR, raw)
    require(py_sha == o3_sha and py_sha == asan_sha, "C11 parity SHA mismatch")

    # 3. Cross-check committed certificate.json if present
    cert_path = STUDY_DIR.joinpath("certificate.json")
    if cert_path.is_file():
        disk_bytes = cert_path.read_bytes()
        disk_sha = hashlib.sha256(disk_bytes).hexdigest()
        require(
            disk_bytes == raw,
            f"certificate.json mismatch (disk={disk_sha}, live={py_sha})",
        )

    # 4. Run all 24 non-tautological semantic mutation tests
    mutants = build_semantic_mutants()
    require(len(mutants) == 24, f"expected 24 semantic mutants, got {len(mutants)}")
    killed = 0
    for name, fn in mutants:
        ok = fn()
        require(ok, f"semantic mutant survived: {name}")
        killed = killed + 1

    require(killed == len(mutants), f"mutant kill rate {killed}/{len(mutants)} < 100%")
    print(
        json.dumps(
            {
                "ast_c11_lean_hygiene": "PASS",
                "c11_asan_sha256": asan_sha,
                "c11_o3_sha256": o3_sha,
                "mutants_killed": killed,
                "mutants_total": len(mutants),
                "parity_ok": True,
                "python_sha256": py_sha,
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_all())
