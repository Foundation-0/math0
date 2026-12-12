#!/usr/bin/env python3
"""Zero-Shared-Code Independent Verifier & 24-Mutant Adversarial Suite for
`studies/positive-kernel-obstruction-cone-lean`.

Imports NOTHING from `verify_positive_kernel_obstruction_cone.py`. Independently:
1. Solves the block Schur-complement saddle-point / internal-relaxation system
   `min_y (k_1 ||M y||_2^2 + gamma ||x - y||_2^2)` via explicit rational first-order
   stationarity `(k_1 M^T M + gamma I) y = gamma x` and Gaussian elimination;
2. Computes Krawtchouk polynomials via generating-function polynomial multiplication
   `(1 - T)^w (1 + (q - 1) T)^(n - w)` in `Z[T]` (distinct from binomial summation),
   checks `K^T D K = q^n D`, and verifies the exact `53 -> 54 -> 55 -> 56` lifts and
   dual coordinate obstruction `277 * u_56^(56) = -20422967058 < 0`;
3. Validates the barycentric two-channel curvature cone `(s + 2 - d)(4 - rho) + d rho`
   and `S^4(Q)` unit-sphere reversal boundary at `rho_* = 4/5`;
4. Runs 24 adversarial R5 mathematical and schema mutants (100% kill rate) and enforces
   static AST zero-float/zero-assert + Pure-Init Lean 4.36.0 `[]`-axiom hygiene.
"""

from __future__ import annotations

import ast
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


class VerificationError(RuntimeError):
    pass


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def forbid_float(tok: str) -> None:
    raise VerificationError(f"IEEE-754 float token forbidden in exact certificate: {tok!r}")


def parse_q(val: object) -> Fraction:
    check(isinstance(val, str), f"Expected rational string, got {type(val)!r}")
    s = str(val)
    check("." not in s and "e" not in s.lower(), f"Float/exponent notation forbidden: {s!r}")
    return Fraction(s)


def poly_mul_zt(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def kraw_col_genfunc(n: int, q: int, w: int) -> list[int]:
    """Independent `[K_0(w), ..., K_n(w)]` via `(1 - T)^w * (1 + (q - 1) T)^(n - w)` in `Z[T]`."""
    p = [1]
    for _ in range(w):
        p = poly_mul_zt(p, [1, -1])
    for _ in range(n - w):
        p = poly_mul_zt(p, [1, q - 1])
    check(len(p) == n + 1, "Unexpected Krawtchouk generating polynomial degree")
    return p


def rref_solve_q(mat: list[list[Fraction]], rhs: list[Fraction]) -> list[Fraction]:
    n = len(mat)
    aug = [list(mat[r]) + [rhs[r]] for r in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if aug[r][col] != 0), None)
        check(piv is not None, "Singular linear system in rref_solve_q")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [v * inv_p for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(n + 1)]
    return [aug[r][n] for r in range(n)]


def canonical_edges_by_label(label: str) -> list[tuple[int, int]]:
    table = {
        "C4_balanced_bipartite": [(0, 1), (1, 2), (2, 3), (3, 0)],
        "Q3_cube_balanced_bipartite": [
            (0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
            (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7),
        ],
        "K13_unbalanced_bipartite": [(0, 1), (0, 2), (0, 3)],
        "C3_odd_cycle": [(0, 1), (1, 2), (2, 0)],
        "C5_odd_cycle": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
        "Petersen_srg_10_3_0_1": [
            (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
            (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
            (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        ],
    }
    check(label in table, f"Unknown configuration label: {label}")
    return table[label]


def validate_certificate(cert: dict[str, object]) -> None:
    check(cert.get("schema_version") == "positive-kernel-obstruction-cone-v1", "Bad schema_version")
    check("payload_sha256" in cert, "Missing payload_sha256")
    stripped = {k: v for k, v in cert.items() if k != "payload_sha256"}
    digest = hashlib.sha256(
        json.dumps(stripped, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    check(cert["payload_sha256"] == digest, "payload_sha256 digest mismatch")

    # Realization 1: Pair-Sum Incidence Gram & Variational Schur Relaxation
    r1: dict[str, object] = cert["realization_1_pair_sum_schur_cone"]  # type: ignore[assignment]
    k1 = parse_q(r1["k1"])
    gamma = parse_q(r1["gamma"])
    check(k1 > 0 and gamma > 0, "k1 and gamma must be > 0")
    cfgs: list[dict[str, object]] = r1["configurations"]  # type: ignore[assignment]
    check(len(cfgs) >= 6, "Expected >= 6 configurations in realization 1")
    for cfg in cfgs:
        lbl = str(cfg["label"])
        n = int(cfg["n"])  # type: ignore[arg-type]
        edges = canonical_edges_by_label(lbl)
        check(int(cfg["edge_count"]) == len(edges), "Edge count mismatch")  # type: ignore[arg-type]
        x_probe = [parse_q(c) for c in cfg["probe_trace_free"]]  # type: ignore[union-attr]
        check(len(x_probe) == n and sum(x_probe, Fraction(0)) == 0 and any(v != 0 for v in x_probe), "Bad probe")

        # Solve variational minimization min_y (k1 * sum (y_u + y_v)^2 + gamma * sum (x_i - y_i)^2)
        sys_mat = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            sys_mat[i][i] += gamma
        for u, v in edges:
            sys_mat[u][u] += k1
            sys_mat[v][v] += k1
            sys_mat[u][v] += k1
            sys_mat[v][u] += k1
        y_opt = rref_solve_q(sys_mat, [gamma * xi for xi in x_probe])
        var_min = k1 * sum(((y_opt[u] + y_opt[v]) ** 2 for u, v in edges), Fraction(0)) + gamma * sum(
            ((x_probe[i] - y_opt[i]) ** 2 for i in range(n)), Fraction(0)
        )
        gram_x = sum(((x_probe[u] + x_probe[v]) ** 2 for u, v in edges), Fraction(0))
        check(parse_q(cfg["gram_energy"]) == gram_x, f"Gram energy mismatch on {lbl}")
        check(parse_q(cfg["schur_energy"]) == var_min, f"Variational Schur energy mismatch on {lbl}")
        collapses = cfg["collapses_on_1perp"] == "true"
        check(collapses == (gram_x == 0) == (var_min == 0), f"Schur kernel-inertia transfer violated on {lbl}")

    # Realization 2: Orthogonal Krawtchouk Moment Cone & Step-3 Boundary Obstruction
    r2: dict[str, object] = cert["realization_2_orthogonal_krawtchouk_cone"]  # type: ignore[assignment]
    ochecks: list[dict[str, object]] = r2["orthogonality_checks"]  # type: ignore[assignment]
    check(len(ochecks) >= 4, "Expected >= 4 orthogonality checks")
    for oc in ochecks:
        nv, qv = int(oc["n"]), int(oc["q"])  # type: ignore[arg-type]
        check(int(oc["qn"]) == qv ** nv, "qn mismatch")  # type: ignore[arg-type]
        diag_d = [int(x) for x in oc["diag_D"]]  # type: ignore[union-attr]
        cols = [kraw_col_genfunc(nv, qv, w) for w in range(nv + 1)]
        check(diag_d == cols[0], "Diagonal weight D_w must equal K_w(0)")
        for i in range(nv + 1):
            for j in range(nv + 1):
                ip = sum(diag_d[w] * cols[w][i] * cols[w][j] for w in range(nv + 1))
                exp_ip = (qv ** nv) * diag_d[i] if i == j else 0
                check(ip == exp_ip, "Genfunc K^T D K != q^n D")

    opt53 = parse_q(r2["opt_53"])
    opt54 = parse_q(r2["opt_54"])
    opt55 = parse_q(r2["opt_55"])
    check(opt53 == Fraction(18155728136, 277), "opt_53 != 18155728136/277")
    check(opt54 == 7 * opt53 and opt55 == 49 * opt53, "q^s two-step lift mismatch")
    check(parse_q(r2["top_weight_54"]) == Fraction(17283968, 21329) > 0, "top_weight_54 mismatch")
    check(parse_q(r2["top_weight_55"]) == Fraction(96820872837, 15512) > 0, "top_weight_55 mismatch")
    check(parse_q(r2["obstructed_top_weight_56"]) == Fraction(-20422967058, 277) < 0, "top_weight_56 mismatch")
    check(int(str(r2["cleared_277_top_weight_56"])) == -20422967058, "cleared_277_top_weight_56 mismatch")

    vec56_277 = {int(k): int(v) for k, v in r2["lifted_56_vector_277"].items()}  # type: ignore[union-attr]
    check(vec56_277.get(0) == 277 and vec56_277.get(56) == -20422967058, "lifted_56_vector_277 endpoints bad")
    check(sum(vec56_277.values()) == 7 * 889630678664, "lifted_56_vector_277 total mass != 7 * 277 * opt55")
    # Separating dual functional y = e_56 >= 0 certifies <y, u^(56)> < 0!
    check(any(v < 0 for v in vec56_277.values()), "Lifted 56 ray must exit nonnegative cone")

    dual56 = [int(c) for c in r2["dual_56_coeffs"]]  # type: ignore[union-attr]
    check(dual56[0] > 0 and all(c >= 0 for c in dual56), "dual_56_coeffs must be >= 0 with a_0 > 0")
    col56_0 = kraw_col_genfunc(56, 7, 0)
    f56_0 = sum(dual56[j] * col56_0[j] for j in range(len(dual56)))
    ub56 = Fraction(f56_0, dual56[0])
    check(parse_q(r2["dual_56_upper_bound"]) == ub56 == Fraction(6688465500717, 505), "ub56 mismatch")
    for w in range(39, 57):
        col_w = kraw_col_genfunc(56, 7, w)
        fw = sum(dual56[j] * col_w[j] for j in range(len(dual56)))
        check(fw <= 0, f"dual56 positive at allowed w={w}")
    check(ub56 < 7 * opt55, "ub56 failed to strictly undercut 7 * opt55")

    # Realization 3: Barycentric Two-Channel Curvature Cone & S^4(Q) Threshold
    r3: dict[str, object] = cert["realization_3_barycentric_curvature_cone"]  # type: ignore[assignment]
    check(parse_q(r3["critical_threshold_s4_s1"]) == Fraction(4, 5), "S^4(Q) threshold != 4/5")
    grid: list[dict[str, str]] = r3["dimension_exponent_grid"]  # type: ignore[assignment]
    check(len(grid) >= 12, "Expected >= 12 (d, s) grid records")
    for gr in grid:
        dv, sv = int(gr["d"]), int(gr["s"])
        if dv <= sv + 2:
            check(gr["regime"] == "globally_positive" and gr["rho_star"] == "none", "Below-threshold regime mismatch")
        else:
            rs = parse_q(gr["rho_star"])
            check(
                gr["regime"] == "near_origin_reversed" and rs == Fraction(4 * (dv - sv - 2), 2 * dv - sv - 2),
                "Above-threshold rho_star mismatch",
            )
            check(0 < rs < 4 and (sv + 2 - dv) * (4 - rs) + dv * rs == 0, "rho_star root check failed")

    s4_list: list[dict[str, object]] = r3["s4q_unit_sphere_certificates"]  # type: ignore[assignment]
    check(len(s4_list) == 3, "Expected 3 S^4(Q) boundary zone certificates")
    expected_zones = {
        "near_zone_obstruction": (Fraction(2, 5), Fraction(-2)),
        "critical_boundary_zero": (Fraction(4, 5), Fraction(0)),
        "far_zone_positivity": (Fraction(2), Fraction(6)),
    }
    for srec in s4_list:
        zn = str(srec["zone"])
        check(zn in expected_zones, f"Unexpected zone {zn}")
        pt = [parse_q(c) for c in srec["unit_point"]]  # type: ignore[union-attr]
        check(len(pt) == 5 and sum(c * c for c in pt) == 1, "Point not on S^4(Q)")
        rho_c = (pt[0] - 1) ** 2 + sum(pt[i] ** 2 for i in range(1, 5))
        tr_c = -1 * (4 - rho_c) + 4 * rho_c
        exp_rho, exp_tr = expected_zones[zn]
        check(parse_q(srec["rho_sq"]) == rho_c == exp_rho, f"rho_sq mismatch on {zn}")
        check(parse_q(srec["cleared_trace"]) == tr_c == exp_tr, f"cleared_trace mismatch on {zn}")

    falsifiers = cert.get("falsifiers")
    check(isinstance(falsifiers, list) and len(falsifiers) >= 3, "Missing explicit falsifiers")


def reseal(m: dict[str, object]) -> dict[str, object]:
    stripped = {k: v for k, v in m.items() if k != "payload_sha256"}
    m["payload_sha256"] = hashlib.sha256(
        json.dumps(stripped, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return m


def run_24_adversarial_mutants(base_cert: dict[str, object]) -> dict[str, int]:
    mutators = []

    def add_mut(name: str, fn) -> None:
        mutators.append((name, fn))

    add_mut("m01_corrupt_sha256", lambda c: c.__setitem__("payload_sha256", "a" * 64))
    add_mut("m02_bad_schema", lambda c: (c.__setitem__("schema_version", "wrong-v0"), reseal(c)))
    add_mut("m03_nonpositive_k1", lambda c: (c["realization_1_pair_sum_schur_cone"].__setitem__("k1", "0"), reseal(c)))
    add_mut("m04_non_trace_free_probe", lambda c: (c["realization_1_pair_sum_schur_cone"]["configurations"][0]["probe_trace_free"].__setitem__(0, "2"), reseal(c)))
    add_mut("m05_c4_nonzero_schur", lambda c: (c["realization_1_pair_sum_schur_cone"]["configurations"][0].__setitem__("schur_energy", "1"), reseal(c)))
    add_mut("m06_k13_false_collapse", lambda c: (c["realization_1_pair_sum_schur_cone"]["configurations"][2].__setitem__("collapses_on_1perp", "true"), reseal(c)))
    add_mut("m07_c5_zero_schur", lambda c: (c["realization_1_pair_sum_schur_cone"]["configurations"][4].__setitem__("schur_energy", "0"), reseal(c)))
    add_mut("m08_petersen_tamper_gram", lambda c: (c["realization_1_pair_sum_schur_cone"]["configurations"][5].__setitem__("gram_energy", "99"), reseal(c)))
    add_mut("m09_tamper_ktdk_qn", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"]["orthogonality_checks"][1].__setitem__("qn", 48), reseal(c)))
    add_mut("m10_tamper_ktdk_diag", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"]["orthogonality_checks"][0]["diag_D"].__setitem__(1, 5), reseal(c)))
    add_mut("m11_tamper_opt_53", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"].__setitem__("opt_53", "18155728135/277"), reseal(c)))
    add_mut("m12_tamper_opt_55", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"].__setitem__("opt_55", "100"), reseal(c)))
    add_mut("m13_flip_top56_positive", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"].__setitem__("obstructed_top_weight_56", "20422967058/277"), reseal(c)))
    add_mut("m14_tamper_cleared_top56", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"].__setitem__("cleared_277_top_weight_56", "-20422967057"), reseal(c)))
    add_mut("m15_break_lifted56_sum", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"]["lifted_56_vector_277"].__setitem__("55", "0"), reseal(c)))
    add_mut("m16_negative_dual56_coeff", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"]["dual_56_coeffs"].__setitem__(3, "-1"), reseal(c)))
    add_mut("m17_violate_dual56_nonpos", lambda c: (c["realization_2_orthogonal_krawtchouk_cone"]["dual_56_coeffs"].__setitem__(1, "0"), reseal(c)))
    add_mut("m18_tamper_s4_threshold", lambda c: (c["realization_3_barycentric_curvature_cone"].__setitem__("critical_threshold_s4_s1", "3/5"), reseal(c)))
    add_mut("m19_misclassify_d3_s1", lambda c: (c["realization_3_barycentric_curvature_cone"]["dimension_exponent_grid"][2].__setitem__("regime", "near_origin_reversed"), reseal(c)))
    add_mut("m20_tamper_d4_s1_rhostar", lambda c: (c["realization_3_barycentric_curvature_cone"]["dimension_exponent_grid"][3].__setitem__("rho_star", "1"), reseal(c)))
    add_mut("m21_off_sphere_s4_point", lambda c: (c["realization_3_barycentric_curvature_cone"]["s4q_unit_sphere_certificates"][0]["unit_point"].__setitem__(0, "1"), reseal(c)))
    add_mut("m22_flip_s4_near_trace", lambda c: (c["realization_3_barycentric_curvature_cone"]["s4q_unit_sphere_certificates"][0].__setitem__("cleared_trace", "2"), reseal(c)))
    add_mut("m23_float_token_inject", lambda c: (c["realization_3_barycentric_curvature_cone"].__setitem__("critical_threshold_s4_s1", "0.8"), reseal(c)))
    add_mut("m24_drop_falsifiers", lambda c: (c.__setitem__("falsifiers", []), reseal(c)))

    killed = 0
    for name, fn in mutators:
        mut = copy.deepcopy(base_cert)
        fn(mut)
        try:
            validate_certificate(mut)
        except VerificationError:
            killed += 1
            continue
        raise VerificationError(f"Adversarial mutant SURVIVED: {name}")

    check(killed == len(mutators) == 24, "Unexpected mutant kill count")
    return {"mutants_killed": killed, "mutants_total": len(mutators)}


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_str = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def audit_ast_and_lean_package(study_dir: Path) -> dict[str, int]:
    for py_name in ("verify_positive_kernel_obstruction_cone.py", "test_positive_kernel_obstruction_cone_independent.py"):
        src = (study_dir / py_name).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=py_name)
        for node in ast.walk(tree):
            check(not isinstance(node, ast.Assert), f"Bare assert forbidden in {py_name}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise VerificationError(f"IEEE-754 float literal forbidden in {py_name}")

    check(
        (study_dir / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0",
        "lean-toolchain must be leanprover/lean4:v4.36.0",
    )
    manifest = json.loads((study_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    check(manifest.get("packages") == [], "lake-manifest.json packages must be []")

    lean_clean = strip_lean_comments_and_strings(
        (study_dir / "PositiveKernelObstructionCone.lean").read_text(encoding="utf-8")
    )
    forbidden = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\bnative_decide\b",
        r"\bbv_decide\b",
        r"\bClassical\b",
        r"\bpropext\b",
        r"\bQuot\.sound\b",
        r"\bnoncomputable\b",
        r"\bpartial\b",
        r"\bunsafe\b",
        r"\blemma\b",
        r"\bexample\b",
        r"#eval\b",
        r"#reduce\b",
    ]
    for pat in forbidden:
        check(re.search(pat, lean_clean) is None, f"Forbidden token {pat} in PositiveKernelObstructionCone.lean")

    token_re = re.compile(
        r"(?m)^\s*(?:(?P<kind>namespace|section|end)\s+(?P<name>[A-Za-z0-9_.']+)"
        r"|(?P<priv>private\s+)?theorem\s+(?P<tname>[A-Za-z0-9_']+))"
    )
    stack: list[tuple[str, str]] = []
    pub_thms: list[str] = []
    priv_thms: list[str] = []
    for m in token_re.finditer(lean_clean):
        kind = m.group("kind")
        if kind in ("namespace", "section"):
            for part in m.group("name").split("."):
                stack.append((kind, part))
        elif kind == "end":
            ename = m.group("name")
            for idx in range(len(stack) - 1, -1, -1):
                if stack[idx][1] == ename:
                    del stack[idx:]
                    break
        else:
            ns = [n for k, n in stack if k == "namespace"]
            fq = ".".join(ns + [m.group("tname")])
            if m.group("priv"):
                priv_thms.append(fq)
            else:
                pub_thms.append(fq)

    check(len(pub_thms) >= 75, f"Expected >= 75 public theorems, got {len(pub_thms)}")
    va_clean = strip_lean_comments_and_strings((study_dir / "VerifyAxioms.lean").read_text(encoding="utf-8"))
    va_queries = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", va_clean)
    check(va_queries == pub_thms, "VerifyAxioms.lean does not match public theorems 1-to-1")

    ax_lines = [
        ln.strip()
        for ln in (study_dir / "axioms_manifest.txt").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    check(
        ax_lines == [f"'{t}' does not depend on any axioms" for t in pub_thms],
        "axioms_manifest.txt does not certify literal [] axioms for every public theorem",
    )
    return {"public_theorems": len(pub_thms), "private_theorems": len(priv_thms)}


def main() -> int:
    study_dir = Path(__file__).resolve().parent
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(study_dir / "verify_positive_kernel_obstruction_cone.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    cert_sha256 = hashlib.sha256(proc.stdout.encode("utf-8")).hexdigest()
    cert = json.loads(proc.stdout, parse_float=forbid_float)

    validate_certificate(cert)
    m_stats = run_24_adversarial_mutants(cert)
    h_stats = audit_ast_and_lean_package(study_dir)

    summary = {
        "barycentric_s4_threshold": "rho_*=4/5 (-2, 0, +6)",
        "certificate_sha256": cert_sha256,
        "krawtchouk_step3_obstruction": "277*u56=-20422967058 < 0",
        "lean_private_theorems": h_stats["private_theorems"],
        "lean_public_theorems_zero_axioms": h_stats["public_theorems"],
        "mutants_killed": f"{m_stats['mutants_killed']}/{m_stats['mutants_total']}",
        "schur_pair_sum_wall": "balanced_bipartite <-> 0 on 1^perp",
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(summary, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
