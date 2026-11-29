#!/usr/bin/env python3
"""
Zero-Shared-Code Pure-Z/Q Verifier & Lean 4.36.0 Auditor for:
  Contractive Birkhoff Polytope (cmHC), Krasnosel'skii-Mann (eta = 3/8),
  Al-Kashi 1/625 Contraction, and Coprime INT8 CRT vs BF16 ABFT.

Pure Python 3 stdlib (`int`, `fractions.Fraction`, `ast`, `json`, `hashlib`, `random`).
Zero IEEE-754 Python floats, zero `ast.Div` (`/`), zero `ast.Pow` (`**`), zero bare `assert`,
zero host-path leaks.

Covers:
  1. `cmHC` Sinkhorn-free Birkhoff doubly-stochastic mixing (`P_gamma = gamma P + (1-gamma) J/n`),
     exact `l_inf`/`l_1` non-expansiveness, `1^perp` strict `gamma`-contraction (`97/100`),
     multi-step spectral residual decay vs non-Birkhoff `Amax = 3000` blowup;
  2. Krasnosel'skii-Mann `eta = 3/8` damped iteration (`[-1, 0]` <= `5/8`, `-1 -> 1/4`),
     quantized loop `K=1`-benign vs `K=2` margin breach, and Al-Kashi `1427`
     (*Risala al-Watar wa-l-Jayb*, `ISMI /text/130763`) `1/625` cubic contraction over exact
     `int_isqrt` sexagesimal iterates plus the `KM_{3/8}` damped factor (`391/625`) & chord wall;
  3. `OS2-Xe` coprime INT8 CRT (`{251, 253, 255}`, `{251, 253, 255, 256}`, `{127, 128, 255}`)
     on `64x64` randomized INT8 GEMMs (`0/32,768` mismatches), `VPMADDUBSW` drift witness,
     and pure-integer IEEE-754 BF16 ABFT (ULP-masking false negatives) vs
     `100%` deterministic RRNS + `GF(2^61 - 1)` Freivalds fault detection (`1200/1200` + `200/200`);
  4. Pure-`Init` Lean `4.36.0` static + live kernel (`lake build` + `leanchecker --fresh`) +
     `VerifyAxioms.lean` (`20/20` zero-axiom theorems), Lean-Python constant cross-binding,
     `contractive_birkhoff_crt_spec.json` cryptographic binding, `REPORT.md` parity, and `24/24`
     negative controls.
"""
from __future__ import annotations

import argparse
import ast
from collections.abc import Callable, Sequence
from fractions import Fraction
import hashlib
import hmac
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from typing import Any


STUDY_DIR = Path(__file__).resolve().parent
SPEC_FILENAME = "contractive_birkhoff_crt_spec.json"
CERT_FILENAME = "contractive_birkhoff_crt_certificate.json"
REPORT_FILENAME = "REPORT.md"
PINNED_SPEC_SHA256 = "daff7ec9ecf63739e5bf4af51dc43c9571bd60db0982b572238d4d551af8a6e4"

EXPECTED_THEOREM_NAMES: tuple[str, ...] = (
    "birkhoff_linf_nonexpansive",
    "birkhoff_l1_conservation_and_nonexpansive",
    "cmhc_barycenter_mixture_doubly_stochastic",
    "cmhc_zero_mean_subspace_exact_contraction",
    "cmhc_multi_step_geometric_decay",
    "km_contractive_step_bound",
    "km_eta_3_8_contraction_spectrum",
    "km_quantized_loop_error_amplification",
    "kashi_cubic_banach_contraction_pure",
    "kashi_sin1_contraction_factor_625_pure",
    "kashi_sin1_iterated_625_decay",
    "kashi_cmhc_km_unified_isomorphism",
    "kashi_cancellation_chord_wall_pure",
    "crt2_general_bijection_and_hom",
    "os2_crt3_251_253_255_bijection_and_hom",
    "os2_crt4_251_253_255_256_bijection_and_hom",
    "os2_alt_127_128_255_bijection_and_hom",
    "os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat",
    "os2_rrns_251_253_255_256_fault_detection",
    "os2_freivalds_gf2p61_clean_complete",
)
EXPECTED_LEAN_THEOREMS = len(EXPECTED_THEOREM_NAMES)
EXPECTED_NEGATIVE_CONTROLS = 24
MERSENNE_61 = 2305843009213693951
FORBIDDEN_LEAN_AXIOMS: tuple[str, ...] = (
    "Classical.choice",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "_native.bv_decide",
)
EXPECTED_SPEC_KILL_GATE_KEYS: tuple[str, ...] = (
    "lean_zero_axioms_20_of_20",
    "cmhc_km_kashi_exact_verified",
    "os2_crt_exact_64x64_zero_mismatch",
    "crt_freivalds_100pct_vs_bf16_abft_miss",
    "pure_q_ast_and_negative_controls_pass",
)


class ExactVerificationError(ValueError):
    """Fail-closed typed verification error."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}: {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise ExactVerificationError(code, message)


def is_strict_int(val: Any) -> bool:
    return type(val) is int


def int_pow(base: int, exp: int) -> int:
    """Exact integer power without Python `**` (`ast.Pow`)."""
    require_ok(is_strict_int(base) and is_strict_int(exp) and exp >= 0, "BAD_INT_POW", "Expected non-negative strict ints")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def int_mod_inv(a: int, mod_m: int) -> int:
    """Exact pure-integer modular inverse via Extended Euclidean Algorithm (zero pow)."""
    require_ok(is_strict_int(a) and is_strict_int(mod_m) and mod_m > 1, "BAD_MOD_INV", "Expected strict ints with mod > 1")
    t, new_t = 0, 1
    r, new_r = mod_m, a % mod_m
    while new_r != 0:
        q = r // new_r
        t, new_t = new_t, t - q * new_t
        r, new_r = new_r, r - q * new_r
    require_ok(r == 1, "CRT_NOT_COPRIME", f"No modular inverse for {a} mod {mod_m}")
    return t + mod_m if t < 0 else t


def q_pow(base: Fraction, exp: int) -> Fraction:
    """Exact rational power without Python `**` (`ast.Pow`)."""
    require_ok(isinstance(base, Fraction) and is_strict_int(exp) and exp >= 0, "BAD_Q_POW", "Expected Fraction and non-negative int")
    return Fraction(int_pow(base.numerator, exp), int_pow(base.denominator, exp))


def q_div(num: int | Fraction, den: int | Fraction) -> Fraction:
    """Exact rational division without Python `/` (`ast.Div`)."""
    require_ok(isinstance(num, Fraction) or is_strict_int(num), "BAD_Q_DIV", "Expected Fraction or strict int numerator")
    require_ok(isinstance(den, Fraction) or is_strict_int(den), "BAD_Q_DIV", "Expected Fraction or strict int denominator")
    fn = num if isinstance(num, Fraction) else Fraction(num, 1)
    fd = den if isinstance(den, Fraction) else Fraction(den, 1)
    require_ok(fd != Fraction(0, 1), "ZERO_DIVISION", "Division by zero in exact rational arithmetic")
    return fn * Fraction(fd.denominator, fd.numerator)


def q_abs(val: Fraction) -> Fraction:
    return -val if val < Fraction(0, 1) else val


def fmt_q(val: Fraction) -> str:
    return str(val.numerator) if val.denominator == 1 else f"{val.numerator}/{val.denominator}"


def parse_q_str(raw: Any, code: str = "BAD_RATIONAL_STR") -> Fraction:
    require_ok(type(raw) is str and len(raw) > 0, code, f"Expected non-empty rational string, got {raw!r}")
    parts = raw.split("/")
    require_ok(len(parts) in (1, 2), code, f"Malformed rational string {raw!r}")
    require_ok(all(re.fullmatch(r"-?[0-9]+", p) is not None for p in parts), code, f"Non-integer token in {raw!r}")
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    require_ok(den > 0, code, f"Non-positive denominator in {raw!r}")
    return Fraction(num, den)


def fmt_dec_q(val: Fraction, places: int = 12) -> str:
    scale = int_pow(10, places)
    sign = "-" if val < Fraction(0, 1) else ""
    av = q_abs(val)
    scaled = (av.numerator * scale) // av.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{frac:0{places}d}"


def int_isqrt(n: int) -> int:
    """Exact floor integer square root in pure integer arithmetic (zero math module)."""
    require_ok(is_strict_int(n) and n >= 0, "ISQRT_DOMAIN", "Expected non-negative strict int")
    if n < 2:
        return n
    lo = 1
    hi = 1 << ((n.bit_length() + 1) >> 1)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def _reject_json_float(token: str) -> Any:
    raise ExactVerificationError("JSON_FLOAT_FORBIDDEN", f"Disallowed JSON float/constant token: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require_ok(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def loads_strict_json(raw: str) -> Any:
    return json.loads(
        raw,
        parse_float=_reject_json_float,
        parse_constant=_reject_json_float,
        object_pairs_hook=_reject_dup_keys,
    )


def strict_json_equal(a: Any, b: Any) -> bool:
    """Type-strict deep equality rejecting bool/int coercion."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def validate_spec_schema(obj: Any) -> dict[str, Any]:
    require_ok(isinstance(obj, dict), "BAD_SPEC_TYPE", "Spec must be a JSON object")
    require_ok(obj.get("schema") == "math0.contractive_birkhoff_kashi_crt.spec.v1", "BAD_SPEC_SCHEMA", "Unexpected spec schema")
    require_ok(type(obj.get("title")) is str and len(obj["title"]) > 0, "BAD_SPEC_TITLE", "Unexpected spec title")
    require_ok(obj.get("oracle_class") == "exact", "BAD_ORACLE_CLASS", "Expected exact oracle_class")
    require_ok(obj.get("execution_mode") == "cpu_only_pure_q_and_pure_init_lean436", "BAD_EXECUTION_MODE", "Unexpected execution_mode")
    require_ok(
        is_strict_int(obj.get("expected_negative_controls")) and obj.get("expected_negative_controls") == EXPECTED_NEGATIVE_CONTROLS,
        "BAD_NEG_CTRL_SPEC",
        "Unexpected expected_negative_controls",
    )
    kg = obj.get("kill_gates")
    require_ok(
        isinstance(kg, dict)
        and set(kg.keys()) == set(EXPECTED_SPEC_KILL_GATE_KEYS)
        and all(type(v) is str and len(v) > 0 for v in kg.values()),
        "BAD_KILL_GATES_SPEC",
        "Spec kill_gates keys/descriptions mismatch",
    )
    ls = obj.get("lean_spec")
    require_ok(
        isinstance(ls, dict)
        and ls.get("allow_packages") == []
        and is_strict_int(ls.get("expected_theorem_count"))
        and ls.get("expected_theorem_count") == EXPECTED_LEAN_THEOREMS
        and ls.get("module") == "ContractiveBirkhoffAndCRT"
        and ls.get("verify_module") == "VerifyAxioms"
        and ls.get("toolchain") == "leanprover/lean4:v4.36.0"
        and isinstance(ls.get("forbidden_axioms"), list)
        and len(ls.get("forbidden_axioms")) > 0
        and all(type(ax) is str and ax in FORBIDDEN_LEAN_AXIOMS for ax in ls.get("forbidden_axioms")),
        "BAD_LEAN_SPEC",
        "Unexpected lean_spec",
    )
    return obj


def load_and_verify_spec(study_dir: Path, raw_override: str | None = None) -> tuple[dict[str, Any], str]:
    if raw_override is not None:
        raw_bytes = raw_override.encode("utf-8")
    else:
        p = study_dir.joinpath(SPEC_FILENAME)
        require_ok(p.is_file(), "MISSING_SPEC", f"Missing {SPEC_FILENAME}")
        raw_bytes = p.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    require_ok(hmac.compare_digest(sha, PINNED_SPEC_SHA256), "SPEC_SHA_MISMATCH", f"{sha} != {PINNED_SPEC_SHA256}")
    obj = validate_spec_schema(loads_strict_json(raw_bytes.decode("utf-8")))
    return obj, sha


# ---------------------------------------------------------------------------
# AST Hygiene Gate (Zero float/complex/div/pow/assert/banned imports)
# ---------------------------------------------------------------------------

def check_ast_zero_float_zero_div_zero_assert(
    script_path: Path,
    source_override: str | None = None,
) -> dict[str, int]:
    src = source_override if source_override is not None else script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    floats = 0
    divs = 0
    pows = 0
    asserts = 0
    banned_names = {
        "float", "complex", "pow", "round", "eval", "exec", "compile",
        "__import__", "__builtins__", "builtins", "getattr", "setattr", "delattr",
        "globals", "locals", "vars", "importlib",
        "operator", "math", "cmath", "decimal", "statistics",
    }
    banned_modules = {"builtins", "math", "cmath", "decimal", "statistics", "operator", "numpy", "torch", "scipy", "importlib"}
    banned_attrs = {
        "float", "complex", "pow", "round", "eval", "exec", "compile",
        "getattr", "setattr", "delattr", "globals", "locals", "vars",
        "__import__", "__globals__",
        "truediv", "itruediv", "rtruediv",
        "__truediv__", "__itruediv__", "__rtruediv__",
        "__pow__", "__ipow__", "__rpow__",
        "from_float", "from_decimal",
    }

    fraction_names: set[str] = {"Fraction"}
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module == "fractions":
            for alias in node.names:
                if alias.name == "Fraction":
                    fraction_names.add(alias.asname or alias.name)
                elif alias.name == "*":
                    floats += 1
        elif isinstance(node, ast.Assign) and isinstance(node.value, ast.Name) and node.value.id in fraction_names:
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    fraction_names.add(tgt.id)

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value is not None and node.value is not Ellipsis and not isinstance(node.value, (bool, int, str, bytes)):
            floats += 1
        elif isinstance(node, ast.Name) and node.id in banned_names:
            floats += 1
        elif isinstance(node, ast.Attribute) and node.attr in banned_attrs:
            floats += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    floats += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_modules:
                floats += 1
        elif isinstance(node, ast.Call):
            is_frac_call = (
                (isinstance(node.func, ast.Name) and node.func.id in fraction_names)
                or (isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction")
            )
            if is_frac_call:
                if len(node.args) != 2 or len(node.keywords) != 0:
                    floats += 1
                else:
                    for arg in node.args:
                        if isinstance(arg, ast.Starred):
                            floats += 1
                        elif isinstance(arg, ast.Constant) and not is_strict_int(arg.value):
                            floats += 1
        elif isinstance(node, ast.Div):
            divs += 1
        elif isinstance(node, ast.Pow):
            pows += 1
        elif isinstance(node, ast.Assert):
            asserts += 1

    require_ok(
        floats == 0 and divs == 0 and pows == 0 and asserts == 0,
        "AST_HYGIENE_FAIL",
        f"floats={floats}, divs={divs}, pows={pows}, asserts={asserts}",
    )
    return {"float_nodes": floats, "div_nodes": divs, "pow_nodes": pows, "assert_nodes": asserts}


# ---------------------------------------------------------------------------
# Part 1: `cmHC` Birkhoff Doubly-Stochastic Mixing & 1^perp Contraction
# ---------------------------------------------------------------------------

def mat_vec_q(M: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((M[i][j] * x[j] for j in range(len(x))), Fraction(0, 1)) for i in range(len(M))]


def mat_mul_q(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    k = len(B)
    n = len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0, 1)) for j in range(n)]
        for i in range(m)
    ]


def verify_birkhoff_doubly_stochastic(M: list[list[Fraction]]) -> None:
    n = len(M)
    require_ok(n > 0 and all(len(row) == n for row in M), "NON_SQUARE_BIRKHOFF", "Matrix must be non-empty square")
    for i in range(n):
        for j in range(n):
            require_ok(M[i][j] >= Fraction(0, 1), "NON_BIRKHOFF_NEGATIVE", f"Negative entry at ({i},{j})")
        require_ok(sum(M[i], Fraction(0, 1)) == Fraction(1, 1), "NON_BIRKHOFF_ROWSUM", f"Row {i} sum != 1")
    for j in range(n):
        col_sum = sum((M[i][j] for i in range(n)), Fraction(0, 1))
        require_ok(col_sum == Fraction(1, 1), "NON_BIRKHOFF_COLSUM", f"Col {j} sum != 1")


def build_cmhc_mixture(P: list[list[Fraction]], gamma: Fraction) -> list[list[Fraction]]:
    n = len(P)
    require_ok(Fraction(0, 1) <= gamma <= Fraction(1, 1), "BAD_CMHC_GAMMA", f"gamma={gamma} out of [0,1]")
    bar = q_div(Fraction(1, 1) - gamma, n)
    return [
        [gamma * P[i][j] + bar for j in range(n)]
        for i in range(n)
    ]


def validate_cmhc_spec(n: Any, gamma: Fraction) -> None:
    require_ok(is_strict_int(n) and n == 4 and type(gamma) is Fraction and gamma == Fraction(97, 100), "SPEC_CMHC_MISMATCH", "Unexpected cmHC spec")


def check_birkhoff_vector_step(P_mat: list[list[Fraction]], raw: list[Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    y_raw = mat_vec_q(P_mat, raw)
    linf_in = max(q_abs(v) for v in raw)
    linf_out = max(q_abs(v) for v in y_raw)
    l1_in = sum((q_abs(v) for v in raw), Fraction(0, 1))
    l1_out = sum((q_abs(v) for v in y_raw), Fraction(0, 1))
    require_ok(linf_out <= linf_in, "LINF_BLOWUP", "Birkhoff violated l_inf non-expansiveness")
    require_ok(l1_out <= l1_in, "L1_BLOWUP", "Birkhoff violated l_1 non-expansiveness")
    require_ok(sum(y_raw, Fraction(0, 1)) == sum(raw, Fraction(0, 1)), "MASS_CONSERVE_FAIL", "1^T P_gamma x != 1^T x")
    return linf_in, linf_out, l1_out


def check_cmhc_perp_step(
    P4: list[list[Fraction]],
    P_gamma: list[list[Fraction]],
    gamma: Fraction,
    x_perp: list[Fraction],
) -> Fraction:
    y_p = mat_vec_q(P4, x_perp)
    y_g = mat_vec_q(P_gamma, x_perp)
    for i in range(len(x_perp)):
        require_ok(y_g[i] == gamma * y_p[i], "PERP_EXACT_CONTRACTION_FAIL", "P_gamma != gamma P on 1^perp")
    norm_in = max(q_abs(v) for v in x_perp)
    norm_p = max(q_abs(v) for v in y_p)
    norm_g = max(q_abs(v) for v in y_g)
    require_ok(norm_g <= gamma * norm_in, "PERP_NORM_CONTRACTION_FAIL", "||P_gamma x_perp||_inf > gamma ||x_perp||_inf")
    return q_div(norm_g, norm_p) if norm_p > Fraction(0, 1) else Fraction(0, 1)


def check_cmhc_const_invariance(P_mat: list[list[Fraction]], c_vec: list[Fraction]) -> None:
    require_ok(mat_vec_q(P_mat, c_vec) == c_vec, "CONST_INV_FAIL", "P_gamma did not preserve constant vector")


def check_cmhc_multistep_identity(
    Pk: list[list[Fraction]],
    Pgk: list[list[Fraction]],
    bary: list[list[Fraction]],
    gk: Fraction,
    k: int,
) -> None:
    for i in range(len(Pk)):
        for j in range(len(Pk[i])):
            require_ok(
                Pgk[i][j] - bary[i][j] == gk * (Pk[i][j] - bary[i][j]),
                "MULTISTEP_SPECTRAL_FAIL",
                f"Spectral residual identity failed at k={k}",
            )


def check_amax_blowup_norm(blowup_norm: int, amax: int, steps: int) -> None:
    require_ok(
        is_strict_int(blowup_norm) and is_strict_int(amax) and is_strict_int(steps) and blowup_norm == int_pow(amax, steps),
        "BLOWUP_CHECK_FAIL",
        "Unexpected blowup norm",
    )


def verify_cmhc_and_birkhoff(study_spec: dict[str, Any]) -> dict[str, Any]:
    spec = study_spec["birkhoff_km_kashi"]
    gamma = parse_q_str(spec["cmhc_gamma_q"])
    n = spec["cmhc_dim"]
    validate_cmhc_spec(n, gamma)

    # 4x4 Birkhoff convex mixture of cyclic + swap + identity permutations
    perm_mats = [
        [[Fraction(1, 1) if j == ((i + 1) % 4) else Fraction(0, 1) for j in range(4)] for i in range(4)],
        [[Fraction(1, 1) if j == ((i + 2) % 4) else Fraction(0, 1) for j in range(4)] for i in range(4)],
        [[Fraction(1, 1) if j == (3 - i) else Fraction(0, 1) for j in range(4)] for i in range(4)],
        [[Fraction(1, 1) if j == i else Fraction(0, 1) for j in range(4)] for i in range(4)],
    ]
    weights = [Fraction(2, 5), Fraction(1, 5), Fraction(1, 5), Fraction(1, 5)]
    P4 = [
        [sum((weights[t] * perm_mats[t][i][j] for t in range(4)), Fraction(0, 1)) for j in range(4)]
        for i in range(4)
    ]
    verify_birkhoff_doubly_stochastic(P4)
    P_gamma = build_cmhc_mixture(P4, gamma)
    verify_birkhoff_doubly_stochastic(P_gamma)

    # Verify l_inf, l_1, 1-eigenvector, and 1^perp strict gamma-contraction
    rng = random.Random(study_spec["crt_and_abft"]["seed_base"] + 1)
    max_linf_ratio = Fraction(0, 1)
    max_perp_ratio = Fraction(0, 1)
    samples = [[Fraction(1, 1)] * 4] + [
        [Fraction(rng.randint(-120, 120), 17) for _ in range(4)] for _ in range(32)
    ]
    for raw in samples:
        linf_in, linf_out, _ = check_birkhoff_vector_step(P_gamma, raw)
        if linf_in > Fraction(0, 1):
            r = q_div(linf_out, linf_in)
            if r > max_linf_ratio:
                max_linf_ratio = r

        # Project onto 1^perp (sum = 0)
        mean_v = q_div(sum(raw, Fraction(0, 1)), 4)
        x_perp = [v - mean_v for v in raw]
        rp = check_cmhc_perp_step(P4, P_gamma, gamma, x_perp)
        if rp > max_perp_ratio:
            max_perp_ratio = rp

    # Constant vector invariance
    check_cmhc_const_invariance(P_gamma, [Fraction(19, 7)] * 4)

    # Multi-step spectral residual decay: (P_gamma)^k - J/n == gamma^k (P^k - J/n)
    bary = [[Fraction(1, 4) for _ in range(4)] for _ in range(4)]
    Pk = P4
    Pgk = P_gamma
    for k in range(1, 7):
        gk = q_pow(gamma, k)
        check_cmhc_multistep_identity(Pk, Pgk, bary, gk, k)
        Pk = mat_mul_q(Pk, P4)
        Pgk = mat_mul_q(Pgk, P_gamma)

    # Unnormalized non-Birkhoff Amax = 3000 blowup contrast
    M_blowup = [
        [Fraction(3000, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
    ]
    x_blow = [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)]
    for _ in range(4):
        x_blow = mat_vec_q(M_blowup, x_blow)
    blowup_norm = max(q_abs(v) for v in x_blow)
    check_amax_blowup_norm(int(blowup_norm), 3000, 4)

    return {
        "cmhc_dim": 4,
        "cmhc_gamma_q": fmt_q(gamma),
        "gamma_pow4_q": fmt_q(q_pow(gamma, 4)),
        "gamma_pow6_q": fmt_q(q_pow(gamma, 6)),
        "max_linf_ratio_q": fmt_q(max_linf_ratio),
        "perp_contraction_factor_q": fmt_q(max_perp_ratio),
        "spectral_decay_6steps_verified": True,
        "non_birkhoff_amax3000_4step_norm": int(blowup_norm),
    }


# ---------------------------------------------------------------------------
# Part 2: Krasnosel'skii-Mann `eta = 3/8` & Al-Kashi `1/625`
# ---------------------------------------------------------------------------

def check_km_spectral_damping(eta: Fraction, lam_samples: Sequence[Fraction]) -> Fraction:
    for lam in lam_samples:
        eff = (Fraction(1, 1) - eta) + eta * lam
        require_ok(q_abs(eff) <= Fraction(1, 1), "KM_NONEXPANSIVE_FAIL", f"KM factor > 1 at lam={lam}")
        if lam <= Fraction(0, 1):
            require_ok(q_abs(eff) <= Fraction(5, 8), "KM_ANTIDISSIPATIVE_FAIL", f"KM factor > 5/8 at lam={lam}")
    osc_factor = q_abs((Fraction(1, 1) - eta) + eta * Fraction(-1, 1))
    require_ok(osc_factor == Fraction(1, 4), "KM_OSC_MISMATCH", "Expected 1/4 at lambda=-1")
    return osc_factor


def check_km_quant_regime(
    eta: Fraction,
    eps_q: Fraction,
    margin: Fraction,
    L_uncanon: Fraction,
    L_canon: Fraction,
) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
    require_ok(eta > Fraction(0, 1) and eta <= Fraction(1, 1), "BAD_KM_ETA", "eta must be in (0, 1]")
    require_ok(L_canon < Fraction(1, 1) and L_uncanon > Fraction(1, 1), "BAD_KM_LIPS", "Expected L_canon < 1 < L_uncanon")
    rho_uncanon = q_abs(Fraction(1, 1) - eta) + eta * L_uncanon
    rho_canon = q_abs(Fraction(1, 1) - eta) + eta * L_canon
    e1 = eta * eps_q
    e2_uncanon = rho_uncanon * e1 + eta * eps_q
    e2_canon = rho_canon * e1 + eta * eps_q
    require_ok(e1 < margin, "KM_K1_NOT_BENIGN", "Expected K=1 error < margin")
    require_ok(e2_uncanon > margin, "KM_K2_NO_BREACH", "Expected uncanonicalized K=2 error > margin")
    require_ok(e2_canon < margin, "KM_CANON_BREACH", "Expected canonicalized K=2 error < margin")
    return rho_uncanon, rho_canon, e1, e2_uncanon, e2_canon


def check_km_recurrence_match(e_cur: Fraction, eta: Fraction, eps_q: Fraction, geom_acc: Fraction) -> None:
    require_ok(e_cur == eta * eps_q * geom_acc, "KM_GEOM_MISMATCH", "Geometric recurrence mismatch")


def validate_kashi_isqrt_denom(denom: int) -> None:
    require_ok(is_strict_int(denom) and denom == 1000000000000, "BAD_ISQRT_DENOM", "Expected 10^12")


def sqrt_int_bracket(m: int, denom: int) -> tuple[Fraction, Fraction]:
    lo = int_isqrt(m * denom * denom)
    require_ok(lo * lo < m * denom * denom and (lo + 1) * (lo + 1) > m * denom * denom, "ISQRT_BRACKET_FAIL", f"Bad bracket for {m}")
    return Fraction(lo, denom), Fraction(lo + 1, denom)


def check_sin3_range(sin3_lo: Fraction, sin3_hi: Fraction) -> None:
    require_ok(Fraction(0, 1) < sin3_lo and sin3_hi < Fraction(1, 10), "SIN3_RANGE_FAIL", "sin 3 deg bracket invalid")


def kashi_g_eval(s3: Fraction, x: Fraction, b_bound: Fraction) -> Fraction:
    require_ok(Fraction(0, 1) <= x <= b_bound, "KASHI_OUT_OF_DOMAIN", f"x={x} outside [0, 1/50]")
    return q_div(s3 + Fraction(4, 1) * x * x * x, 3)


def check_kashi_step_contract_and_map(
    xl_new: Fraction,
    xu_new: Fraction,
    g_diff: Fraction,
    prev_w: Fraction,
    kashi_lip: Fraction,
    b_bound: Fraction,
    step: int,
) -> None:
    require_ok(g_diff <= kashi_lip * prev_w, "KASHI_CONTRACTION_FAIL", f"Lipschitz > 1/625 at step {step}")
    require_ok(Fraction(0, 1) <= xl_new <= xu_new <= b_bound, "KASHI_SELF_MAP_FAIL", "Iterate escaped [0, 1/50]")


def check_kashi_sexagesimal_and_iso(sexagesimal_digits: list[int], km_kashi_factor: Fraction) -> None:
    require_ok(
        isinstance(sexagesimal_digits, list)
        and len(sexagesimal_digits) == 6
        and all(is_strict_int(d) for d in sexagesimal_digits)
        and sexagesimal_digits == [1, 2, 49, 43, 11, 14],
        "KASHI_SEXAGESIMAL_MISMATCH",
        f"Unexpected digits {sexagesimal_digits}",
    )
    require_ok(type(km_kashi_factor) is Fraction and km_kashi_factor == Fraction(391, 625), "ISO_FACTOR_MISMATCH", f"Expected 391/625, got {km_kashi_factor}")


def check_kashi_chord_wall_step(d_rad: int, c_chord: int, s_floor: int, b_scale: int, k: int) -> int:
    require_ok(
        is_strict_int(d_rad) and is_strict_int(c_chord) and is_strict_int(s_floor) and is_strict_int(b_scale) and is_strict_int(k),
        "CHORD_WALL_FAIL",
        "Expected strict ints for Theorem 13 chord wall",
    )
    gap = 2 * d_rad - s_floor
    require_ok(
        c_chord * b_scale <= d_rad and 4 * b_scale * b_scale * gap < 2 * d_rad,
        "CHORD_WALL_FAIL",
        f"Theorem 13 chord cancellation invariant failed at k={k}",
    )
    return (4 * b_scale * b_scale).bit_length() - 1


def verify_km_and_kashi(study_spec: dict[str, Any]) -> dict[str, Any]:
    spec = study_spec["birkhoff_km_kashi"]
    eta = parse_q_str(spec["km_eta_q"])
    require_ok(eta == Fraction(3, 8), "SPEC_ETA_MISMATCH", "Expected eta = 3/8")
    b_bound = parse_q_str(spec["kashi_domain_bound_q"])
    kashi_lip = parse_q_str(spec["kashi_lipschitz_q"])
    require_ok(b_bound == Fraction(1, 50) and kashi_lip == Fraction(1, 625), "SPEC_KASHI_MISMATCH", "Unexpected Al-Kashi constants")
    n_iters = spec["kashi_num_iters"]
    require_ok(is_strict_int(n_iters) and n_iters == 4, "SPEC_KASHI_ITERS_MISMATCH", "Expected kashi_num_iters == 4")

    # 1. KM spectral damping on [-1, 1] and [-1, 0]
    lam_samples = [Fraction(k, 8) for k in range(-8, 9)]
    osc_factor = check_km_spectral_damping(eta, lam_samples)

    # 2. Quantized-Loop Error Amplification (K=1 benign vs K=2 breach)
    eps_q = parse_q_str(spec["km_quant_eps_q"])
    margin = parse_q_str(spec["km_quant_margin_q"])
    L_uncanon = parse_q_str(spec["km_uncanon_lip_q"])
    L_canon = parse_q_str(spec["km_canon_lip_q"])
    rho_uncanon, rho_canon, e1, e2_uncanon, e2_canon = check_km_quant_regime(eta, eps_q, margin, L_uncanon, L_canon)

    # Verify trajectory upper bound across k=0..5
    e_cur = Fraction(0, 1)
    geom_acc = Fraction(0, 1)
    rho_pow = Fraction(1, 1)
    for _ in range(6):
        check_km_recurrence_match(e_cur, eta, eps_q, geom_acc)
        e_cur = rho_uncanon * e_cur + eta * eps_q
        geom_acc = geom_acc + rho_pow
        rho_pow = rho_pow * rho_uncanon

    # 3. Al-Kashi 1/625 Contraction over pure-Q int_isqrt sin(3 deg) brackets
    denom = spec["kashi_isqrt_denom"]
    validate_kashi_isqrt_denom(denom)

    def sqrt_frac_bracket(fr: Fraction) -> tuple[Fraction, Fraction]:
        target = q_div(fr.numerator * denom * denom, fr.denominator)
        t_floor = target.numerator // target.denominator
        lo = int_isqrt(t_floor)
        return Fraction(lo, denom), Fraction(lo + 1, denom)

    s2_l, s2_u = sqrt_int_bracket(2, denom)
    s5_l, s5_u = sqrt_int_bracket(5, denom)
    s6_l, s6_u = sqrt_int_bracket(6, denom)
    s10_l, _ = sqrt_frac_bracket(Fraction(10, 1) + Fraction(2, 1) * s5_l)
    _, s10_u = sqrt_frac_bracket(Fraction(10, 1) + Fraction(2, 1) * s5_u)

    sin3_lo = q_div((s5_l - Fraction(1, 1)) * (s6_l + s2_l) - s10_u * (s6_u - s2_l), 16)
    sin3_hi = q_div((s5_u - Fraction(1, 1)) * (s6_u + s2_u) - s10_l * (s6_l - s2_u), 16)
    check_sin3_range(sin3_lo, sin3_hi)

    xl = Fraction(0, 1)
    xu = b_bound
    iter_rows: list[dict[str, Any]] = []
    for k in range(1, n_iters + 1):
        prev_w = xu - xl
        xl_new = kashi_g_eval(sin3_lo, xl, b_bound)
        xu_new = kashi_g_eval(sin3_hi, xu, b_bound)
        # Contraction check on fixed s3 midpoint to isolate g-Lipschitz <= 1/625
        s3_mid = q_div(sin3_lo + sin3_hi, 2)
        g_diff = kashi_g_eval(s3_mid, xu, b_bound) - kashi_g_eval(s3_mid, xl, b_bound)
        check_kashi_step_contract_and_map(xl_new, xu_new, g_diff, prev_w, kashi_lip, b_bound, k)
        xl, xu = xl_new, xu_new
        w = xu - xl
        iter_rows.append({
            "step": k,
            "xl_dec14": fmt_dec_q(xl, 14),
            "xu_dec14": fmt_dec_q(xu, 14),
            "width_dec14": fmt_dec_q(w, 14),
            "g_lipschitz_ratio_q": fmt_q(q_div(g_diff, prev_w)) if prev_w > 0 else "0",
        })

    # Extract sexagesimal digits of 60 * sin(1 deg) guaranteed equal across [xl, xu]
    rem_l = Fraction(60, 1) * xl
    rem_u = Fraction(60, 1) * xu
    sexagesimal_digits: list[int] = []
    for _ in range(6):
        dl = rem_l.numerator // rem_l.denominator
        du = rem_u.numerator // rem_u.denominator
        if dl != du:
            break
        sexagesimal_digits.append(dl)
        rem_l = Fraction(60, 1) * (rem_l - Fraction(dl, 1))
        rem_u = Fraction(60, 1) * (rem_u - Fraction(du, 1))

    # KM_{3/8} damped factor on a 1/625-Lipschitz map
    km_kashi_factor = (Fraction(1, 1) - eta) + eta * kashi_lip
    check_kashi_sexagesimal_and_iso(sexagesimal_digits, km_kashi_factor)

    # Al-Kashi chord cancellation wall computed from Theorem 13 integer (D, c, s, B) model
    chord_wall: list[dict[str, Any]] = []
    for k in (1, 10, 26, 31):
        b_scale = int_pow(2, k)
        d_rad = int_pow(2, 2 * k + 3)
        c_chord = int_pow(2, k + 3)
        s_floor = int_isqrt(4 * d_rad * d_rad - c_chord * c_chord)
        bits_lost = check_kashi_chord_wall_step(d_rad, c_chord, s_floor, b_scale, k)
        chord_wall.append({
            "k": k,
            "bits_lost": bits_lost,
            "gt_53": bits_lost > 53,
            "ge_64": bits_lost >= 64,
        })

    return {
        "km_eta_q": fmt_q(eta),
        "km_oscillatory_lambda_minus1_q": fmt_q(osc_factor),
        "km_quant_eps_q": fmt_q(eps_q),
        "km_margin_q": fmt_q(margin),
        "km_k1_err_q": fmt_q(e1),
        "km_k2_uncanon_err_q": fmt_q(e2_uncanon),
        "km_k2_canon_err_q": fmt_q(e2_canon),
        "km_rho_uncanon_q": fmt_q(rho_uncanon),
        "km_rho_canon_q": fmt_q(rho_canon),
        "kashi_lipschitz_q": fmt_q(kashi_lip),
        "kashi_km38_isomorphism_factor_q": fmt_q(km_kashi_factor),
        "kashi_sin1_sexagesimal_r60": sexagesimal_digits,
        "kashi_iterations": iter_rows,
        "kashi_chord_wall": chord_wall,
    }


# ---------------------------------------------------------------------------
# Part 3: Pure-Integer IEEE-754 BF16 Engine + OS2-Xe CRT + GF(2^61-1) Freivalds
# ---------------------------------------------------------------------------

def fraction_to_bf16(q: Fraction) -> int:
    """Exact pure-integer IEEE-754 BF16 (1-8-7, RNE) without Python floats."""
    if q == Fraction(0, 1):
        return 0
    sign = 1 if q < Fraction(0, 1) else 0
    num = -q.numerator if sign else q.numerator
    den = q.denominator
    # Find floor(log2(num / den))
    diff_bits = num.bit_length() - den.bit_length()
    if diff_bits >= 0:
        e = diff_bits if num >= (den << diff_bits) else diff_bits - 1
    else:
        e = diff_bits if (num << (-diff_bits)) >= den else diff_bits - 1

    if e > 127:
        return (sign << 15) | (255 << 7)  # +/- inf
    if e < -133:
        # Check half-way to smallest subnormal 2^-133
        if e == -134 and (num << 134) > den:
            return (sign << 15) | 1
        return sign << 15

    if e >= -126:
        # Normal: scale to 7 mantissa bits -> 2^(7 - e)
        shift = 7 - e
        if shift >= 0:
            scaled_num = num << shift
            scaled_den = den
        else:
            scaled_num = num
            scaled_den = den << (-shift)
        q_int, rem = divmod(scaled_num, scaled_den)
        twice_rem = rem << 1
        if twice_rem > scaled_den or (twice_rem == scaled_den and (q_int & 1) == 1):
            q_int += 1
        if q_int >= 256:
            q_int >>= 1
            e += 1
        if e > 127:
            return (sign << 15) | (255 << 7)
        exp_field = e + 127
        mant = q_int - 128
        return (sign << 15) | (exp_field << 7) | mant
    else:
        # Subnormal: scale by 2^133
        scaled_num = num << 133
        q_int, rem = divmod(scaled_num, den)
        twice_rem = rem << 1
        if twice_rem > den or (twice_rem == den and (q_int & 1) == 1):
            q_int += 1
        if q_int >= 128:
            return (sign << 15) | (1 << 7)
        return (sign << 15) | q_int


def bf16_to_fraction(bits: int) -> tuple[bool, Fraction]:
    sign = (bits >> 15) & 1
    exp_f = (bits >> 7) & 0xFF
    mant = bits & 0x7F
    if exp_f == 255:
        return True, Fraction(0, 1)
    if exp_f == 0:
        val = Fraction(mant, int_pow(2, 133))
    else:
        e = exp_f - 127
        sig = 128 + mant
        shift = e - 7
        if shift >= 0:
            val = Fraction(sig << shift, 1)
        else:
            val = Fraction(sig, 1 << (-shift))
    return False, (-val if sign else val)


def bf16_add(a_bits: int, b_bits: int) -> int:
    sa, va = bf16_to_fraction(a_bits)
    sb, vb = bf16_to_fraction(b_bits)
    if sa or sb:
        return 0x7FC0  # qNaN sentinel
    return fraction_to_bf16(va + vb)


def bf16_mul(a_bits: int, b_bits: int) -> int:
    sa, va = bf16_to_bf16_safe(a_bits)
    sb, vb = bf16_to_bf16_safe(b_bits)
    if sa or sb:
        return 0x7FC0
    return fraction_to_bf16(va * vb)


def bf16_to_bf16_safe(bits: int) -> tuple[bool, Fraction]:
    return bf16_to_fraction(bits)


def bf16_dot(row_bits: Sequence[int], col_bits: Sequence[int]) -> int:
    acc = 0
    for a, b in zip(row_bits, col_bits):
        acc = bf16_add(acc, bf16_mul(a, b))
    return acc


def bf16_matvec(M_bits: Sequence[Sequence[int]], v_bits: Sequence[int]) -> list[int]:
    return [bf16_dot(row, v_bits) for row in M_bits]


def int_list_product(vals: Sequence[int]) -> int:
    acc = 1
    for v in vals:
        require_ok(is_strict_int(v) and v > 0, "BAD_INT_PROD_ITEM", f"Expected positive strict int, got {v!r}")
        acc *= v
    return acc


def crt_build_params(moduli: Sequence[int]) -> tuple[int, list[int]]:
    """Verify pairwise coprimality & compute CRT weights e_i = M_i * (M_i^-1 mod m_i)."""
    n = len(moduli)
    require_ok(n >= 2, "CRT_TOO_FEW_MODULI", "Need >= 2 moduli")
    total_m = 1
    for mi in moduli:
        require_ok(is_strict_int(mi) and mi > 1, "CRT_BAD_MOD", f"Bad modulus {mi}")
        total_m *= mi
    weights: list[int] = []
    for mi in moduli:
        m_other = total_m // mi
        inv = int_mod_inv(m_other, mi)
        weights.append(m_other * inv)
    return total_m, weights


def crt_reconstruct(residues: Sequence[int], moduli: Sequence[int], total_m: int, weights: Sequence[int]) -> int:
    acc = 0
    for r, m, w in zip(residues, moduli, weights):
        require_ok(is_strict_int(r) and 0 <= r < m, "CRT_RESIDUE_OOB", f"Residue {r} not in [0, {m})")
        acc += r * w
    return acc % total_m


def crt_signed_decode(unsigned_val: int, total_m: int) -> int:
    require_ok(is_strict_int(unsigned_val) and is_strict_int(total_m) and total_m > 1, "BAD_SIGNED_DECODE", "Expected strict ints")
    require_ok(0 <= unsigned_val < total_m, "CRT_RESIDUE_OOB", f"Unsigned value {unsigned_val} not in [0, {total_m})")
    half = total_m // 2
    return unsigned_val if unsigned_val <= half else unsigned_val - total_m


def matmul_mod(A: list[list[int]], B: list[list[int]], mod_m: int) -> list[list[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0])
    A_mod = [[v % mod_m for v in row] for row in A]
    B_mod = [[v % mod_m for v in row] for row in B]
    return [
        [sum(A_mod[i][t] * B_mod[t][j] for t in range(k)) % mod_m for j in range(n)]
        for i in range(m)
    ]


def freivalds_2round_check(
    A: Sequence[Sequence[int]],
    B: Sequence[Sequence[int]],
    C: Sequence[Sequence[int]],
    prime_p: int,
    rng: random.Random,
) -> bool:
    """2-round exact GF(2^61 - 1) Freivalds check; returns True iff both rounds pass."""
    m = len(A)
    k = len(B)
    n = len(C[0])
    for _ in range(2):
        r = [rng.randrange(1, prime_p) for _ in range(n)]
        Br = [sum((B[t][j] % prime_p) * r[j] for j in range(n)) % prime_p for t in range(k)]
        ABr = [sum((A[i][t] % prime_p) * Br[t] for t in range(k)) % prime_p for i in range(m)]
        Cr = [sum((C[i][j] % prime_p) * r[j] for j in range(n)) % prime_p for i in range(m)]
        if ABr != Cr:
            return False
    return True


def rrns_check_matrix(
    res_channels: Sequence[Sequence[Sequence[int]]],
    mod3: Sequence[int],
    m3_prod: int,
    w3: Sequence[int],
    red_mod: int,
    signed: bool = True,
) -> bool:
    """Check RRNS single-channel integrity on signed [-(M3//2), M3//2] or unsigned [0, M3)."""
    require_ok(type(signed) is bool, "BAD_RRNS_MODE", "signed flag must be bool")
    require_ok(is_strict_int(m3_prod) and m3_prod > 1 and is_strict_int(red_mod) and red_mod > 1, "BAD_RRNS_MOD", "Invalid RRNS moduli")
    m_rows = len(res_channels[0])
    n_cols = len(res_channels[0][0])
    for i in range(m_rows):
        for j in range(n_cols):
            val_u = crt_reconstruct(
                [res_channels[0][i][j], res_channels[1][i][j], res_channels[2][i][j]],
                mod3,
                m3_prod,
                w3,
            )
            r4 = res_channels[3][i][j]
            require_ok(is_strict_int(r4) and 0 <= r4 < red_mod, "CRT_RESIDUE_OOB", f"Redundant residue {r4} not in [0, {red_mod})")
            val = crt_signed_decode(val_u, m3_prod) if signed else val_u
            if (val % red_mod) != r4:
                return False
    return True


def validate_crt_spec(
    mod3: list[int],
    mod4: list[int],
    alt3: list[int],
    prime_p: int,
    mersenne_exp: int,
    dim: int,
    n_trials: int,
    n_faults: int,
    n_ulp: int,
) -> None:
    require_ok(
        all(is_strict_int(m) for m in mod3 + mod4 + alt3)
        and mod3 == [251, 253, 255]
        and mod4 == [251, 253, 255, 256]
        and alt3 == [127, 128, 255],
        "SPEC_MOD_MISMATCH",
        "Unexpected moduli",
    )
    require_ok(
        is_strict_int(mersenne_exp)
        and mersenne_exp == 61
        and is_strict_int(prime_p)
        and prime_p == int_pow(2, mersenne_exp) - 1,
        "SPEC_PRIME_MISMATCH",
        "Expected 2^61-1",
    )
    require_ok(
        is_strict_int(dim) and is_strict_int(n_trials) and dim == 64 and n_trials == 8,
        "SPEC_GEMM_MISMATCH",
        "Expected 64x64 x 8 trials",
    )
    require_ok(
        is_strict_int(n_faults) and is_strict_int(n_ulp) and n_faults == 1200 and n_ulp == 200,
        "SPEC_FAULT_MISMATCH",
        "Expected 1200 + 200 fault counts",
    )


def check_crt_products(
    m3_prod: int,
    m4_prod: int,
    alt_prod: int,
    exp_m3: int,
    exp_m4: int,
    exp_alt: int,
) -> None:
    require_ok(is_strict_int(m3_prod) and m3_prod == exp_m3, "CRT_M3_BOUND", "Unexpected M3 product")
    require_ok(is_strict_int(m4_prod) and m4_prod == exp_m4, "CRT_M4_BOUND", "Unexpected M4 product")
    require_ok(is_strict_int(alt_prod) and alt_prod == exp_alt, "CRT_ALT_BOUND", "Unexpected alt product")


def check_crt_gemm_and_vpmaddubsw(
    m3_mismatches: int,
    m4_mismatches: int,
    alt_mismatches: int,
    vpm_exact: int,
    vpm_clamped: int,
) -> None:
    require_ok(
        all(is_strict_int(v) for v in (m3_mismatches, m4_mismatches, alt_mismatches, vpm_exact, vpm_clamped))
        and m3_mismatches == 0
        and m4_mismatches == 0
        and alt_mismatches == 0,
        "CRT_RECON_MISMATCH",
        "Non-zero 64x64 CRT mismatch",
    )
    require_ok(vpm_exact == -65280, "VPMADDUBSW_CHECK_FAIL", "Unexpected VPMADDUBSW exact value")
    require_ok(vpm_exact < vpm_clamped, "VPMADDUBSW_CLAMP_FAIL", "Expected exact < clamped")


def check_clean_abft_baselines(
    rrns_signed_ok: bool,
    rrns_unsigned_ok: bool,
    freiv_ok: bool,
    bf16_clean_fp_cal: int,
) -> None:
    require_ok(type(rrns_signed_ok) is bool and rrns_signed_ok, "RRNS_CLEAN_FP", "Clean signed RRNS failed")
    require_ok(type(rrns_unsigned_ok) is bool and rrns_unsigned_ok, "RRNS_UNSIGNED_CLEAN_FP", "Clean unsigned RRNS failed")
    require_ok(type(freiv_ok) is bool and freiv_ok, "FREIVALDS_CLEAN_FP", "Clean Freivalds failed")
    require_ok(is_strict_int(bf16_clean_fp_cal) and bf16_clean_fp_cal == 0, "BF16_CLEAN_FP", "Calibrated BF16 ABFT had clean false positives")


def check_fault_gate_summary(
    ulp_found: int,
    crt_freivalds_random_caught: int,
    ulp_masked_crt_freivalds_caught: int,
    bf16_random_caught_cal: int,
    ulp_masked_bf16_identical_checksum: int,
    ulp_masked_bf16_caught_cal: int,
    n_faults: int,
    n_ulp: int,
) -> None:
    require_ok(
        all(is_strict_int(v) for v in (
            ulp_found,
            crt_freivalds_random_caught,
            ulp_masked_crt_freivalds_caught,
            bf16_random_caught_cal,
            ulp_masked_bf16_identical_checksum,
            ulp_masked_bf16_caught_cal,
            n_faults,
            n_ulp,
        )),
        "BAD_FAULT_COUNTS",
        "Expected strict ints in fault gate summary",
    )
    require_ok(ulp_found == n_ulp, "ULP_SEARCH_SHORT", f"Only found {ulp_found} ULP-masked cases")
    require_ok(crt_freivalds_random_caught == n_faults, "CRT_RANDOM_MISS", "CRT+Freivalds missed random fault")
    require_ok(ulp_masked_crt_freivalds_caught == n_ulp, "CRT_ULP_MISS", "CRT+Freivalds missed ULP fault")
    require_ok(bf16_random_caught_cal < n_faults, "BF16_NO_RANDOM_MISS", "Expected BF16 calibrated ABFT < 100% catch")
    require_ok(ulp_masked_bf16_identical_checksum == n_ulp, "BF16_ULP_NOT_MASKED", "Expected 100% BF16 ULP checksum collision")
    require_ok(ulp_masked_bf16_caught_cal == 0, "BF16_ULP_UNEXPECTED_CATCH", "Expected 0 calibrated BF16 catches on ULP collisions")


def verify_os2_crt_and_bf16_abft(study_spec: dict[str, Any]) -> dict[str, Any]:
    spec = study_spec["crt_and_abft"]
    mod3 = list(spec["os2_moduli_3"])
    mod4 = list(spec["os2_moduli_4"])
    alt3 = list(spec["alt_moduli_3"])
    prime_p = spec["freivalds_prime"]
    mersenne_exp = spec["freivalds_mersenne_exp"]
    dim = spec["gemm_dim"]
    n_trials = spec["n_gemm_trials"]
    n_faults = spec["n_fault_injections"]
    n_ulp = spec["n_ulp_masked_attacks"]
    validate_crt_spec(mod3, mod4, alt3, prime_p, mersenne_exp, dim, n_trials, n_faults, n_ulp)
    tau_uncal = parse_q_str(spec["abft_uncalibrated_threshold_q"])

    m3_prod, w3 = crt_build_params(mod3)
    m4_prod, w4 = crt_build_params(mod4)
    alt_prod, w_alt = crt_build_params(alt3)
    check_crt_products(
        m3_prod,
        m4_prod,
        alt_prod,
        int_list_product(mod3),
        int_list_product(mod4),
        int_list_product(alt3),
    )

    # 1. Exact 64x64 INT8 GEMM CRT reconstruction across 8 seeded trials (32,768 entries)
    rng = random.Random(spec["seed_base"] + 10)
    m3_mismatches = 0
    m4_mismatches = 0
    alt_mismatches = 0
    total_entries = n_trials * dim * dim
    m3_half = m3_prod // 2

    for _ in range(n_trials):
        A = [[rng.randint(-128, 127) for _ in range(dim)] for _ in range(dim)]
        B = [[rng.randint(-128, 127) for _ in range(dim)] for _ in range(dim)]
        C_exact = [[sum(A[i][t] * B[t][j] for t in range(dim)) for j in range(dim)] for i in range(dim)]

        ch_m3 = [matmul_mod(A, B, m) for m in mod3]
        ch_m4 = ch_m3 + [matmul_mod(A, B, mod4[3])]
        ch_alt = [matmul_mod(A, B, m) for m in alt3]

        for i in range(dim):
            for j in range(dim):
                exact_v = C_exact[i][j]
                if not (-m3_half <= exact_v <= m3_half):
                    m3_mismatches += 1
                u3 = crt_reconstruct([ch_m3[0][i][j], ch_m3[1][i][j], ch_m3[2][i][j]], mod3, m3_prod, w3)
                if crt_signed_decode(u3, m3_prod) != exact_v:
                    m3_mismatches += 1
                u4 = crt_reconstruct([ch_m4[0][i][j], ch_m4[1][i][j], ch_m4[2][i][j], ch_m4[3][i][j]], mod4, m4_prod, w4)
                if crt_signed_decode(u4, m4_prod) != exact_v:
                    m4_mismatches += 1
                ua = crt_reconstruct([ch_alt[0][i][j], ch_alt[1][i][j], ch_alt[2][i][j]], alt3, alt_prod, w_alt)
                if crt_signed_decode(ua, alt_prod) != exact_v:
                    alt_mismatches += 1

    # VPMADDUBSW saturation counterexample
    vpm_exact = (-128) * 255 + (-128) * 255
    vpm_clamped = -32768
    check_crt_gemm_and_vpmaddubsw(m3_mismatches, m4_mismatches, alt_mismatches, vpm_exact, vpm_clamped)

    # 2. BF16 ABFT vs RRNS+Freivalds fault detection on 16x16 INT8/BF16 GEMM (1,200 faults + 200 ULP-masked)
    d16 = 16
    rng_f = random.Random(spec["seed_base"] + 99)

    # Construct baseline 16x16 matrices with realistic multi-scale dynamic range
    A16 = [[rng_f.randint(-128, 127) for _ in range(d16)] for _ in range(d16)]
    B16 = [[rng_f.randint(-128, 127) for _ in range(d16)] for _ in range(d16)]
    # Amplify col 0 of B16 so row sums of C have realistic high-dynamic-range BF16 anchor
    for t in range(d16):
        B16[t][0] = 127 if (t & 1) == 0 else 100
    C16_exact = [[sum(A16[i][t] * B16[t][j] for t in range(d16)) for j in range(d16)] for i in range(d16)]

    A16_bf16 = [[fraction_to_bf16(Fraction(v, 1)) for v in row] for row in A16]
    B16_bf16 = [[fraction_to_bf16(Fraction(v, 1)) for v in row] for row in B16]
    C16_bf16 = [
        [bf16_dot(A16_bf16[i], [B16_bf16[t][j] for t in range(d16)]) for j in range(d16)]
        for i in range(d16)
    ]
    e16_bf16 = [fraction_to_bf16(Fraction(1, 1))] * d16
    Be16_bf16 = bf16_matvec(B16_bf16, e16_bf16)
    ABe16_bf16 = bf16_matvec(A16_bf16, Be16_bf16)
    Ce16_clean = bf16_matvec(C16_bf16, e16_bf16)

    # Calibrate BF16 clean noise floor so clean GEMM produces 0/16 (0%) false alarms under tau_calibrated
    max_clean_rel = Fraction(0, 1)
    bf16_clean_fp_uncal = 0
    for i in range(d16):
        _, lhs_v = bf16_to_fraction(ABe16_bf16[i])
        _, rhs_v = bf16_to_fraction(Ce16_clean[i])
        denom_v = max(q_abs(lhs_v), q_abs(rhs_v), Fraction(1, 1))
        rel = q_div(q_abs(lhs_v - rhs_v), denom_v)
        if rel > max_clean_rel:
            max_clean_rel = rel
        if rel > tau_uncal:
            bf16_clean_fp_uncal += 1
    tau_calibrated = max(tau_uncal, max_clean_rel)

    bf16_clean_fp_cal = 0
    for i in range(d16):
        _, lhs_v = bf16_to_fraction(ABe16_bf16[i])
        _, rhs_v = bf16_to_fraction(Ce16_clean[i])
        denom_v = max(q_abs(lhs_v), q_abs(rhs_v), Fraction(1, 1))
        if q_div(q_abs(lhs_v - rhs_v), denom_v) > tau_calibrated:
            bf16_clean_fp_cal += 1

    ch16_base = [matmul_mod(A16, B16, m) for m in mod4]
    unsigned_samples = [[0, 10000000, m3_prod - 1]]
    ch_unsigned = [[[v % m for v in row] for row in unsigned_samples] for m in mod4]
    check_clean_abft_baselines(
        rrns_check_matrix(ch16_base, mod3, m3_prod, w3, mod4[3], signed=True),
        rrns_check_matrix(ch_unsigned, mod3, m3_prod, w3, mod4[3], signed=False),
        freivalds_2round_check(A16, B16, C16_exact, prime_p, rng_f),
        bf16_clean_fp_cal,
    )

    bf16_random_caught_cal = 0
    bf16_random_exact_sum_miss = 0
    crt_freivalds_random_caught = 0

    for idx in range(n_faults):
        ri = rng_f.randrange(d16)
        rj = rng_f.randrange(1, d16)  # any non-anchor entry or all entries
        if idx % 4 == 0:
            rj = 0
        is_single = idx < (n_faults // 2)

        # Inject fault on BF16 C16
        C_bf_fault = [list(row) for row in C16_bf16]
        if is_single:
            bit = rng_f.randrange(15)  # bits 0..14 (mantissa + exponent)
            C_bf_fault[ri][rj] ^= (1 << bit)
        else:
            mask = rng_f.randrange(1, 128)  # burst in mantissa/low-exp bits
            C_bf_fault[ri][rj] ^= mask
        Ce_fault = bf16_matvec(C_bf_fault, e16_bf16)

        caught_cal = False
        for i in range(d16):
            s_l, lhs_v = bf16_to_fraction(ABe16_bf16[i])
            s_r, rhs_v = bf16_to_fraction(Ce_fault[i])
            if s_l or s_r:
                caught_cal = True
                break
            denom_v = max(q_abs(lhs_v), q_abs(rhs_v), Fraction(1, 1))
            rel = q_div(q_abs(lhs_v - rhs_v), denom_v)
            if rel > tau_calibrated:
                caught_cal = True
        if Ce_fault == Ce16_clean:
            bf16_random_exact_sum_miss += 1
        if caught_cal:
            bf16_random_caught_cal += 1

        # Inject matching fault on OS2-Xe RRNS + Freivalds lane
        ch_fault = [[list(r) for r in mat] for mat in ch16_base]
        C_fault = [list(row) for row in C16_exact]
        if idx % 2 == 0:
            # Single-channel RNS corruption (moduli 0..3)
            ch_idx = rng_f.randrange(4)
            delta_m = rng_f.randrange(1, mod4[ch_idx])
            ch_fault[ch_idx][ri][rj] = (ch_fault[ch_idx][ri][rj] + delta_m) % mod4[ch_idx]
            rrns_ok = rrns_check_matrix(ch_fault, mod3, m3_prod, w3, mod4[3], signed=True)
            u4 = crt_reconstruct([ch_fault[c][ri][rj] for c in range(4)], mod4, m4_prod, w4)
            C_fault[ri][rj] = crt_signed_decode(u4, m4_prod)
            freiv_ok = freivalds_2round_check(A16, B16, C_fault, prime_p, rng_f)
            if (not rrns_ok) or (not freiv_ok):
                crt_freivalds_random_caught += 1
        else:
            # Multi-channel / arithmetic bit-flip or burst corruption on output word
            bit_val = 1 << rng_f.randrange(16)
            C_fault[ri][rj] ^= bit_val if is_single else (rng_f.randrange(1, 255))
            if C_fault[ri][rj] == C16_exact[ri][rj]:
                C_fault[ri][rj] += 1
            for c in range(4):
                ch_fault[c][ri][rj] = C_fault[ri][rj] % mod4[c]
            rrns_word_ok = rrns_check_matrix(ch_fault, mod3, m3_prod, w3, mod4[3], signed=True)
            freiv_ok = freivalds_2round_check(A16, B16, C_fault, prime_p, rng_f)
            if (not rrns_word_ok) or (not freiv_ok):
                crt_freivalds_random_caught += 1

    # Targeted ULP-masked BF16 attacks (where BF16 row sum absorbs the bit flip identically)
    ulp_masked_bf16_caught_cal = 0
    ulp_masked_bf16_identical_checksum = 0
    ulp_masked_crt_freivalds_caught = 0
    ulp_found = 0
    ulp_trials = 0
    while ulp_found < n_ulp and ulp_trials < 4000:
        ulp_trials += 1
        ri = rng_f.randrange(d16)
        rj = rng_f.randrange(1, d16)
        bit = rng_f.randrange(7)  # mantissa bit flip
        C_bf_fault = [list(row) for row in C16_bf16]
        orig_bits = C_bf_fault[ri][rj]
        new_bits = orig_bits ^ (1 << bit)
        if new_bits == orig_bits:
            continue
        C_bf_fault[ri][rj] = new_bits
        Ce_fault = bf16_matvec(C_bf_fault, e16_bf16)
        if Ce_fault == Ce16_clean:
            ulp_found += 1
            ulp_masked_bf16_identical_checksum += 1
            caught_c = False
            for i in range(d16):
                _, lhs_v = bf16_to_fraction(ABe16_bf16[i])
                _, rhs_v = bf16_to_fraction(Ce_fault[i])
                denom_v = max(q_abs(lhs_v), q_abs(rhs_v), Fraction(1, 1))
                rel = q_div(q_abs(lhs_v - rhs_v), denom_v)
                if rel > tau_calibrated:
                    caught_c = True
            if caught_c:
                ulp_masked_bf16_caught_cal += 1

            # Same magnitude perturbation in exact INT8 CRT + Freivalds (rounded nearest nonzero int)
            _, v_old = bf16_to_fraction(orig_bits)
            _, v_new = bf16_to_fraction(new_bits)
            diff_q = v_new - v_old
            if diff_q >= Fraction(0, 1):
                delta_int = (2 * diff_q.numerator + diff_q.denominator) // (2 * diff_q.denominator)
            else:
                delta_int = -((2 * (-diff_q.numerator) + diff_q.denominator) // (2 * diff_q.denominator))
            if delta_int == 0:
                delta_int = 1
            C_int_fault = [list(row) for row in C16_exact]
            C_int_fault[ri][rj] += delta_int
            if not freivalds_2round_check(A16, B16, C_int_fault, prime_p, rng_f):
                ulp_masked_crt_freivalds_caught += 1

    check_fault_gate_summary(
        ulp_found,
        crt_freivalds_random_caught,
        ulp_masked_crt_freivalds_caught,
        bf16_random_caught_cal,
        ulp_masked_bf16_identical_checksum,
        ulp_masked_bf16_caught_cal,
        n_faults,
        n_ulp,
    )

    return {
        "os2_m3_product": m3_prod,
        "os2_m4_product": m4_prod,
        "alt_m3_product": alt_prod,
        "gemm_64x64_entries_checked": total_entries,
        "gemm_64x64_m3_mismatches": m3_mismatches,
        "gemm_64x64_m4_mismatches": m4_mismatches,
        "gemm_64x64_alt_mismatches": alt_mismatches,
        "vpmaddubsw_worst_exact": vpm_exact,
        "vpmaddubsw_worst_clamped": vpm_clamped,
        "bf16_clean_rows_total": d16,
        "bf16_clean_fp_calibrated": bf16_clean_fp_cal,
        "bf16_uncalibrated_clean_fp_rows": bf16_clean_fp_uncal,
        "bf16_clean_max_rel_q": fmt_q(max_clean_rel),
        "abft_tau_uncalibrated_q": fmt_q(tau_uncal),
        "abft_tau_calibrated_q": fmt_q(tau_calibrated),
        "random_faults_total": n_faults,
        "bf16_abft_random_caught_calibrated": bf16_random_caught_cal,
        "bf16_abft_random_catch_q": fmt_q(q_div(bf16_random_caught_cal, n_faults)),
        "bf16_random_exact_checksum_masked": bf16_random_exact_sum_miss,
        "crt_freivalds_random_caught": crt_freivalds_random_caught,
        "crt_freivalds_random_catch_q": fmt_q(q_div(crt_freivalds_random_caught, n_faults)),
        "ulp_masked_attacks_total": n_ulp,
        "ulp_masked_bf16_identical_checksum": ulp_masked_bf16_identical_checksum,
        "ulp_masked_bf16_caught_calibrated": ulp_masked_bf16_caught_cal,
        "ulp_masked_crt_freivalds_caught": ulp_masked_crt_freivalds_caught,
    }


# ---------------------------------------------------------------------------
# Part 4: Pure-Init Lean 4.36.0 Static + Live Verification & Cross-Binding
# ---------------------------------------------------------------------------

def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _match_lean_char_literal_end(src: str, i: int, n: int) -> int | None:
    if i > 0 and _is_lean_ident_char(src[i - 1]):
        return None
    if i + 2 < n and src[i + 1] not in ("\\", "'", "\n") and src[i + 2] == "'":
        return i + 3
    if i + 3 < n and src[i + 1] == "\\" and src[i + 2] != "\n" and src[i + 3] == "'":
        return i + 4
    if i + 5 < n and src[i + 1] == "\\" and src[i + 2] == "x" and src[i + 5] == "'":
        return i + 6
    if i + 7 < n and src[i + 1] == "\\" and src[i + 2] == "u" and src[i + 7] == "'":
        return i + 8
    return None


def _match_lean_raw_string_start(src: str, i: int, n: int) -> tuple[int, int] | None:
    if src[i] != "r":
        return None
    if i > 0 and _is_lean_ident_char(src[i - 1]):
        return None
    j = i + 1
    hashes = 0
    while j < n and src[j] == "#":
        hashes += 1
        j += 1
    if j < n and src[j] == '"':
        return j + 1, hashes
    return None


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean comments, strings, raw strings, and char literals preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False
    raw_hashes = -1
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif raw_hashes >= 0:
            if ch == '"' and src[i + 1 : i + 1 + raw_hashes] == ("#" * raw_hashes):
                i += 1 + raw_hashes
                raw_hashes = -1
                out.append(" ")
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "'":
                char_end = _match_lean_char_literal_end(src, i, n)
                if char_end is not None:
                    out.append(" ")
                    i = char_end
                else:
                    out.append(ch)
                    i += 1
            elif ch == "r":
                raw_info = _match_lean_raw_string_start(src, i, n)
                if raw_info is not None:
                    i, raw_hashes = raw_info
                else:
                    out.append(ch)
                    i += 1
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _parse_int_list(raw: str) -> list[int]:
    return [int(tok.strip()) for tok in raw.strip().split(",") if tok.strip()]


def parse_lean_constants(src_text: str) -> dict[str, Any]:
    defs_int = (
        "cmhcGammaNum",
        "cmhcGammaDen",
        "cmhcDim",
        "kmEtaNum",
        "kmEtaDen",
        "kashiDomainDen",
        "kashiLipDen",
        "m3Product",
        "m4Product",
        "altProduct",
        "freivaldsPrime",
        "gemmDim",
        "int8DotBound64",
    )
    out: dict[str, Any] = {}
    for name in defs_int:
        m = re.search(rf"def\s+{name}\s*:\s*Nat\s*:=\s*([0-9]+)", src_text)
        require_ok(m is not None, "LEAN_PARSE_CONST", f"Failed to parse {name} from Lean source")
        out[name] = int(m.group(1))
    for name in ("os2Moduli3", "os2Moduli4", "altModuli3"):
        m = re.search(rf"def\s+{name}\s*:\s*List\s+Nat\s*:=\s*\[([^\]]+)\]", src_text)
        require_ok(m is not None, "LEAN_PARSE_LIST", f"Failed to parse {name} from Lean source")
        out[name] = _parse_int_list(m.group(1))
    return out


def cross_bind_lean_constants(parsed: dict[str, Any], study_spec: dict[str, Any]) -> None:
    bkk = study_spec["birkhoff_km_kashi"]
    crt = study_spec["crt_and_abft"]
    gamma = parse_q_str(bkk["cmhc_gamma_q"])
    eta = parse_q_str(bkk["km_eta_q"])
    dom = parse_q_str(bkk["kashi_domain_bound_q"])
    lip = parse_q_str(bkk["kashi_lipschitz_q"])
    exp_m3 = int_list_product(crt["os2_moduli_3"])
    exp_m4 = int_list_product(crt["os2_moduli_4"])
    exp_alt = int_list_product(crt["alt_moduli_3"])
    checks = [
        ("cmhcGammaNum", parsed.get("cmhcGammaNum") == gamma.numerator),
        ("cmhcGammaDen", parsed.get("cmhcGammaDen") == gamma.denominator),
        ("cmhcDim", parsed.get("cmhcDim") == bkk["cmhc_dim"]),
        ("kmEtaNum", parsed.get("kmEtaNum") == eta.numerator),
        ("kmEtaDen", parsed.get("kmEtaDen") == eta.denominator),
        ("kashiDomainDen", parsed.get("kashiDomainDen") == dom.denominator),
        ("kashiLipDen", parsed.get("kashiLipDen") == lip.denominator),
        ("os2Moduli3", parsed.get("os2Moduli3") == crt["os2_moduli_3"]),
        ("os2Moduli4", parsed.get("os2Moduli4") == crt["os2_moduli_4"]),
        ("altModuli3", parsed.get("altModuli3") == crt["alt_moduli_3"]),
        ("m3Product", parsed.get("m3Product") == exp_m3),
        ("m4Product", parsed.get("m4Product") == exp_m4),
        ("altProduct", parsed.get("altProduct") == exp_alt),
        ("freivaldsPrime", parsed.get("freivaldsPrime") == crt["freivalds_prime"]),
        ("gemmDim", parsed.get("gemmDim") == crt["gemm_dim"]),
        ("int8DotBound64", parsed.get("int8DotBound64") == crt["gemm_dim"] * 128 * 128),
    ]
    for label, ok in checks:
        require_ok(ok, "LEAN_CROSS_BIND_MISMATCH", f"Lean constant {label} != spec/Python value")


def validate_lean_axiom_lines(
    text: str,
    expected_names: Sequence[str] = EXPECTED_THEOREM_NAMES,
    module_name: str = "ContractiveBirkhoffAndCRT",
    forbidden_axioms: Sequence[str] = FORBIDDEN_LEAN_AXIOMS,
) -> dict[str, Any]:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    expected_count = len(expected_names)
    require_ok(len(lines) == expected_count, "LEAN_AXIOM_COUNT", f"Expected {expected_count} #print axioms lines, got {len(lines)}")
    zero_ax = 0
    for ln, exp_name in zip(lines, expected_names):
        for bad in forbidden_axioms:
            require_ok(bad not in ln, "LEAN_FORBIDDEN_AXIOM", f"Forbidden axiom {bad} in: {ln}")
        expected_line = f"'{module_name}.{exp_name}' does not depend on any axioms"
        require_ok(ln == expected_line, "LEAN_AXIOM_NAME_MISMATCH", f"Expected `{expected_line}`, got `{ln}`")
        zero_ax += 1
    return {
        "theorems_audited": zero_ax,
        "zero_axiom_theorems": zero_ax,
        "propext_count": 0,
        "quot_sound_count": 0,
        "classical_choice_count": 0,
        "sorry_ax_count": 0,
    }


def check_live_lean_outputs(
    build_rc: int,
    build_err: str,
    lc_rc: int,
    lc_err: str,
    ax_rc: int,
    ax_err: str,
    ax_stdout: str,
    log_text: str,
    expected_names: Sequence[str],
    module_name: str = "ContractiveBirkhoffAndCRT",
    forbidden_axioms: Sequence[str] = FORBIDDEN_LEAN_AXIOMS,
) -> dict[str, int]:
    require_ok(is_strict_int(build_rc) and build_rc == 0, "LAKE_BUILD_FAIL", f"lake build failed: {build_err}")
    require_ok(is_strict_int(lc_rc) and lc_rc == 0, "LEANCHECKER_FAIL", f"leanchecker failed: {lc_err}")
    require_ok(is_strict_int(ax_rc) and ax_rc == 0, "VERIFY_AXIOMS_FAIL", f"VerifyAxioms.lean failed: {ax_err}")
    ax_info = validate_lean_axiom_lines(ax_stdout, expected_names, module_name, forbidden_axioms)
    require_ok(log_text == ax_stdout, "AXIOM_LOG_DRIFT", "Saved axiom_audit.log != live VerifyAxioms.lean output")
    return ax_info


def validate_lakefile_toml(lake_cfg: Any, module_name: str) -> None:
    require_ok(isinstance(lake_cfg, dict), "BAD_LAKEFILE", "lakefile.toml must parse to a TOML table")
    require_ok(lake_cfg.get("name") == module_name, "BAD_LAKEFILE_NAME", "lakefile.toml name != module")
    require_ok("require" not in lake_cfg, "FORBIDDEN_LAKE_REQUIRE", "lakefile.toml must not declare require deps")
    forbidden_opts = ("leanOptions", "moreLeanArgs", "weakLeanArgs", "moreGlobalServerArgs", "moreLeancArgs", "moreLinkArgs")
    for opt in forbidden_opts:
        require_ok(opt not in lake_cfg, "BAD_LAKEFILE_OPT", f"Disallowed lakefile option {opt}")
    for section in ("lean_lib", "lean_exe"):
        entries = lake_cfg.get(section, [])
        require_ok(isinstance(entries, list), "BAD_LAKEFILE", f"Expected list for {section}")
        for entry in entries:
            require_ok(isinstance(entry, dict), "BAD_LAKEFILE", f"Expected table in {section}")
            for opt in forbidden_opts:
                require_ok(opt not in entry, "BAD_LAKEFILE_OPT", f"Disallowed lakefile option {opt} in {section}")


def verify_lean_artifacts(study_dir: Path, study_spec: dict[str, Any], run_live_lean: bool = True) -> dict[str, Any]:
    lean_spec = study_spec["lean_spec"]
    module_name = lean_spec["module"]
    verify_mod = lean_spec["verify_module"]
    toolchain_path = study_dir.joinpath("lean-toolchain")
    manifest_path = study_dir.joinpath("lake-manifest.json")
    lakefile_path = study_dir.joinpath("lakefile.toml")
    src_path = study_dir.joinpath(f"{module_name}.lean")
    audit_path = study_dir.joinpath(f"{verify_mod}.lean")
    log_path = study_dir.joinpath("axiom_audit.log")
    for p in (toolchain_path, manifest_path, lakefile_path, src_path, audit_path, log_path):
        require_ok(p.is_file(), "MISSING_LEAN_FILE", f"Missing {p.name}")

    toolchain = toolchain_path.read_text(encoding="utf-8").strip()
    require_ok(toolchain == lean_spec["toolchain"], "BAD_LEAN_TOOLCHAIN", f"Unexpected toolchain {toolchain}")
    manifest = loads_strict_json(manifest_path.read_text(encoding="utf-8"))
    require_ok(isinstance(manifest, dict), "BAD_LAKE_MANIFEST", "lake-manifest.json must be a JSON object")
    require_ok(manifest.get("packages") == lean_spec["allow_packages"], "NONEMPTY_LAKE_PACKAGES", "Expected empty packages [] in lake-manifest.json")
    validate_lakefile_toml(tomllib.loads(lakefile_path.read_text(encoding="utf-8")), module_name)

    src_text = src_path.read_text(encoding="utf-8")
    audit_text = audit_path.read_text(encoding="utf-8")
    cleaned_src = strip_lean_comments_and_strings(src_text)
    cleaned_audit = strip_lean_comments_and_strings(audit_text)

    pub_thms = re.findall(r"(?m)^theorem[ \t]+([A-Za-z0-9_.']+)", cleaned_src)
    audited_thms = re.findall(rf"(?m)^#print[ \t]+axioms[ \t]+{re.escape(module_name)}\.([A-Za-z0-9_.']+)", cleaned_audit)
    require_ok(pub_thms == list(EXPECTED_THEOREM_NAMES), "PUB_THM_ORDER_MISMATCH", f"Public theorems != expected {EXPECTED_LEAN_THEOREMS}")
    require_ok(audited_thms == list(EXPECTED_THEOREM_NAMES), "AUDIT_THM_ORDER_MISMATCH", "VerifyAxioms.lean != expected theorems")

    cleaned_all = cleaned_src + "\n" + cleaned_audit
    forbidden_patterns = (
        r"\baxiom\b",
        r"\bopaque\b",
        r"\bunsafe\b",
        r"@\[extern\b",
        r"\bimplemented_by\b",
        r"\bsorry\b",
        r"\badmit\b",
        r"\bsorryAx\b",
        r"\bnative_decide\b",
        r"\bbv_decide\b",
        r"\bset_option\b",
        r"\bdebug\.skipKernelTC\b",
        r"\bdebug\.skipFunTypeCheck\b",
        r"\bClassical\.choice\b",
        r"\bpropext\b",
        r"\bQuot\.sound\b",
        r"\bLean\.ofReduceBool\b",
        r"\bLean\.ofReduceNat\b",
        r"\bLean\.trustCompiler\b",
        r"\bomega\b",
    )
    for pat in forbidden_patterns:
        require_ok(re.search(pat, cleaned_all) is None, "LEAN_FORBIDDEN_KW", f"Forbidden Lean pattern {pat}")

    for m_imp in re.finditer(r"(?m)^\s*(?:public|private|meta)?\s*import\s+([^\s]+)", cleaned_src):
        raise ExactVerificationError("FORBIDDEN_IMPORT", f"{module_name}.lean must be pure-Init (found import {m_imp.group(1)})")
    for m_imp in re.finditer(r"(?m)^\s*(?:public|private|meta)?\s*import\s+([^\s]+)", cleaned_audit):
        mod = m_imp.group(1)
        require_ok(mod == module_name, "FORBIDDEN_IMPORT", f"Non-Init import {mod} in {verify_mod}.lean")

    parsed_consts = parse_lean_constants(cleaned_src)
    cross_bind_lean_constants(parsed_consts, study_spec)

    forbidden_axioms = tuple(dict.fromkeys(list(FORBIDDEN_LEAN_AXIOMS) + list(lean_spec["forbidden_axioms"])))
    log_text = log_path.read_text(encoding="utf-8")
    ax_info = validate_lean_axiom_lines(log_text, EXPECTED_THEOREM_NAMES, module_name, forbidden_axioms)

    if run_live_lean:
        elan_bin = str(Path.home().joinpath(".elan", "bin"))
        env = dict(os.environ)
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
        env["CUDA_VISIBLE_DEVICES"] = ""
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with tempfile.TemporaryDirectory() as td:
            tmp_proj = Path(td).joinpath("leanproj")
            shutil.copytree(study_dir, tmp_proj, ignore=shutil.ignore_patterns(".lake", "*.log", "__pycache__"))
            r_build = subprocess.run(["lake", "build"], cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=180, check=False)
            r_lc = subprocess.run(
                ["lake", "env", "leanchecker", "--fresh", module_name],
                cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=240, check=False,
            )
            r_ax = subprocess.run(
                ["lake", "env", "lean", f"{verify_mod}.lean"],
                cwd=tmp_proj, env=env, capture_output=True, text=True, timeout=180, check=False,
            )
            ax_info = check_live_lean_outputs(
                r_build.returncode,
                r_build.stderr,
                r_lc.returncode,
                r_lc.stderr,
                r_ax.returncode,
                r_ax.stderr,
                r_ax.stdout,
                log_text,
                EXPECTED_THEOREM_NAMES,
                module_name,
                forbidden_axioms,
            )

    lean_mode = "live_lean_verified" if run_live_lean else "static_log_verified"
    axiom_mode = "live_lean_kernel_and_pinned_log" if run_live_lean else "static_log_pinned"
    return {
        "lean_verification_mode": lean_mode,
        "axiom_verification_mode": axiom_mode,
        "lean_toolchain": toolchain,
        "public_theorems": len(pub_thms),
        "lean_cross_binding_verified": True,
        "lean_src_sha256": hashlib.sha256(src_path.read_bytes()).hexdigest(),
        "verify_axioms_sha256": hashlib.sha256(audit_path.read_bytes()).hexdigest(),
        "axiom_audit_log_sha256": hashlib.sha256(log_path.read_bytes()).hexdigest(),
        "axiom_audit": ax_info,
    }


# ---------------------------------------------------------------------------
# Report Rendering & Strict Parity
# ---------------------------------------------------------------------------

def render_report(cert: dict[str, Any], cert_sha256: str) -> str:
    lean = cert["part_a_lean_436"]
    ax = lean["axiom_audit"]
    birk = cert["part_b_cmhc_birkhoff"]
    kmk = cert["part_b_km_and_kashi"]
    crt = cert["part_b_os2_crt_and_abft"]
    neg = cert["negative_controls"]
    ast_h = cert["ast_hygiene"]
    lean_mode = lean["lean_verification_mode"]

    if lean_mode == "live_lean_verified":
        lean_audit_line = (
            f"- **Zero-Axiom Kernel Audit (`{lean_mode}`):** `{ax['zero_axiom_theorems']}/{ax['theorems_audited']}` theorems print "
            f"`does not depend on any axioms` (`Classical.choice={ax['classical_choice_count']}`, `propext={ax['propext_count']}`, "
            f"`Quot.sound={ax['quot_sound_count']}`, `sorryAx={ax['sorry_ax_count']}`), live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`."
        )
    else:
        lean_audit_line = (
            f"- **Static Log Audit (`{lean_mode}`):** `{ax['zero_axiom_theorems']}/{ax['theorems_audited']}` theorems match pinned `axiom_audit.log` "
            f"(`Classical.choice={ax['classical_choice_count']}`, `propext={ax['propext_count']}`, `Quot.sound={ax['quot_sound_count']}`, "
            f"`sorryAx={ax['sorry_ax_count']}`); live `lake build` + `leanchecker --fresh` NOT executed in static mode."
        )

    lines = [
        "# Exact Verification Report: Contractive Birkhoff Polytope (`cmHC`), Krasnosel'skii-Mann `eta=3/8`, Al-Kashi `1/625`, & `OS2-Xe` Coprime INT8 CRT vs BF16 ABFT",
        "",
        f"- **Certificate Schema:** `{cert['schema_version']}`",
        "- **Oracle Class:** `exact` (kernel-checked pure-`Init` Lean `4.36.0` proofs + zero-shared-code pure-$\\mathbb{Z}/\\mathbb{Q}$ Python `int` / `fractions.Fraction`)",
        f"- **Lean Verification Mode:** `{lean_mode}`",
        f"- **Spec SHA-256:** `{cert['spec_sha256']}`",
        f"- **Core Payload SHA-256:** `{cert['core_payload_sha256']}`",
        f"- **Certificate File SHA-256:** `{cert_sha256}` (`payload_sha256 = {cert['payload_sha256']}`)",
        f"- **Verifier Script SHA-256:** `{cert['verifier_script_sha256']}`",
        f"- **Overall Pass:** `{cert['overall_pass']}` (`{sum(1 for ok in cert['kill_gates'].values() if ok)}/{len(cert['kill_gates'])}` kill gates PASS)",
        "",
        "---",
        "",
        "## 1. Pure-`Init` Lean `4.36.0` Theorem Inventory (`20/20` Zero-Axiom `[]`)",
        "",
        f"- **Toolchain & Packages:** `{lean['lean_toolchain']}`, `" + 'packages=[]' + "` (`0` Mathlib, `0` Std, `0` external deps).",
        f"- **Source Files:** `ContractiveBirkhoffAndCRT.lean` (`{lean['lean_src_sha256']}`), `VerifyAxioms.lean` (`{lean['verify_axioms_sha256']}`), `axiom_audit.log` (`{lean['axiom_audit_log_sha256']}`).",
        lean_audit_line,
        "- **Theorem Groups (`20`):**",
        "  1. `cmHC` Birkhoff Mixing (`5`): `birkhoff_linf_nonexpansive`, `birkhoff_l1_conservation_and_nonexpansive`, `cmhc_barycenter_mixture_doubly_stochastic`, `cmhc_zero_mean_subspace_exact_contraction`, `cmhc_multi_step_geometric_decay`.",
        "  2. KM `eta=3/8` & Al-Kashi `1/625` (`8`): `km_contractive_step_bound`, `km_eta_3_8_contraction_spectrum`, `km_quantized_loop_error_amplification`, `kashi_cubic_banach_contraction_pure`, `kashi_sin1_contraction_factor_625_pure`, `kashi_sin1_iterated_625_decay`, `kashi_cmhc_km_unified_isomorphism`, `kashi_cancellation_chord_wall_pure`.",
        "  3. `OS2-Xe` Coprime INT8 CRT & Fault Detection (`7`): `crt2_general_bijection_and_hom`, `os2_crt3_251_253_255_bijection_and_hom`, `os2_crt4_251_253_255_256_bijection_and_hom`, `os2_alt_127_128_255_bijection_and_hom`, `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat`, `os2_rrns_251_253_255_256_fault_detection`, `os2_freivalds_gf2p61_clean_complete`.",
        "",
        "---",
        "",
        "## 2. Zero-Shared-Code Pure-$\\mathbb{Q}$ Verification & `BF16 ABFT` vs `CRT + Freivalds`",
        "",
        f"1. **`cmHC` Birkhoff Polytope & `1^perp` Contraction (`gamma = {birk['cmhc_gamma_q']}`):**",
        f"   - Exact `4x4` Sinkhorn-free convex permutation mixture (`0` `exp` calls): `max_linf_ratio = {birk['max_linf_ratio_q']} <= 1`, exact `1^perp` contraction `= {birk['perp_contraction_factor_q']}`, `gamma^4 = {birk['gamma_pow4_q']}`, `gamma^6 = {birk['gamma_pow6_q']}` (`spectral_decay_6steps_verified = {birk['spectral_decay_6steps_verified']}`).",
        f"   - Unnormalized `Amax = 3000` contrast: 4-step $\\ell_\\infty$ norm blows up to `{birk['non_birkhoff_amax3000_4step_norm']}` vs `<= 1` under `cmHC`.",
        f"2. **Krasnosel'skii-Mann (`eta = {kmk['km_eta_q']}`) & Al-Kashi `1/625` Contraction:**",
        f"   - Anti-dissipative mode `lambda = -1` contracts to `{kmk['km_oscillatory_lambda_minus1_q']}` under `KM_{{3/8}}` (vs `1` undamped).",
        f"   - Quantized-Loop `K=1` vs `K=2`: with `eps_q = {kmk['km_quant_eps_q']}` and `margin = {kmk['km_margin_q']}`, `K=1` error `{kmk['km_k1_err_q']}` stays below margin, whereas un-canonicalized `rho = {kmk['km_rho_uncanon_q']}` amplifies `K=2` error to `{kmk['km_k2_uncanon_err_q']} > {kmk['km_margin_q']}`, while canonicalized `rho = {kmk['km_rho_canon_q']}` holds `K=2` at `{kmk['km_k2_canon_err_q']} < {kmk['km_margin_q']}` (`165/20480 = 33/4096`).",
        f"   - Al-Kashi `1427` (*Risala al-Watar wa-l-Jayb*, `ISMI /text/130763`) `sin 1 deg` (`4` pure-`Q` iterations from `[0, 1/50]`): `L <= {kmk['kashi_lipschitz_q']}`, `KM_{{3/8}}` damped factor `= {kmk['kashi_km38_isomorphism_factor_q']}` (and `791/800` for `KM_{{3/8}}` on `cmHC_{{97/100}}`), exact sexagesimal `60*sin(1 deg)` digits `{kmk['kashi_sin1_sexagesimal_r60']}` (`1; 2, 49, 43, 11, 14`). The iterates and digits are computed in Python only. Lean proves the one-step `1/625` bound on `[0, 1/50]` (`kashi_sin1_contraction_factor_625_pure`), the `625^k` decay for any error sequence meeting that per-step bound, and the `391/625` damped bound for any map of slope at most `1/625` on a scaled integer grid, each with a non-constant witness; Lean does not construct the Al-Kashi iterates.",
        f"3. **`OS2-Xe` INT8 CRT (`64x64` GEMM) & `BF16 ABFT` vs `CRT + Freivalds`:**",
        f"   - Pairwise-coprime CRT reconstruction on `8` seeded `64x64` `INT8` GEMMs (`{crt['gemm_64x64_entries_checked']}` entries): `0` mismatches on `[251,253,255]` (`M3={crt['os2_m3_product']}`), `[251,253,255,256]` (`M4={crt['os2_m4_product']}`), and `[127,128,255]` (`M_alt={crt['alt_m3_product']}`), vs `VPMADDUBSW` `n=2` pairwise overflow `{crt['vpmaddubsw_worst_exact']}` clamped to `{crt['vpmaddubsw_worst_clamped']}`.",
        f"   - **Clean BF16 ABFT Baseline:** `{crt['bf16_clean_fp_calibrated']}/{crt['bf16_clean_rows_total']}` (`0%`) clean false positives under calibrated `tau_calibrated = {crt['abft_tau_calibrated_q']}` (uncalibrated FP32-scale `tau_uncalibrated = {crt['abft_tau_uncalibrated_q']}` triggers `{crt['bf16_uncalibrated_clean_fp_rows']}/{crt['bf16_clean_rows_total']}` clean false alarms and is excluded from fault-catch claims).",
        f"   - **Random `1,200` Fault Injections (`600` single-bit + `600` burst):** Calibrated pure-integer IEEE-754 `BF16 ABFT` catches `{crt['bf16_abft_random_caught_calibrated']}/{crt['random_faults_total']}` (`{crt['bf16_abft_random_catch_q']}`, exact-sum masked `{crt['bf16_random_exact_checksum_masked']}`), whereas **`OS2-Xe` RRNS `{{251,253,255,256}}` + `GF(2^61-1)` Freivalds catches `{crt['crt_freivalds_random_caught']}/{crt['random_faults_total']}` (`100%`)**.",
        f"   - **Targeted `{crt['ulp_masked_attacks_total']}` ULP-Masked Attacks:** `BF16 ABFT` catches `{crt['ulp_masked_bf16_caught_calibrated']}/{crt['ulp_masked_attacks_total']}` (`0%`, `{crt['ulp_masked_bf16_identical_checksum']}/{crt['ulp_masked_attacks_total']}` identical BF16 checksums), whereas **`CRT + Freivalds` catches `{crt['ulp_masked_crt_freivalds_caught']}/{crt['ulp_masked_attacks_total']}` (`100%`)**.",
        "",
        "---",
        "",
        "## 3. Verifier Hardening & Negative Controls",
        "",
        f"- **AST Hygiene:** `float_nodes={ast_h['float_nodes']}`, `div_nodes={ast_h['div_nodes']}`, `pow_nodes={ast_h['pow_nodes']}`, `assert_nodes={ast_h['assert_nodes']}`; enforces 2-argument strict-integer `Fraction(n, d)`, rejects `builtins`, `pow`, `round`, `eval`/`exec`, `importlib`, `globals`/`__globals__`, dunder `__truediv__`, duplicate JSON keys, `bool`-as-`int`, `set_option`/`leanOptions`, and comment/string/Char-literal Lean escapes.",
        f"- **Negative Controls Killed:** `{neg['controls_killed']}/{neg['controls_total']}` adversarial mutants fail closed with exact typed error codes.",
        "",
        "---",
        "",
        "## 4. Scope Boundaries",
        "",
        "1. Pure-`Init` `cmHC` and `Al-Kashi` theorems certify exact scaled integer/rational algebraic dynamics (`0` floating-point transcendental `exp`, `0` multi-layer transformer backprop).",
        "2. Single-channel RRNS parity `{251,253,255,256}` guarantees `100%` detection of single-modulus corruptions on unsigned `[0, 16193265)` (`psi3_os2`, `signed=False`) and on centered-signed `[-8096632, 8096632]` (`crt_signed_decode` / `rrnsSignedParity256`, `signed=True`, covering all `64x64` INT8 GEMMs `|C| <= 1,048,576`); multi-channel/word-level corruptions require the companion `GF(2^61-1)` Freivalds pass (row-wise completeness over `Int` and `Z/(2^61-1)Z` plus `<= 1/(2^61-1)` collision uniqueness on invertible discrepancy columns `d * inv = p * q + 1`).",
        f"3. `BF16 ABFT` random catch rate depends on dynamic range and threshold choice; the invariant structural proof is ULP absorption (`0/200` on exact BF16 checksum collisions regardless of any zero-false-positive threshold `tau >= bf16_clean_max_rel_q` (`{crt['bf16_clean_max_rel_q']}`)).",
        "",
    ]
    return "\n".join(lines)


def verify_report_parity(report_text: str, cert: dict[str, Any], cert_sha256: str) -> None:
    expected = render_report(cert, cert_sha256)
    require_ok(report_text == expected, "REPORT_PARITY", "REPORT.md != rendered deterministic report")


# ---------------------------------------------------------------------------
# Adversarial Negative Controls (`24/24`)
# ---------------------------------------------------------------------------

def verify_negative_control_entry(name: str, expected_code: str, fn: Callable[[], Any]) -> str:
    failed_closed = False
    caught_code = ""
    try:
        fn()
    except ExactVerificationError as exc:
        failed_closed = True
        caught_code = exc.code
    require_ok(failed_closed, "NEG_CONTROL_SURVIVED", f"Control {name} did not fail closed")
    require_ok(caught_code == expected_code, "NEG_CONTROL_WRONG_CODE", f"Control {name} failed with {caught_code}, expected {expected_code}")
    return name


def check_negative_control_count(killed_count: int) -> None:
    require_ok(is_strict_int(killed_count) and killed_count == EXPECTED_NEGATIVE_CONTROLS, "NEG_CONTROL_COUNT_MISMATCH", f"Expected {EXPECTED_NEGATIVE_CONTROLS}, got {killed_count}")


def run_negative_controls(study_dir: Path, study_spec: dict[str, Any]) -> dict[str, Any]:
    valid_axiom_log = [f"'ContractiveBirkhoffAndCRT.{name}' does not depend on any axioms" for name in EXPECTED_THEOREM_NAMES]
    lean_clean = strip_lean_comments_and_strings(study_dir.joinpath("ContractiveBirkhoffAndCRT.lean").read_text(encoding="utf-8"))
    lean_parsed = parse_lean_constants(lean_clean)
    mutated_lean = dict(lean_parsed)
    mutated_lean["m3Product"] = 16193264
    _, neg_w3 = crt_build_params([251, 253, 255])

    neg_birkhoff = [
        [Fraction(-1, 4), Fraction(5, 4)],
        [Fraction(5, 4), Fraction(-1, 4)],
    ]
    bad_row_birkhoff = [
        [Fraction(3, 4), Fraction(3, 4)],
        [Fraction(1, 4), Fraction(1, 4)],
    ]
    bad_col_birkhoff = [
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 3), Fraction(2, 3)],
    ]

    controls: list[tuple[str, str, Callable[[], Any]]] = [
        ("neg_non_birkhoff_negative_entry", "NON_BIRKHOFF_NEGATIVE", lambda: verify_birkhoff_doubly_stochastic(neg_birkhoff)),
        ("neg_non_birkhoff_bad_rowsum", "NON_BIRKHOFF_ROWSUM", lambda: verify_birkhoff_doubly_stochastic(bad_row_birkhoff)),
        ("neg_non_birkhoff_bad_colsum", "NON_BIRKHOFF_COLSUM", lambda: verify_birkhoff_doubly_stochastic(bad_col_birkhoff)),
        ("neg_cmhc_gamma_gt_1", "BAD_CMHC_GAMMA", lambda: build_cmhc_mixture([[Fraction(1, 1)]], Fraction(101, 100))),
        ("neg_km_eta_divergent", "KM_NONEXPANSIVE_FAIL", lambda: check_km_spectral_damping(Fraction(5, 4), [Fraction(k, 8) for k in range(-8, 9)])),
        ("neg_kashi_lipschitz_breach", "KASHI_CONTRACTION_FAIL", lambda: check_kashi_step_contract_and_map(
            Fraction(0, 1),
            Fraction(1, 5),
            kashi_g_eval(Fraction(1, 20), Fraction(1, 5), Fraction(1, 5)) - kashi_g_eval(Fraction(1, 20), Fraction(0, 1), Fraction(1, 5)),
            Fraction(1, 5),
            Fraction(1, 625),
            Fraction(1, 5),
            1,
        )),
        ("neg_non_coprime_crt_252_254_256", "CRT_NOT_COPRIME", lambda: crt_build_params([252, 254, 256])),
        ("neg_crt_residue_oob", "CRT_RESIDUE_OOB", lambda: crt_reconstruct([251, 0, 0], [251, 253, 255], 16193265, [1, 1, 1])),
        ("neg_rrns_single_channel_caught", "RRNS_DETECTED", lambda: require_ok(
            rrns_check_matrix(
                [[[1]], [[0]], [[0]], [[0]]],
                [251, 253, 255],
                16193265,
                neg_w3,
                256,
                signed=True,
            ),
            "RRNS_DETECTED",
            "RRNS single-channel fault detected",
        )),
        ("neg_freivalds_fault_caught", "FREIVALDS_DETECTED", lambda: require_ok(
            freivalds_2round_check([[1, 2], [3, 4]], [[5, 6], [7, 8]], [[19, 22], [43, 51]], MERSENNE_61, random.Random(1)),
            "FREIVALDS_DETECTED",
            "Freivalds detected wrong GEMM entry 51 != 50",
        )),
        ("neg_poisoned_axiom_propext", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "\n".join(["'ContractiveBirkhoffAndCRT.birkhoff_linf_nonexpansive' depends on axioms: [propext]"] + valid_axiom_log[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_poisoned_axiom_choice", "LEAN_FORBIDDEN_AXIOM", lambda: validate_lean_axiom_lines(
            "\n".join(["'ContractiveBirkhoffAndCRT.birkhoff_linf_nonexpansive' depends on axioms: [Classical.choice]"] + valid_axiom_log[1:]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_dummy_theorem_names", "LEAN_AXIOM_NAME_MISMATCH", lambda: validate_lean_axiom_lines(
            "\n".join(["'dummy' does not depend on any axioms"] * EXPECTED_LEAN_THEOREMS),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_short_axiom_log", "LEAN_AXIOM_COUNT", lambda: validate_lean_axiom_lines(
            "\n".join(valid_axiom_log[:-1]),
            EXPECTED_THEOREM_NAMES,
        )),
        ("neg_lean_cross_bind_mismatch", "LEAN_CROSS_BIND_MISMATCH", lambda: cross_bind_lean_constants(mutated_lean, study_spec)),
        ("neg_spec_tamper_rejected", "SPEC_SHA_MISMATCH", lambda: load_and_verify_spec(study_dir, raw_override="{}")),
        ("neg_json_float_rejected", "JSON_FLOAT_FORBIDDEN", lambda: loads_strict_json('{"x": 0.375}')),
        ("neg_json_nan_rejected", "JSON_FLOAT_FORBIDDEN", lambda: loads_strict_json('{"x": NaN}')),
        ("neg_json_dup_key_rejected", "JSON_DUP_KEY", lambda: loads_strict_json('{"a": 1, "a": 2}')),
        ("neg_ast_pow_rejected", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(Path(__file__).resolve(), source_override="x = 2 ** 3")),
        ("neg_ast_div_rejected", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(Path(__file__).resolve(), source_override="x = 3 / 8")),
        ("neg_ast_assert_rejected", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(Path(__file__).resolve(), source_override="assert True")),
        ("neg_ast_fraction_dec_rejected", "AST_HYGIENE_FAIL", lambda: check_ast_zero_float_zero_div_zero_assert(Path(__file__).resolve(), source_override="from fractions import Fraction\nx = Fraction('0.375')")),
        ("neg_stale_report_rejected", "REPORT_PARITY", lambda: verify_report_parity(
            "stale report",
            {
                "schema_version": "math0.contractive_birkhoff_kashi_crt.v1",
                "spec_sha256": "0" * 64,
                "core_payload_sha256": "a" * 64,
                "payload_sha256": "1" * 64,
                "verifier_script_sha256": "2" * 64,
                "overall_pass": True,
                "kill_gates": {k: True for k in EXPECTED_SPEC_KILL_GATE_KEYS},
                "ast_hygiene": {"float_nodes": 0, "div_nodes": 0, "pow_nodes": 0, "assert_nodes": 0},
                "part_a_lean_436": {
                    "lean_verification_mode": "static_log_verified",
                    "axiom_verification_mode": "static_log_pinned",
                    "lean_toolchain": "leanprover/lean4:v4.36.0",
                    "lean_src_sha256": "3" * 64,
                    "verify_axioms_sha256": "4" * 64,
                    "axiom_audit_log_sha256": "5" * 64,
                    "axiom_audit": {"zero_axiom_theorems": 20, "theorems_audited": 20, "classical_choice_count": 0, "propext_count": 0, "quot_sound_count": 0, "sorry_ax_count": 0},
                },
                "part_b_cmhc_birkhoff": {
                    "cmhc_gamma_q": "97/100", "max_linf_ratio_q": "1", "perp_contraction_factor_q": "97/100",
                    "gamma_pow4_q": "88529281/100000000", "gamma_pow6_q": "1", "spectral_decay_6steps_verified": True,
                    "non_birkhoff_amax3000_4step_norm": 81000000000000,
                },
                "part_b_km_and_kashi": {
                    "km_eta_q": "3/8", "km_oscillatory_lambda_minus1_q": "1/4",
                    "km_quant_eps_q": "1/80", "km_margin_q": "1/100", "km_k1_err_q": "3/640",
                    "km_rho_uncanon_q": "47/32", "km_k2_uncanon_err_q": "237/20480",
                    "km_rho_canon_q": "23/32", "km_k2_canon_err_q": "33/4096",
                    "kashi_lipschitz_q": "1/625", "kashi_km38_isomorphism_factor_q": "391/625",
                    "kashi_sin1_sexagesimal_r60": [1, 2, 49, 43, 11, 14],
                },
                "part_b_os2_crt_and_abft": {
                    "gemm_64x64_entries_checked": 32768, "os2_m3_product": 16193265,
                    "os2_m4_product": 4145475840, "alt_m3_product": 4145280,
                    "vpmaddubsw_worst_exact": -65280, "vpmaddubsw_worst_clamped": -32768,
                    "bf16_clean_rows_total": 16, "bf16_clean_fp_calibrated": 0,
                    "bf16_uncalibrated_clean_fp_rows": 15,
                    "bf16_clean_max_rel_q": "13/123", "abft_tau_uncalibrated_q": "786133889/250000000000000",
                    "abft_tau_calibrated_q": "13/123",
                    "bf16_abft_random_caught_calibrated": 900, "random_faults_total": 1200,
                    "bf16_abft_random_catch_q": "3/4", "bf16_random_exact_checksum_masked": 100,
                    "crt_freivalds_random_caught": 1200,
                    "ulp_masked_attacks_total": 200, "ulp_masked_bf16_caught_calibrated": 0,
                    "ulp_masked_bf16_identical_checksum": 200, "ulp_masked_crt_freivalds_caught": 200,
                },
                "negative_controls": {"controls_killed": 24, "controls_total": 24},
            },
            "f" * 64,
        )),
    ]

    killed = [verify_negative_control_entry(name, expected_code, fn) for name, expected_code, fn in controls]
    check_negative_control_count(len(killed))
    return {"controls_total": len(controls), "controls_killed": len(killed), "killed_names": killed}


def build_kill_gates(spec_gates: dict[str, Any], gate_checks: dict[str, bool]) -> dict[str, bool]:
    require_ok(set(gate_checks.keys()) == set(spec_gates.keys()), "SPEC_KILL_GATE_MISMATCH", "Kill gates != spec keys")
    return {gate_key: gate_checks[gate_key] for gate_key in spec_gates}


def _strip_mode_for_core_hash(payload: dict[str, Any]) -> dict[str, Any]:
    copy_payload = dict(payload)
    copy_payload.pop("payload_sha256", None)
    copy_payload.pop("core_payload_sha256", None)
    copy_payload.pop("lean_verification_mode", None)
    lean_part = dict(copy_payload["part_a_lean_436"])
    lean_part.pop("lean_verification_mode", None)
    lean_part.pop("axiom_verification_mode", None)
    copy_payload["part_a_lean_436"] = lean_part
    return copy_payload


def compute_verdict_payload(study_dir: Path, run_live_lean: bool = True) -> dict[str, Any]:
    script_path = Path(__file__).resolve()
    ast_check = check_ast_zero_float_zero_div_zero_assert(script_path)
    study_spec, spec_sha = load_and_verify_spec(study_dir)
    cmhc_info = verify_cmhc_and_birkhoff(study_spec)
    kmk_info = verify_km_and_kashi(study_spec)
    crt_info = verify_os2_crt_and_bf16_abft(study_spec)
    lean_info = verify_lean_artifacts(study_dir, study_spec, run_live_lean=run_live_lean)
    neg_info = run_negative_controls(study_dir, study_spec)

    spec_gates = study_spec["kill_gates"]
    gate_checks = {
        "lean_zero_axioms_20_of_20": (
            lean_info["public_theorems"] == study_spec["lean_spec"]["expected_theorem_count"]
            and lean_info["axiom_audit"]["zero_axiom_theorems"] == study_spec["lean_spec"]["expected_theorem_count"]
            and lean_info["axiom_audit"]["propext_count"] == 0
            and lean_info["axiom_audit"]["quot_sound_count"] == 0
            and lean_info["axiom_audit"]["classical_choice_count"] == 0
            and lean_info["axiom_audit"]["sorry_ax_count"] == 0
            and lean_info["lean_cross_binding_verified"] is True
        ),
        "cmhc_km_kashi_exact_verified": (
            cmhc_info["perp_contraction_factor_q"] == "97/100"
            and cmhc_info["spectral_decay_6steps_verified"] is True
            and kmk_info["km_oscillatory_lambda_minus1_q"] == "1/4"
            and kmk_info["kashi_km38_isomorphism_factor_q"] == "391/625"
        ),
        "os2_crt_exact_64x64_zero_mismatch": (
            crt_info["gemm_64x64_m3_mismatches"] == 0
            and crt_info["gemm_64x64_m4_mismatches"] == 0
            and crt_info["gemm_64x64_alt_mismatches"] == 0
            and crt_info["gemm_64x64_entries_checked"] == 32768
        ),
        "crt_freivalds_100pct_vs_bf16_abft_miss": (
            crt_info["bf16_clean_fp_calibrated"] == 0
            and crt_info["crt_freivalds_random_caught"] == crt_info["random_faults_total"]
            and crt_info["ulp_masked_crt_freivalds_caught"] == crt_info["ulp_masked_attacks_total"]
            and crt_info["bf16_abft_random_caught_calibrated"] < crt_info["random_faults_total"]
            and crt_info["ulp_masked_bf16_caught_calibrated"] == 0
        ),
        "pure_q_ast_and_negative_controls_pass": (
            ast_check["float_nodes"] == 0
            and ast_check["div_nodes"] == 0
            and ast_check["pow_nodes"] == 0
            and ast_check["assert_nodes"] == 0
            and neg_info["controls_killed"] == study_spec["expected_negative_controls"]
            and lean_info["lean_cross_binding_verified"] is True
        ),
    }
    kill_gates = build_kill_gates(spec_gates, gate_checks)
    overall_pass = all(kill_gates.values())

    payload: dict[str, Any] = {
        "schema_version": "math0.contractive_birkhoff_kashi_crt.v1",
        "execution_mode": study_spec["execution_mode"],
        "oracle_class": study_spec["oracle_class"],
        "lean_verification_mode": lean_info["lean_verification_mode"],
        "spec_sha256": spec_sha,
        "verifier_script_sha256": hashlib.sha256(script_path.read_bytes()).hexdigest(),
        "kill_gates": kill_gates,
        "overall_pass": overall_pass,
        "ast_hygiene": ast_check,
        "part_a_lean_436": lean_info,
        "part_b_cmhc_birkhoff": cmhc_info,
        "part_b_km_and_kashi": kmk_info,
        "part_b_os2_crt_and_abft": crt_info,
        "negative_controls": neg_info,
    }
    core_canon = json.dumps(_strip_mode_for_core_hash(payload), sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["core_payload_sha256"] = hashlib.sha256(core_canon).hexdigest()
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


def verify_cli_check_files(cert_path: Path, report_path: Path, payload: dict[str, Any], live_lean: bool = True) -> None:
    require_ok(cert_path.is_file(), "MISSING_CERTIFICATE", f"{CERT_FILENAME} missing for --check")
    cert_bytes = cert_path.read_bytes()
    loaded = loads_strict_json(cert_bytes.decode("utf-8"))
    require_ok(
        isinstance(loaded, dict)
        and isinstance(loaded.get("part_a_lean_436"), dict)
        and loaded.get("lean_verification_mode") == "live_lean_verified"
        and loaded["part_a_lean_436"].get("axiom_verification_mode") == "live_lean_kernel_and_pinned_log",
        "CERT_MODE_MISMATCH",
        "Committed certificate must record live_lean_verified and live_lean_kernel_and_pinned_log",
    )
    if live_lean:
        require_ok(strict_json_equal(loaded, payload), "CERT_CHECK_MISMATCH", f"Rederived payload != {CERT_FILENAME}")
    else:
        require_ok(
            loaded.get("core_payload_sha256") == payload.get("core_payload_sha256"),
            "CERT_CORE_MISMATCH",
            "Core payload SHA-256 mismatch against committed certificate",
        )
        require_ok(
            strict_json_equal(_strip_mode_for_core_hash(loaded), _strip_mode_for_core_hash(payload)),
            "CERT_CHECK_MISMATCH",
            f"Rederived core payload != {CERT_FILENAME}",
        )
    require_ok(report_path.is_file(), "MISSING_REPORT", f"{REPORT_FILENAME} missing for --check")
    verify_report_parity(
        report_path.read_text(encoding="utf-8"),
        loaded,
        hashlib.sha256(cert_bytes).hexdigest(),
    )


class TestContractiveBirkhoffAndCRT(unittest.TestCase):
    """Comprehensive unit & boundary tests."""

    def _assert_err_code(self, code: str, fn: Callable[[], Any]) -> None:
        with self.assertRaises(ExactVerificationError) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, code)

    def test_positive_and_negative_controls(self) -> None:
        payload = compute_verdict_payload(STUDY_DIR, run_live_lean=False)
        self.assertTrue(payload["overall_pass"])
        self.assertEqual(payload["lean_verification_mode"], "static_log_verified")
        self.assertEqual(payload["part_a_lean_436"]["public_theorems"], EXPECTED_LEAN_THEOREMS)
        self.assertEqual(payload["negative_controls"]["controls_killed"], EXPECTED_NEGATIVE_CONTROLS)
        self.assertEqual(payload["part_b_os2_crt_and_abft"]["bf16_clean_fp_calibrated"], 0)
        self.assertEqual(payload["part_b_os2_crt_and_abft"]["crt_freivalds_random_caught"], 1200)
        self.assertEqual(payload["part_b_os2_crt_and_abft"]["ulp_masked_crt_freivalds_caught"], 200)
        self.assertEqual(payload["part_b_os2_crt_and_abft"]["ulp_masked_bf16_caught_calibrated"], 0)
        self.assertEqual(set(payload["kill_gates"].keys()), set(EXPECTED_SPEC_KILL_GATE_KEYS))

        if STUDY_DIR.joinpath(CERT_FILENAME).is_file() and STUDY_DIR.joinpath(REPORT_FILENAME).is_file():
            verify_cli_check_files(
                STUDY_DIR.joinpath(CERT_FILENAME),
                STUDY_DIR.joinpath(REPORT_FILENAME),
                payload,
                live_lean=False,
            )

        with tempfile.TemporaryDirectory() as td:
            v_p = Path(td).joinpath(CERT_FILENAME)
            r_p = Path(td).joinpath(REPORT_FILENAME)
            self._assert_err_code("MISSING_CERTIFICATE", lambda: verify_cli_check_files(v_p, r_p, payload, live_lean=True))
            v_p.write_text('{"overall_pass": false}\n', encoding="utf-8")
            self._assert_err_code("CERT_MODE_MISMATCH", lambda: verify_cli_check_files(v_p, r_p, payload, live_lean=True))

            live_copy = loads_strict_json(json.dumps(payload))
            live_copy["lean_verification_mode"] = "live_lean_verified"
            live_copy["part_a_lean_436"]["lean_verification_mode"] = "live_lean_verified"
            live_copy["part_a_lean_436"]["axiom_verification_mode"] = "live_lean_kernel_and_pinned_log"
            live_copy["payload_sha256"] = hashlib.sha256(
                json.dumps({k: v for k, v in live_copy.items() if k != "payload_sha256"}, sort_keys=True, separators=(",", ":")).encode("utf-8")
            ).hexdigest()

            bad_core = loads_strict_json(json.dumps(live_copy))
            bad_core["core_payload_sha256"] = "0" * 64
            v_p.write_text(json.dumps(bad_core, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            self._assert_err_code("CERT_CORE_MISMATCH", lambda: verify_cli_check_files(v_p, r_p, payload, live_lean=False))
            self._assert_err_code("CERT_CHECK_MISMATCH", lambda: verify_cli_check_files(v_p, r_p, live_copy, live_lean=True))

            v_text = json.dumps(live_copy, indent=2, sort_keys=True) + "\n"
            v_p.write_text(v_text, encoding="utf-8")
            self._assert_err_code("MISSING_REPORT", lambda: verify_cli_check_files(v_p, r_p, payload, live_lean=False))
            v_sha = hashlib.sha256(v_text.encode("utf-8")).hexdigest()
            live_report = render_report(live_copy, v_sha)
            self.assertIn("live_lean_verified", live_report)
            self.assertIn("`VerifyAxioms.lean` `RC=0`", live_report)
            r_p.write_text(live_report, encoding="utf-8")
            verify_cli_check_files(v_p, r_p, payload, live_lean=False)

            static_v_text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
            static_report = render_report(payload, hashlib.sha256(static_v_text.encode("utf-8")).hexdigest())
            self.assertIn("NOT executed in static mode", static_report)
            self.assertNotIn("live_lean_verified", static_report)

    def test_exact_boundaries_and_guards(self) -> None:
        # Exercise every boundary (`<=`, `>=`, `==`, `!=`) so boundary-flip mutants fail closed
        self.assertEqual(int_pow(2, 0), 1)
        self.assertEqual(int_mod_inv(3, 251), 84)
        self.assertEqual(int_list_product([251, 253, 255]), 16193265)
        self.assertEqual(int_isqrt(0), 0)
        self.assertEqual(int_isqrt(1), 1)
        self.assertEqual(int_isqrt(16), 4)
        self.assertEqual(int_isqrt(15), 3)
        self.assertEqual(q_abs(Fraction(0, 1)), Fraction(0, 1))
        self.assertEqual(q_abs(Fraction(-3, 8)), Fraction(3, 8))
        self.assertTrue(strict_json_equal({"a": [1, True]}, {"a": [1, True]}))
        self.assertFalse(strict_json_equal({"a": 1}, {"a": True}))
        self.assertFalse(strict_json_equal({"a": 1}, {"b": 1}))
        self.assertFalse(strict_json_equal([1], [1, 2]))

        # Math primitives, mod inverse & rational parser guards
        self._assert_err_code("BAD_Q_DIV", lambda: q_div("1", 2))  # type: ignore[arg-type]
        self._assert_err_code("BAD_Q_DIV", lambda: q_div(1, True))  # type: ignore[arg-type]
        self._assert_err_code("ZERO_DIVISION", lambda: q_div(1, 0))
        self._assert_err_code("BAD_INT_POW", lambda: int_pow(2, -1))
        self._assert_err_code("BAD_INT_POW", lambda: int_pow(True, 2))  # type: ignore[arg-type]
        self._assert_err_code("BAD_MOD_INV", lambda: int_mod_inv(True, 251))  # type: ignore[arg-type]
        self._assert_err_code("BAD_MOD_INV", lambda: int_mod_inv(1, 1))
        self._assert_err_code("CRT_NOT_COPRIME", lambda: int_mod_inv(2, 4))
        self._assert_err_code("BAD_INT_PROD_ITEM", lambda: int_list_product([0]))
        self._assert_err_code("BAD_INT_PROD_ITEM", lambda: int_list_product([True]))  # type: ignore[arg-type]
        self._assert_err_code("BAD_Q_POW", lambda: q_pow(Fraction(1, 2), -1))
        self._assert_err_code("BAD_Q_POW", lambda: q_pow(2, 2))  # type: ignore[arg-type]
        self._assert_err_code("ISQRT_DOMAIN", lambda: int_isqrt(-1))
        self._assert_err_code("JSON_DUP_KEY", lambda: loads_strict_json('{"a": 1, "a": 2}'))
        self._assert_err_code("BAD_RATIONAL_STR", lambda: parse_q_str(123))
        self._assert_err_code("BAD_RATIONAL_STR", lambda: parse_q_str(""))
        self._assert_err_code("BAD_RATIONAL_STR", lambda: parse_q_str("1/0"))
        self._assert_err_code("BAD_RATIONAL_STR", lambda: parse_q_str("1/2/3"))
        self._assert_err_code("BAD_RATIONAL_STR", lambda: parse_q_str("1/abc"))

        # AST bypass regressions (including builtins & __globals__ hardening)
        self_p = Path(__file__).resolve()
        for bad_ast in (
            "x = (1).__truediv__(2)",
            "x = pow(2, 3)",
            "x = round(1)",
            "import builtins\nx = builtins.pow(2, -1)",
            "x = (lambda: 0).__globals__",
            "from fractions import Fraction as F\nx = F('0.375')",
            "from fractions import *\nx = Fraction('0.375')",
            "F = Fraction\nx = F('0.375')",
            "import fractions\nx = fractions.Fraction('0.375')",
            "x = Fraction(*[1, 2])",
            "x = Fraction(numerator=1, denominator=2)",
            "x = Fraction('1', 2)",
            "x = Fraction.from_float(1)",
            "import math",
        ):
            self._assert_err_code(
                "AST_HYGIENE_FAIL",
                lambda s=bad_ast: check_ast_zero_float_zero_div_zero_assert(self_p, source_override=s),
            )

        # Spec missing file and full schema structural checks
        with tempfile.TemporaryDirectory() as td:
            self._assert_err_code("MISSING_SPEC", lambda: load_and_verify_spec(Path(td)))
        study_spec, _ = load_and_verify_spec(STUDY_DIR)
        self._assert_err_code("BAD_SPEC_TYPE", lambda: validate_spec_schema([]))
        self._assert_err_code("BAD_SPEC_SCHEMA", lambda: validate_spec_schema({"schema": "wrong"}))
        self._assert_err_code(
            "BAD_SPEC_TITLE",
            lambda: validate_spec_schema({"schema": "math0.contractive_birkhoff_kashi_crt.spec.v1", "title": ""}),
        )
        base_spec = loads_strict_json(json.dumps(study_spec))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["oracle_class"] = "float"
        self._assert_err_code("BAD_ORACLE_CLASS", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["execution_mode"] = "gpu"
        self._assert_err_code("BAD_EXECUTION_MODE", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["expected_negative_controls"] = True
        self._assert_err_code("BAD_NEG_CTRL_SPEC", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["expected_negative_controls"] = EXPECTED_NEGATIVE_CONTROLS - 1
        self._assert_err_code("BAD_NEG_CTRL_SPEC", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        del bad["kill_gates"][EXPECTED_SPEC_KILL_GATE_KEYS[0]]
        self._assert_err_code("BAD_KILL_GATES_SPEC", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["lean_spec"]["expected_theorem_count"] = EXPECTED_LEAN_THEOREMS - 1
        self._assert_err_code("BAD_LEAN_SPEC", lambda: validate_spec_schema(bad))
        bad = loads_strict_json(json.dumps(base_spec))
        bad["lean_spec"]["forbidden_axioms"] = []
        self._assert_err_code("BAD_LEAN_SPEC", lambda: validate_spec_schema(bad))

        # cmHC Birkhoff spec, vector contraction equality & violation guards
        self._assert_err_code("BAD_CMHC_GAMMA", lambda: build_cmhc_mixture([[Fraction(1, 1)]], Fraction(-1, 100)))
        self.assertEqual(build_cmhc_mixture([[Fraction(1, 1)]], Fraction(0, 1)), [[Fraction(1, 1)]])
        self.assertEqual(build_cmhc_mixture([[Fraction(1, 1)]], Fraction(1, 1)), [[Fraction(1, 1)]])
        self._assert_err_code("NON_SQUARE_BIRKHOFF", lambda: verify_birkhoff_doubly_stochastic([]))
        self._assert_err_code("NON_SQUARE_BIRKHOFF", lambda: verify_birkhoff_doubly_stochastic([[Fraction(1, 1), Fraction(0, 1)]]))
        self._assert_err_code("SPEC_CMHC_MISMATCH", lambda: validate_cmhc_spec(3, Fraction(97, 100)))
        self._assert_err_code("SPEC_CMHC_MISMATCH", lambda: validate_cmhc_spec(4, Fraction(1, 2)))
        self._assert_err_code("SPEC_CMHC_MISMATCH", lambda: validate_cmhc_spec(True, Fraction(97, 100)))  # type: ignore[arg-type]
        eye2 = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
        self.assertEqual(check_birkhoff_vector_step(eye2, [Fraction(1, 1), Fraction(1, 1)])[1], Fraction(1, 1))
        self._assert_err_code(
            "LINF_BLOWUP",
            lambda: check_birkhoff_vector_step([[Fraction(2, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]], [Fraction(1, 1), Fraction(0, 1)]),
        )
        self._assert_err_code(
            "L1_BLOWUP",
            lambda: check_birkhoff_vector_step([[Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(1, 1)]], [Fraction(1, 1), Fraction(0, 1)]),
        )
        self._assert_err_code(
            "MASS_CONSERVE_FAIL",
            lambda: check_birkhoff_vector_step([[Fraction(1, 2), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 2)]], [Fraction(1, 1), Fraction(1, 1)]),
        )
        self._assert_err_code(
            "PERP_EXACT_CONTRACTION_FAIL",
            lambda: check_cmhc_perp_step(eye2, eye2, Fraction(97, 100), [Fraction(1, 1), Fraction(-1, 1)]),
        )
        scale2 = [[Fraction(2, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(2, 1)]]
        self._assert_err_code(
            "PERP_NORM_CONTRACTION_FAIL",
            lambda: check_cmhc_perp_step(scale2, scale2, Fraction(1, 1), [Fraction(1, 1), Fraction(-1, 1)]),
        )
        self._assert_err_code(
            "CONST_INV_FAIL",
            lambda: check_cmhc_const_invariance([[Fraction(2, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]], [Fraction(1, 1), Fraction(1, 1)]),
        )
        self._assert_err_code(
            "MULTISTEP_SPECTRAL_FAIL",
            lambda: check_cmhc_multistep_identity([[Fraction(1, 1)]], [[Fraction(0, 1)]], [[Fraction(0, 1)]], Fraction(97, 100), 1),
        )
        self._assert_err_code("BLOWUP_CHECK_FAIL", lambda: check_amax_blowup_norm(10, 3000, 4))
        self._assert_err_code("BLOWUP_CHECK_FAIL", lambda: check_amax_blowup_norm(True, 3000, 0))  # type: ignore[arg-type]

        # KM & Al-Kashi spectral/interval/chord boundary checks
        self.assertEqual(check_km_spectral_damping(Fraction(3, 8), [Fraction(0, 1), Fraction(1, 1)]), Fraction(1, 4))
        self._assert_err_code("KM_NONEXPANSIVE_FAIL", lambda: check_km_spectral_damping(Fraction(5, 4), [Fraction(-1, 1)]))
        self._assert_err_code("KM_ANTIDISSIPATIVE_FAIL", lambda: check_km_spectral_damping(Fraction(1, 4), [Fraction(0, 1)]))
        self._assert_err_code("KM_OSC_MISMATCH", lambda: check_km_spectral_damping(Fraction(1, 2), [Fraction(-1, 1)]))
        self.assertEqual(
            check_km_quant_regime(Fraction(1, 1), Fraction(1, 100), Fraction(1, 50), Fraction(2, 1), Fraction(1, 2))[2],
            Fraction(1, 100),
        )
        self._assert_err_code("BAD_KM_ETA", lambda: check_km_quant_regime(Fraction(0, 1), Fraction(1, 80), Fraction(1, 100), Fraction(2, 1), Fraction(1, 2)))
        self._assert_err_code("BAD_KM_ETA", lambda: check_km_quant_regime(Fraction(2, 1), Fraction(1, 80), Fraction(1, 100), Fraction(2, 1), Fraction(1, 2)))
        self._assert_err_code("BAD_KM_LIPS", lambda: check_km_quant_regime(Fraction(3, 8), Fraction(1, 80), Fraction(1, 100), Fraction(2, 1), Fraction(1, 1)))
        self._assert_err_code("BAD_KM_LIPS", lambda: check_km_quant_regime(Fraction(3, 8), Fraction(1, 80), Fraction(1, 100), Fraction(1, 1), Fraction(1, 2)))
        self._assert_err_code("KM_K1_NOT_BENIGN", lambda: check_km_quant_regime(Fraction(3, 8), Fraction(1, 80), Fraction(3, 640), Fraction(9, 4), Fraction(1, 4)))
        self._assert_err_code("KM_K2_NO_BREACH", lambda: check_km_quant_regime(Fraction(3, 8), Fraction(1, 80), Fraction(57, 5120), Fraction(2, 1), Fraction(1, 4)))
        self._assert_err_code("KM_CANON_BREACH", lambda: check_km_quant_regime(Fraction(3, 8), Fraction(1, 80), Fraction(165, 20480), Fraction(2, 1), Fraction(1, 4)))
        self._assert_err_code("KM_GEOM_MISMATCH", lambda: check_km_recurrence_match(Fraction(1, 1), Fraction(3, 8), Fraction(1, 80), Fraction(0, 1)))
        self._assert_err_code("BAD_ISQRT_DENOM", lambda: validate_kashi_isqrt_denom(10))
        self._assert_err_code("ISQRT_BRACKET_FAIL", lambda: sqrt_int_bracket(4, 10))
        self._assert_err_code("SIN3_RANGE_FAIL", lambda: check_sin3_range(Fraction(0, 1), Fraction(1, 20)))
        self._assert_err_code("SIN3_RANGE_FAIL", lambda: check_sin3_range(Fraction(1, 20), Fraction(1, 10)))
        self._assert_err_code("KASHI_OUT_OF_DOMAIN", lambda: kashi_g_eval(Fraction(1, 20), Fraction(-1, 100), Fraction(1, 50)))
        self._assert_err_code("KASHI_OUT_OF_DOMAIN", lambda: kashi_g_eval(Fraction(1, 20), Fraction(1, 40), Fraction(1, 50)))
        check_kashi_step_contract_and_map(Fraction(0, 1), Fraction(0, 1), Fraction(1, 31250), Fraction(1, 50), Fraction(1, 625), Fraction(1, 50), 1)
        check_kashi_step_contract_and_map(Fraction(1, 50), Fraction(1, 50), Fraction(0, 1), Fraction(0, 1), Fraction(1, 625), Fraction(1, 50), 2)
        self._assert_err_code(
            "KASHI_CONTRACTION_FAIL",
            lambda: check_kashi_step_contract_and_map(Fraction(0, 1), Fraction(0, 1), Fraction(1, 100), Fraction(1, 50), Fraction(1, 625), Fraction(1, 50), 1),
        )
        self._assert_err_code(
            "KASHI_SELF_MAP_FAIL",
            lambda: check_kashi_step_contract_and_map(Fraction(-1, 100), Fraction(0, 1), Fraction(0, 1), Fraction(1, 50), Fraction(1, 625), Fraction(1, 50), 1),
        )
        self._assert_err_code(
            "KASHI_SELF_MAP_FAIL",
            lambda: check_kashi_step_contract_and_map(Fraction(1, 100), Fraction(0, 1), Fraction(0, 1), Fraction(1, 50), Fraction(1, 625), Fraction(1, 50), 1),
        )
        self._assert_err_code(
            "KASHI_SELF_MAP_FAIL",
            lambda: check_kashi_step_contract_and_map(Fraction(0, 1), Fraction(1, 40), Fraction(0, 1), Fraction(1, 50), Fraction(1, 625), Fraction(1, 50), 1),
        )
        self._assert_err_code("KASHI_SEXAGESIMAL_MISMATCH", lambda: check_kashi_sexagesimal_and_iso([1, 2, 49, 43, 11], Fraction(391, 625)))
        self._assert_err_code("KASHI_SEXAGESIMAL_MISMATCH", lambda: check_kashi_sexagesimal_and_iso([1, 2, 49, 43, 11, True], Fraction(391, 625)))  # type: ignore[list-item]
        self._assert_err_code("ISO_FACTOR_MISMATCH", lambda: check_kashi_sexagesimal_and_iso([1, 2, 49, 43, 11, 14], Fraction(390, 625)))
        self.assertEqual(check_kashi_chord_wall_step(32, 16, 63, 2, 1), 4)
        self._assert_err_code("CHORD_WALL_FAIL", lambda: check_kashi_chord_wall_step(32, 17, 63, 2, 1))
        self._assert_err_code("CHORD_WALL_FAIL", lambda: check_kashi_chord_wall_step(32, 8, 60, 2, 1))
        self._assert_err_code("CHORD_WALL_FAIL", lambda: check_kashi_chord_wall_step(32, 16, 63, 2, True))  # type: ignore[arg-type]

        bad_km = loads_strict_json(json.dumps(study_spec))
        bad_km["birkhoff_km_kashi"]["km_eta_q"] = "1/2"
        self._assert_err_code("SPEC_ETA_MISMATCH", lambda: verify_km_and_kashi(bad_km))
        bad_km = loads_strict_json(json.dumps(study_spec))
        bad_km["birkhoff_km_kashi"]["kashi_domain_bound_q"] = "1/25"
        self._assert_err_code("SPEC_KASHI_MISMATCH", lambda: verify_km_and_kashi(bad_km))
        bad_km = loads_strict_json(json.dumps(study_spec))
        bad_km["birkhoff_km_kashi"]["kashi_lipschitz_q"] = "1/100"
        self._assert_err_code("SPEC_KASHI_MISMATCH", lambda: verify_km_and_kashi(bad_km))
        bad_km = loads_strict_json(json.dumps(study_spec))
        bad_km["birkhoff_km_kashi"]["kashi_num_iters"] = 3
        self._assert_err_code("SPEC_KASHI_ITERS_MISMATCH", lambda: verify_km_and_kashi(bad_km))

        # CRT, GEMM, RRNS (signed + unsigned), Freivalds & ABFT guard checks
        self.assertEqual(crt_build_params([251, 253]), (63503, [31878, 31626]))
        self._assert_err_code("CRT_TOO_FEW_MODULI", lambda: crt_build_params([251]))
        self._assert_err_code("CRT_BAD_MOD", lambda: crt_build_params([1, 251]))
        self._assert_err_code("CRT_NOT_COPRIME", lambda: crt_build_params([4, 6]))
        self.assertEqual(crt_reconstruct([0, 252], [251, 253], 63503, [31878, 31626]), 31877)
        self.assertEqual(crt_signed_decode(0, 16193265), 0)
        self.assertEqual(crt_signed_decode(8096632, 16193265), 8096632)
        self.assertEqual(crt_signed_decode(8096633, 16193265), -8096632)
        self.assertEqual(crt_signed_decode(16193264, 16193265), -1)
        self._assert_err_code("BAD_SIGNED_DECODE", lambda: crt_signed_decode(0, 1))
        self._assert_err_code("CRT_RESIDUE_OOB", lambda: crt_signed_decode(-1, 16193265))
        self._assert_err_code("CRT_RESIDUE_OOB", lambda: crt_signed_decode(16193265, 16193265))
        self._assert_err_code("CRT_RESIDUE_OOB", lambda: crt_reconstruct([-1, 0], [251, 253], 63503, [31878, 31626]))

        m3_p, w3_p = crt_build_params([251, 253, 255])
        uns_val = 10000000
        res_u = [[[uns_val % m]] for m in [251, 253, 255, 256]]
        self.assertTrue(rrns_check_matrix(res_u, [251, 253, 255], m3_p, w3_p, 256, signed=False))
        res_u_bad = [[[uns_val % 251]], [[uns_val % 253]], [[uns_val % 255]], [[(uns_val + 1) % 256]]]
        self.assertFalse(rrns_check_matrix(res_u_bad, [251, 253, 255], m3_p, w3_p, 256, signed=False))
        res_s = [[[-1 % m]] for m in [251, 253, 255, 256]]
        self.assertTrue(rrns_check_matrix(res_s, [251, 253, 255], m3_p, w3_p, 256, signed=True))
        self._assert_err_code("BAD_RRNS_MODE", lambda: rrns_check_matrix(res_s, [251, 253, 255], m3_p, w3_p, 256, signed=1))  # type: ignore[arg-type]
        self._assert_err_code("BAD_RRNS_MOD", lambda: rrns_check_matrix(res_s, [251, 253, 255], m3_p, w3_p, 1, signed=True))
        res_bad_r4 = [[[0]], [[0]], [[0]], [[256]]]
        self._assert_err_code("CRT_RESIDUE_OOB", lambda: rrns_check_matrix(res_bad_r4, [251, 253, 255], m3_p, w3_p, 256, signed=True))

        # Multi-entry row-sum-preserving perturbation (+delta, -delta) caught by Freivalds
        self.assertFalse(
            freivalds_2round_check(
                [[1, 2], [3, 4]],
                [[5, 6], [7, 8]],
                [[20, 21], [43, 50]],
                MERSENNE_61,
                random.Random(1),
            )
        )

        self._assert_err_code("SPEC_MOD_MISMATCH", lambda: validate_crt_spec([251, 253], [251, 253, 255, 256], [127, 128, 255], MERSENNE_61, 61, 64, 8, 1200, 200))
        self._assert_err_code("SPEC_PRIME_MISMATCH", lambda: validate_crt_spec([251, 253, 255], [251, 253, 255, 256], [127, 128, 255], 17, 61, 64, 8, 1200, 200))
        self._assert_err_code("SPEC_PRIME_MISMATCH", lambda: validate_crt_spec([251, 253, 255], [251, 253, 255, 256], [127, 128, 255], MERSENNE_61, 60, 64, 8, 1200, 200))
        self._assert_err_code("SPEC_GEMM_MISMATCH", lambda: validate_crt_spec([251, 253, 255], [251, 253, 255, 256], [127, 128, 255], MERSENNE_61, 61, 32, 8, 1200, 200))
        self._assert_err_code("SPEC_FAULT_MISMATCH", lambda: validate_crt_spec([251, 253, 255], [251, 253, 255, 256], [127, 128, 255], MERSENNE_61, 61, 64, 8, 1000, 200))
        self._assert_err_code("CRT_M3_BOUND", lambda: check_crt_products(1, 4145475840, 4145280, 16193265, 4145475840, 4145280))
        self._assert_err_code("CRT_M4_BOUND", lambda: check_crt_products(16193265, 1, 4145280, 16193265, 4145475840, 4145280))
        self._assert_err_code("CRT_ALT_BOUND", lambda: check_crt_products(16193265, 4145475840, 1, 16193265, 4145475840, 4145280))
        self._assert_err_code("CRT_RECON_MISMATCH", lambda: check_crt_gemm_and_vpmaddubsw(1, 0, 0, -65280, -32768))
        self._assert_err_code("CRT_RECON_MISMATCH", lambda: check_crt_gemm_and_vpmaddubsw(0, 0, 0, True, -32768))  # type: ignore[arg-type]
        self._assert_err_code("VPMADDUBSW_CHECK_FAIL", lambda: check_crt_gemm_and_vpmaddubsw(0, 0, 0, -32768, -32768))
        self._assert_err_code("VPMADDUBSW_CLAMP_FAIL", lambda: check_crt_gemm_and_vpmaddubsw(0, 0, 0, -65280, -65280))
        self._assert_err_code("RRNS_CLEAN_FP", lambda: check_clean_abft_baselines(False, True, True, 0))
        self._assert_err_code("RRNS_UNSIGNED_CLEAN_FP", lambda: check_clean_abft_baselines(True, False, True, 0))
        self._assert_err_code("FREIVALDS_CLEAN_FP", lambda: check_clean_abft_baselines(True, True, False, 0))
        self._assert_err_code("BF16_CLEAN_FP", lambda: check_clean_abft_baselines(True, True, True, 1))
        self._assert_err_code("BF16_CLEAN_FP", lambda: check_clean_abft_baselines(True, True, True, False))  # type: ignore[arg-type]
        self._assert_err_code("BAD_FAULT_COUNTS", lambda: check_fault_gate_summary(True, 1200, 200, 500, 200, 0, 1200, 200))  # type: ignore[arg-type]
        self._assert_err_code("ULP_SEARCH_SHORT", lambda: check_fault_gate_summary(199, 1200, 200, 500, 200, 0, 1200, 200))
        self._assert_err_code("CRT_RANDOM_MISS", lambda: check_fault_gate_summary(200, 1199, 200, 500, 200, 0, 1200, 200))
        self._assert_err_code("CRT_ULP_MISS", lambda: check_fault_gate_summary(200, 1200, 199, 500, 200, 0, 1200, 200))
        self._assert_err_code("BF16_NO_RANDOM_MISS", lambda: check_fault_gate_summary(200, 1200, 200, 1200, 200, 0, 1200, 200))
        self._assert_err_code("BF16_ULP_NOT_MASKED", lambda: check_fault_gate_summary(200, 1200, 200, 500, 199, 0, 1200, 200))
        self._assert_err_code("BF16_ULP_UNEXPECTED_CATCH", lambda: check_fault_gate_summary(200, 1200, 200, 500, 200, 1, 1200, 200))

        # BF16 special/subnormal round-trip boundaries
        self.assertEqual(fraction_to_bf16(Fraction(0, 1)), 0)
        self.assertEqual(fraction_to_bf16(Fraction(1 << 130, 1)), 0x7F80)
        self.assertTrue(bf16_to_fraction(0x7F80)[0])
        self.assertEqual(bf16_to_fraction(0)[1], Fraction(0, 1))
        self.assertEqual(bf16_to_fraction(1)[1], Fraction(1, int_pow(2, 133)))
        self.assertEqual(bf16_add(0x7F80, 0), 0x7FC0)
        self.assertEqual(bf16_mul(0x7F80, 0), 0x7FC0)

        # Lean comment/string/char-literal stripper & parser guards
        self.assertEqual(strip_lean_comments_and_strings("-- sorry\n/- axiom -/\n\"propext\"\ntheorem ok"), "\n\n  \ntheorem ok")
        self.assertEqual(strip_lean_comments_and_strings("let q := '\"'\nlet x' := 1\nr#\"\"safe\"\"#\n"), "let q :=  \nlet x' := 1\n \n")
        self.assertEqual(strip_lean_comments_and_strings("x'+'"), "x'+'")
        self.assertIsNone(_match_lean_raw_string_start('x#"a"#', 0, 6))
        self.assertEqual(strip_lean_comments_and_strings('var#"a"#'), "var#  #")
        self.assertIn("sorry", strip_lean_comments_and_strings('var#"a" ++ sorry'))
        self.assertNotIn("sorry", strip_lean_comments_and_strings("r##\"a\"#\nsorry\"##"))
        self.assertIn("sorry", strip_lean_comments_and_strings("let q := '\"'\ntheorem bad := sorry"))
        self.assertIn("sorry", strip_lean_comments_and_strings("let x' := r#\"a\"# ++ sorry"))
        self._assert_err_code("SPEC_KILL_GATE_MISMATCH", lambda: build_kill_gates({"a": "desc"}, {"a": True, "b": False}))
        self._assert_err_code("LEAN_PARSE_CONST", lambda: parse_lean_constants("def cmhcGammaNum : Nat := 97"))
        src_full = STUDY_DIR.joinpath("ContractiveBirkhoffAndCRT.lean").read_text(encoding="utf-8")
        src_no_list = re.sub(r"def os2Moduli3.*", "", src_full)
        self._assert_err_code("LEAN_PARSE_LIST", lambda: parse_lean_constants(src_no_list))
        self._assert_err_code(
            "LEAN_AXIOM_NAME_MISMATCH",
            lambda: validate_lean_axiom_lines("\n".join(["'ContractiveBirkhoffAndCRT.x' does not depend on any axioms"] * EXPECTED_LEAN_THEOREMS)),
        )

        valid_log = STUDY_DIR.joinpath("axiom_audit.log").read_text(encoding="utf-8")
        check_live_lean_outputs(0, "", 0, "", 0, "", valid_log, valid_log, EXPECTED_THEOREM_NAMES)
        self._assert_err_code("LAKE_BUILD_FAIL", lambda: check_live_lean_outputs(1, "err", 0, "", 0, "", valid_log, valid_log, EXPECTED_THEOREM_NAMES))
        self._assert_err_code("LEANCHECKER_FAIL", lambda: check_live_lean_outputs(0, "", 1, "err", 0, "", valid_log, valid_log, EXPECTED_THEOREM_NAMES))
        self._assert_err_code("VERIFY_AXIOMS_FAIL", lambda: check_live_lean_outputs(0, "", 0, "", 1, "err", valid_log, valid_log, EXPECTED_THEOREM_NAMES))
        self._assert_err_code("AXIOM_LOG_DRIFT", lambda: check_live_lean_outputs(0, "", 0, "", 0, "", valid_log + " ", valid_log, EXPECTED_THEOREM_NAMES))

        # lakefile.toml structural validation (including leanOptions)
        validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "lean_lib": [{"name": "ContractiveBirkhoffAndCRT"}]}, "ContractiveBirkhoffAndCRT")
        self._assert_err_code("BAD_LAKEFILE", lambda: validate_lakefile_toml([], "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE_NAME", lambda: validate_lakefile_toml({"name": "Wrong"}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("FORBIDDEN_LAKE_REQUIRE", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "require": []}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE_OPT", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "leanOptions": {}}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE_OPT", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "moreLeanArgs": []}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "lean_lib": {}}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "lean_lib": ["bad"]}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE_OPT", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "lean_lib": [{"weakLeanArgs": []}]}, "ContractiveBirkhoffAndCRT"))
        self._assert_err_code("BAD_LAKEFILE_OPT", lambda: validate_lakefile_toml({"name": "ContractiveBirkhoffAndCRT", "lean_lib": [{"leanOptions": {}}]}, "ContractiveBirkhoffAndCRT"))

        with tempfile.TemporaryDirectory() as td:
            tmp_root = Path(td).joinpath("lean_tamper")
            shutil.copytree(STUDY_DIR, tmp_root, ignore=shutil.ignore_patterns(".lake", "__pycache__", CERT_FILENAME, REPORT_FILENAME))
            # 1. Forbidden import in VerifyAxioms.lean
            va = tmp_root.joinpath("VerifyAxioms.lean")
            orig_va = va.read_text(encoding="utf-8")
            va.write_text("import Std\n" + orig_va, encoding="utf-8")
            self._assert_err_code("FORBIDDEN_IMPORT", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            # 2. Axiom log theorem order mismatch in VerifyAxioms.lean
            va.write_text("\n".join(orig_va.splitlines()[:-1]) + "\n", encoding="utf-8")
            self._assert_err_code("AUDIT_THM_ORDER_MISMATCH", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            va.write_text(orig_va, encoding="utf-8")
            # 3. Forbidden keyword (`sorry`) & `set_option` in Lean source (including after char literal / raw string)
            src_p = tmp_root.joinpath("ContractiveBirkhoffAndCRT.lean")
            orig_src = src_p.read_text(encoding="utf-8")
            src_p.write_text(orig_src + "\nlet _ := '\"'\ndef dummyBad : Prop := sorry\n", encoding="utf-8")
            self._assert_err_code("LEAN_FORBIDDEN_KW", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            src_p.write_text("set_option debug.skipKernelTC true\n" + orig_src, encoding="utf-8")
            self._assert_err_code("LEAN_FORBIDDEN_KW", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            # 4. Comment shadowing constant in Lean source fails binding
            src_p.write_text(
                orig_src.replace("def cmhcGammaNum : Nat := 97", "-- def cmhcGammaNum : Nat := 97\ndef cmhcGammaNum : Nat := 98"),
                encoding="utf-8",
            )
            self._assert_err_code("LEAN_CROSS_BIND_MISMATCH", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            # 5. Missing theorem in Lean source
            src_p.write_text(orig_src.replace("theorem os2_freivalds_gf2p61_clean_complete", "-- removed"), encoding="utf-8")
            self._assert_err_code("PUB_THM_ORDER_MISMATCH", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            src_p.write_text(orig_src, encoding="utf-8")
            # 6. Non-dict & non-empty lake packages
            man_p = tmp_root.joinpath("lake-manifest.json")
            orig_man = man_p.read_text(encoding="utf-8")
            man_p.write_text("[]\n", encoding="utf-8")
            self._assert_err_code("BAD_LAKE_MANIFEST", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            man_p.write_text('{"packages": ["mathlib"]}\n', encoding="utf-8")
            self._assert_err_code("NONEMPTY_LAKE_PACKAGES", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            man_p.write_text(orig_man, encoding="utf-8")
            # 7. Bad lean-toolchain
            tc_p = tmp_root.joinpath("lean-toolchain")
            tc_p.write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
            self._assert_err_code("BAD_LEAN_TOOLCHAIN", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))
            # 8. Missing Lean file
            va.unlink()
            self._assert_err_code("MISSING_LEAN_FILE", lambda: verify_lean_artifacts(tmp_root, study_spec, run_live_lean=False))

        # Negative-control harness & strict-int count boundary guards
        self._assert_err_code("NEG_CONTROL_SURVIVED", lambda: verify_negative_control_entry("noop", "SOME_ERR", lambda: None))
        self._assert_err_code(
            "NEG_CONTROL_WRONG_CODE",
            lambda: verify_negative_control_entry("wrong", "EXPECTED", lambda: (_ for _ in ()).throw(ExactVerificationError("ACTUAL", "m"))),
        )
        self._assert_err_code("NEG_CONTROL_COUNT_MISMATCH", lambda: check_negative_control_count(EXPECTED_NEGATIVE_CONTROLS - 1))
        self._assert_err_code("NEG_CONTROL_COUNT_MISMATCH", lambda: check_negative_control_count(True))  # type: ignore[arg-type]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Z/Q & Lean 4.36.0 Exact Verifier for Contractive Birkhoff, KM, Al-Kashi, & Coprime INT8 CRT.")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--write", action="store_true", help=f"Write {CERT_FILENAME} and {REPORT_FILENAME} (requires live Lean).")
    group.add_argument("--check", action="store_true", help=f"Re-derive from scratch and assert equality with {CERT_FILENAME} and {REPORT_FILENAME}.")
    group.add_argument("--test", action="store_true", help="Run unittest suite including negative controls and boundary checks.")
    lean_group = parser.add_mutually_exclusive_group()
    lean_group.add_argument(
        "--live-lean",
        action="store_true",
        help="Execute live lake build + leanchecker --fresh + VerifyAxioms.lean (default for --write/--check).",
    )
    lean_group.add_argument(
        "--static-lean",
        action="store_true",
        help="Verify pinned static axiom_audit.log without running live Lean subprocess checks.",
    )
    parser.add_argument("--json", action="store_true", dest="json_out", help="Emit full JSON certificate payload instead of summary.")
    args = parser.parse_args(argv)

    if args.test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestContractiveBirkhoffAndCRT)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        return 0 if res.wasSuccessful() else 1

    run_live_lean = not args.static_lean
    if args.write:
        require_ok(run_live_lean, "WRITE_REQUIRES_LIVE_LEAN", "--write requires live Lean verification to seal certificate")

    payload = compute_verdict_payload(STUDY_DIR, run_live_lean=run_live_lean)
    cert_path = STUDY_DIR.joinpath(CERT_FILENAME)
    report_path = STUDY_DIR.joinpath(REPORT_FILENAME)

    if args.write:
        cert_text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
        cert_path.write_text(cert_text, encoding="utf-8")
        cert_sha = hashlib.sha256(cert_text.encode("utf-8")).hexdigest()
        report_text = render_report(payload, cert_sha)
        report_path.write_text(report_text, encoding="utf-8")
    else:
        verify_cli_check_files(cert_path, report_path, payload, live_lean=run_live_lean)

    if args.json_out:
        sys.stdout.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    else:
        summary = {
            "axiom_verification_mode": payload["part_a_lean_436"]["axiom_verification_mode"],
            "bf16_clean_fp_calibrated": payload["part_b_os2_crt_and_abft"]["bf16_clean_fp_calibrated"],
            "bf16_random_catch_q": payload["part_b_os2_crt_and_abft"]["bf16_abft_random_catch_q"],
            "core_payload_sha256": payload["core_payload_sha256"],
            "crt_random_catch_q": payload["part_b_os2_crt_and_abft"]["crt_freivalds_random_catch_q"],
            "lean_theorems_zero_axioms": payload["part_a_lean_436"]["axiom_audit"]["zero_axiom_theorems"],
            "lean_verification_mode": payload["lean_verification_mode"],
            "negative_controls_killed": payload["negative_controls"]["controls_killed"],
            "overall_pass": payload["overall_pass"],
            "payload_sha256": payload["payload_sha256"],
            "ulp_bf16_caught": payload["part_b_os2_crt_and_abft"]["ulp_masked_bf16_caught_calibrated"],
            "ulp_crt_caught": payload["part_b_os2_crt_and_abft"]["ulp_masked_crt_freivalds_caught"],
        }
        sys.stdout.write(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return 0 if payload["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
