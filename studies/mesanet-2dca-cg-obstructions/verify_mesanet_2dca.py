#!/usr/bin/env python3
"""Hardened pure-Q and pure-Init Lean 4.36.0 verifier for MesaNet CG and 2-DCA rank obstructions."""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest

SPEC_SHA256 = "1a64db13cd78cc1f768642c5d30f2dfc49ec9d1f22cb7402fbaa1754b27d9bcb"
EXPECTED_SCHEMA = "math0.mesanet_2dca_spec.v1"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
TWO = Fraction(2, 1)

SECTION0_KEY_MAP = (
    ("lambdaMinNum", "lambda_min_q", "num"),
    ("lambdaMinDen", "lambda_min_q", "den"),
    ("bGammaNum", "b_gamma_q", "num"),
    ("bGammaDen", "b_gamma_q", "den"),
    ("cgTolEpsNum", "cg_tol_eps_q", "num"),
    ("cgTolEpsDen", "cg_tol_eps_q", "den"),
    ("fixedCgSteps", "fixed_cg_steps", "int"),
    ("minStepCutFactor", "min_step_cut_factor", "int"),
    ("bf16MantissaBits", "bf16_mantissa_bits", "int"),
    ("fp32MantissaBits", "fp32_mantissa_bits", "int"),
    ("screamingMaxStepsT", "screaming_max_steps_t", "int"),
    ("screamingKappaCap", "screaming_kappa_cap_q", "num"),
    ("bug1EarlyDim", "bug1_early_dim", "int"),
    ("bug1Fixed30Dim", "bug1_fixed30_dim", "int"),
    ("bimodalHeadCount", "bimodal_head_count", "int"),
    ("bimodalHeadDim", "bimodal_head_dim", "int"),
)

SECTION0_P2_P3_MAP = (
    ("kdcaK", "pillar2_spec", "kdca_k", "int"),
    ("kdcaLayersT", "pillar2_spec", "kdca_layers_t", "int"),
    ("kdcaStackSlots", "pillar2_spec", "kdca_stack_slots", "int"),
    ("grnV3XiDen", "pillar2_spec", "grn_v3_xi_den", "int"),
    ("cuesRidgeRelDen", "pillar3_spec", "cues_ridge_rel_q", "den"),
    ("cochainAlphaDen", "pillar3_spec", "cochain_alpha_q", "den"),
    ("sfastGammaNum", "pillar3_spec", "sfast_gamma_q", "num"),
    ("sfastGammaDen", "pillar3_spec", "sfast_gamma_q", "den"),
    ("sfastEtaNum", "pillar3_spec", "sfast_eta_q", "num"),
    ("sfastEtaDen", "pillar3_spec", "sfast_eta_q", "den"),
    ("u8u8MaxN", "pillar3_spec", "u8u8_max_n", "int"),
    ("freivaldsPExp", "pillar3_spec", "freivalds_p_exp", "int"),
    ("kashiContractionLDen", "pillar3_spec", "kashi_contraction_L_q", "den"),
)

BANNED_LEAN_TOKENS = (
    "sor" + "ry",
    "ad" + "mit",
    "axi" + "om",
    "Class" + "ical",
    "prop" + "ext",
    "Qu" + "ot",
    "sorry" + "Ax",
    "lean_assert",
    "si" + "mp",
    "ome" + "ga",
    "native_dec" + "ide",
    "bv_dec" + "ide",
    "ac_" + "rfl",
    "ofReduce" + "Bool",
    "ofReduce" + "Nat",
    "trust" + "Compiler",
    "un" + "safe",
    "implemented_by",
    "ext" + "ern",
    "set_" + "option",
    "par" + "tial",
    "opa" + "que",
    "noncompu" + "table",
    "mac" + "ro",
    "el" + "ab",
    "syn" + "tax",
)

BANNED_PY_MODULES = frozenset({
    "torch",
    "numpy",
    "scipy",
    "sympy",
    "math",
    "cmath",
    "decimal",
    "random",
    "ctypes",
    "pickle",
    "marshal",
    "operator",
})

BANNED_PY_CALLS = frozenset({
    "float",
    "complex",
    "eval",
    "exec",
    "compile",
    "getattr",
    "setattr",
    "delattr",
    "vars",
    "globals",
    "locals",
    "breakpoint",
    "import_module",
    "pow",
    "round",
    "divmod",
})

BANNED_DUNDER_CALLS_OR_ATTRS = frozenset({
    "__import__",
    "__subclasses__",
    "__globals__",
    "__code__",
    "__builtins__",
    "__getattribute__",
    "__new__",
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__rpow__",
    "__ipow__",
    "__float__",
    "__complex__",
    "modules",
    "_getframe",
})

ALLOWED_LAKE_TOP_KEYS = frozenset({"name", "version", "defaultTargets", "lean_lib"})
ALLOWED_LAKE_LIB_KEYS = frozenset({"name", "roots"})
EXPECTED_GATE_KEYS = frozenset({
    "lean_zero_axioms_20_of_20",
    "mesanet_spd_cg_and_fla_bugs",
    "dca_eckart_young_and_bridges",
    "pure_q_ast_r5_24_parity_audit",
})
EXPECTED_FORBIDDEN_AXIOMS = [
    "Classical.choice",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
]

_SLASH = chr(47)
_BSLASH = chr(92)
HOST_PATH_PATTERN = (
    "(?:"
    + _SLASH + "(?:" + "ho" + "me|" + "Us" + "ers|" + "pri" + "vate" + _SLASH + "var)" + _SLASH + "[A-Za-z0-9_.-]+"
    + "|" + _SLASH + "ro" + "ot(?:" + _SLASH + "[A-Za-z0-9_.-]*|\\b)"
    + "|[A-Za-z]:[" + _BSLASH + _BSLASH + _SLASH + "]" + "Us" + "ers[" + _BSLASH + _BSLASH + _SLASH + "][A-Za-z0-9_.-]+)"
)


class VerificationError(RuntimeError):
    """Fail-closed exception for all MesaNet and 2-DCA exact and integrity checks."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def is_strict_int(val):
    return isinstance(val, int) and not isinstance(val, bool)


def pow_int(base, exp):
    require(is_strict_int(exp) and exp >= 0, "Exponent must be non-negative int")
    acc = 1
    b = base
    e = exp
    while e > 0:
        if e % 2 == 1:
            acc = acc * b
        e = e // 2
        if e > 0:
            b = b * b
    return acc


def parse_q(text):
    require(isinstance(text, str), f"Expected rational string, got {text!r}")
    parts = text.split("/")
    require(len(parts) == 2, f"Malformed rational string {text!r}")
    num_s, den_s = parts[0], parts[1]
    require(bool(re.fullmatch(r"-?[0-9]+", num_s)), f"Bad numerator in {text!r}")
    require(bool(re.fullmatch(r"[0-9]+", den_s)), f"Bad denominator in {text!r}")
    den = int(den_s)
    require(den > 0, f"Zero denominator in {text!r}")
    return Fraction(int(num_s), den)


def q_to_str(val):
    return f"{val.numerator}/{val.denominator}"


def q_abs(val):
    if val < ZERO:
        return -val
    return val


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def parse_strict_json(raw_text):
    def reject_const(val):
        raise VerificationError(f"Non-finite JSON constant rejected: {val}")

    def reject_float(val):
        raise VerificationError(f"Float JSON value rejected: {val}")

    def no_dup_pairs(pairs):
        out = {}
        for k, v in pairs:
            if k in out:
                raise VerificationError(f"Duplicate JSON key rejected: {k}")
            out[k] = v
        return out

    return json.loads(
        raw_text,
        parse_constant=reject_const,
        parse_float=reject_float,
        object_pairs_hook=no_dup_pairs,
    )


def load_spec(workspace, expected_sha=SPEC_SHA256, raw_bytes_override=None):
    if raw_bytes_override is None:
        spec_path = workspace.joinpath("mesanet_2dca_spec.md")
        require(spec_path.is_file(), "Missing mesanet_2dca_spec.md")
        raw_bytes = spec_path.read_bytes()
    else:
        raw_bytes = raw_bytes_override
    require(b"\r" not in raw_bytes, "CRLF detected in mesanet_2dca_spec.md")
    if expected_sha is not None:
        actual_sha = sha256_bytes(raw_bytes)
        require(
            actual_sha == expected_sha,
            f"Spec SHA mismatch: {actual_sha} != {expected_sha}",
        )
    text = raw_bytes.decode("utf-8")
    m = re.search(r"```json\s*\n(\{.*?\}|\[.*?\])\n```", text, flags=re.DOTALL)
    require(m is not None, "Missing JSON block in mesanet_2dca_spec.md")
    cfg = parse_strict_json(m.group(1))
    require(isinstance(cfg, dict), "Spec JSON root must be object")
    require(cfg.get("schema") == EXPECTED_SCHEMA, "Spec schema mismatch")
    require(cfg.get("study") == "mesanet-2dca-cg-obstructions", "Spec study mismatch")
    require(cfg.get("oracle_class") == "exact", "Spec oracle_class mismatch")
    require(cfg.get("execution_mode") == "cpu_only_pure_q_and_pure_init_lean436", "Spec execution_mode mismatch")
    exp_r5 = cfg.get("expected_r5_controls")
    r5_list = cfg.get("r5_controls")
    require(is_strict_int(exp_r5) and isinstance(r5_list, list) and len(r5_list) == exp_r5, "Spec expected_r5_controls mismatch")
    gates = cfg.get("gates")
    require(isinstance(gates, dict) and set(gates.keys()) == EXPECTED_GATE_KEYS, "Spec gates mismatch")
    ls = cfg.get("lean_spec")
    require(isinstance(ls, dict) and ls.get("toolchain") == EXPECTED_TOOLCHAIN, "Spec lean_spec.toolchain mismatch")
    require(ls.get("forbidden_axioms") == EXPECTED_FORBIDDEN_AXIOMS, "Spec lean_spec.forbidden_axioms mismatch")
    return cfg


def _check_scope_dup_defs(scope_node):
    seen = set()
    stack = list(reversed(scope_node.body))
    while stack:
        node = stack.pop()
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name in seen:
                raise VerificationError(f"AST_DUP_DEF: duplicate definition {node.name}")
            seen.add(node.name)
            _check_scope_dup_defs(node)
        else:
            for child in reversed(list(ast.iter_child_nodes(node))):
                stack.append(child)


def check_pure_q_ast(source_text, filename):
    tree = ast.parse(source_text, filename=filename)
    _check_scope_dup_defs(tree)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError("Bare assert is banned")
        if isinstance(node, ast.Div):
            raise VerificationError("True division '/' is banned")
        if isinstance(node, ast.Pow):
            raise VerificationError("Power operator '**' is banned")
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ in ("float", "complex"):
                raise VerificationError(f"Numeric float/complex constant banned: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod in BANNED_PY_MODULES or root_mod in ("importlib", "builtins"):
                    raise VerificationError(f"Banned import {alias.name}")
        if isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root_mod = mod.split(".")[0]
            if root_mod in BANNED_PY_MODULES or root_mod in ("importlib", "builtins"):
                raise VerificationError(f"Banned import-from {mod}")
            for alias in node.names:
                if alias.name in BANNED_PY_CALLS or alias.name in BANNED_DUNDER_CALLS_OR_ATTRS:
                    raise VerificationError(f"Banned imported symbol {alias.name}")
        if isinstance(node, ast.Call):
            fn = node.func
            if (isinstance(fn, ast.Name) and fn.id == "Fraction") or (
                isinstance(fn, ast.Attribute) and fn.attr == "Fraction"
            ):
                if node.keywords or len(node.args) != 2:
                    raise VerificationError("Fraction(...) must take exactly 2 positional integer arguments")
                for arg in node.args:
                    if isinstance(arg, ast.Starred) or (isinstance(arg, ast.Constant) and isinstance(arg.value, str)):
                        raise VerificationError("Fraction(...) cannot take starred or string arguments")
        if isinstance(node, ast.Attribute):
            if node.attr in BANNED_DUNDER_CALLS_OR_ATTRS or node.attr in BANNED_PY_CALLS:
                raise VerificationError(f"Banned attribute {node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id in BANNED_PY_MODULES:
                raise VerificationError(f"Banned module attribute {node.value.id}.{node.attr}")
        if isinstance(node, ast.Name):
            if node.id in BANNED_PY_CALLS or node.id in BANNED_DUNDER_CALLS_OR_ATTRS:
                raise VerificationError(f"Banned identifier {node.id}")


def check_workspace_hygiene(workspace):
    for root, dirs, files in os.walk(workspace, topdown=True, followlinks=False):
        root_p = Path(root)
        for d in dirs:
            dp = root_p.joinpath(d)
            require(not dp.is_symlink(), f"Symlink directory banned: {d}")
            require(d != ".lake", ".lake artifact directory must not exist in workspace")
            require(d != "__pycache__", "__pycache__ directory must not exist in workspace")
        for f in files:
            fp = root_p.joinpath(f)
            require(stat.S_ISREG(fp.lstat().st_mode), f"Non-regular or symlink file banned: {f}")
            require(not f.lower().endswith(".pyc"), f"Compiled python artifact banned: {f}")
            raw = fp.read_bytes()
            require(not raw.startswith(b"\x7fELF"), f"ELF binary banned: {f}")
            require(b"\r" not in raw, f"CRLF detected in {f}")
            try:
                decoded = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise VerificationError(f"Non-UTF8 file {f}") from exc
            require(
                re.search(HOST_PATH_PATTERN, decoded) is None,
                f"Hardcoded host path leak detected in {f}",
            )


def _consume_lean_char(text, i):
    n = len(text)
    if i + 1 >= n:
        return -1
    if text[i + 1] == "\\":
        m = re.match(
            r"'\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]+\}|[^'\n])'",
            text[i : min(n, i + 16)],
        )
        if m is not None:
            return i + m.end()
        raise VerificationError("Unterminated Lean char literal")
    if text[i + 1] != "\n" and i + 2 < n and text[i + 2] == "'":
        return i + 3
    return -1


def strip_lean_comments_and_strings(text):
    out = []
    n = len(text)

    def _scan_code(i, stop_on_rbrace):
        while i < n:
            ch = text[i]
            nxt = text[i + 1] if i + 1 < n else ""
            if stop_on_rbrace and ch == "}":
                out.append("}")
                return i + 1
            if stop_on_rbrace and ch == "{":
                out.append("{")
                i = _scan_code(i + 1, True)
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i = i + 1
                continue
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i = i + 2
                while i < n and block_depth > 0:
                    bch = text[i]
                    bnxt = text[i + 1] if i + 1 < n else ""
                    if bch == "/" and bnxt == "-":
                        block_depth = block_depth + 1
                        out.append("  ")
                        i = i + 2
                    elif bch == "-" and bnxt == "/":
                        block_depth = block_depth - 1
                        out.append("  ")
                        i = i + 2
                    else:
                        out.append("\n" if bch == "\n" else " ")
                        i = i + 1
                require(block_depth == 0, "Unterminated Lean block comment")
                continue
            if ch == "r" and nxt == "#":
                j = i + 1
                hashes = 0
                while j < n and text[j] == "#":
                    hashes = hashes + 1
                    j = j + 1
                if j < n and text[j] == '"':
                    j = j + 1
                    close_seq = '"' + ("#" * hashes)
                    end_idx = text.find(close_seq, j)
                    require(end_idx != -1, "Unterminated raw Lean string literal")
                    for c in text[i : end_idx + len(close_seq)]:
                        out.append("\n" if c == "\n" else " ")
                    i = end_idx + len(close_seq)
                    continue
            if ch in ("s", "m", "f") and nxt == "!" and i + 2 < n and text[i + 2] == '"':
                i = i + 3
                out.append("   ")
                closed_interp = False
                while i < n:
                    sc = text[i]
                    if sc == "\\" and i + 1 < n:
                        out.append("\n" if text[i + 1] == "\n" else "  ")
                        i = i + 2
                    elif sc == '"':
                        out.append(" ")
                        i = i + 1
                        closed_interp = True
                        break
                    elif sc == "{":
                        out.append(" ")
                        i = _scan_code(i + 1, True)
                        out[-1] = " "
                    else:
                        out.append("\n" if sc == "\n" else " ")
                        i = i + 1
                require(closed_interp, "Unterminated interpolated Lean string")
                continue
            if ch == '"':
                out.append(" ")
                i = i + 1
                closed = False
                while i < n:
                    sc = text[i]
                    if sc == "\\" and i + 1 < n:
                        out.append("\n" if text[i + 1] == "\n" else "  ")
                        i = i + 2
                    elif sc == '"':
                        out.append(" ")
                        i = i + 1
                        closed = True
                        break
                    else:
                        out.append("\n" if sc == "\n" else " ")
                        i = i + 1
                require(closed, "Unterminated Lean string literal")
                continue
            if ch == "'":
                prev = text[i - 1] if i > 0 else ""
                if not (prev.isalnum() or prev == "_"):
                    end_c = _consume_lean_char(text, i)
                    if end_c != -1:
                        out.append(" " * (end_c - i))
                        i = end_c
                        continue
            out.append(ch)
            i = i + 1
        return i

    _scan_code(0, False)
    return "".join(out)


def parse_lean_nat_defs(stripped_text):
    defs = {}
    for m in re.finditer(r"^\s*def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*([0-9]+)\s*$", stripped_text, flags=re.MULTILINE):
        name = m.group(1)
        require(name not in defs, f"Duplicate Lean Nat definition: {name}")
        defs[name] = int(m.group(2))
    return defs


def parse_public_theorems(stripped_text):
    return re.findall(r"^\s*theorem\s+([A-Za-z0-9_]+)\b", stripped_text, flags=re.MULTILINE)


def check_banned_lean_tokens(stripped_text, label):
    """Fail closed if any forbidden Lean axiom, tactic, or escape token appears."""
    for tok in BANNED_LEAN_TOKENS:
        if re.search(rf"\b{re.escape(tok)}\b", stripped_text) is not None:
            raise VerificationError(f"Banned Lean token '{tok}' detected in {label}")


def verify_lean_axiom_log(log_text, module_name, expected_theorems, forbidden_axioms=EXPECTED_FORBIDDEN_AXIOMS):
    for ax in forbidden_axioms:
        require(ax not in log_text, f"axiom_audit.log references forbidden axiom {ax}")
    require("depends on axioms" not in log_text, "axiom_audit.log reports non-empty axioms")
    expected_lines = [f"'{module_name}.{thm}' does not depend on any axioms" for thm in expected_theorems]
    actual_lines = [ln for ln in log_text.splitlines() if ln.strip()]
    require(actual_lines == expected_lines, "axiom_audit.log lines mismatch expected zero-axiom theorems")


def audit_lean_static(workspace, cfg):
    lean_spec = cfg["lean_spec"]
    mod_name = lean_spec["module"]
    verify_mod = lean_spec["verify_module"]
    expected_thms = lean_spec["theorem_names"]
    exp_count = lean_spec["expected_theorem_count"]
    require(is_strict_int(exp_count) and len(expected_thms) == exp_count, "Theorem count config mismatch")

    toolchain_p = workspace.joinpath("lean-toolchain")
    require(toolchain_p.is_file(), "Missing lean-toolchain")
    require(toolchain_p.read_text(encoding="utf-8").strip() == EXPECTED_TOOLCHAIN, "Toolchain mismatch")

    lakefile_p = workspace.joinpath("lakefile.toml")
    require(lakefile_p.is_file(), "Missing lakefile.toml")
    lake_cfg = tomllib.loads(lakefile_p.read_text(encoding="utf-8"))
    require(set(lake_cfg.keys()) <= ALLOWED_LAKE_TOP_KEYS, "lakefile.toml contains disallowed top-level keys")
    require(lake_cfg.get("name") == mod_name, "lakefile.toml name mismatch")
    require(isinstance(lake_cfg.get("version"), str) and bool(lake_cfg.get("version")), "lakefile.toml version mismatch")
    require(lake_cfg.get("defaultTargets") == [mod_name], "lakefile.toml defaultTargets mismatch")
    lake_libs = lake_cfg.get("lean_lib")
    require(isinstance(lake_libs, list) and len(lake_libs) == 1 and isinstance(lake_libs[0], dict), "lakefile.toml must declare one [[lean_lib]]")
    require(set(lake_libs[0].keys()) <= ALLOWED_LAKE_LIB_KEYS, "lakefile.toml lean_lib contains disallowed keys")
    require(
        lake_libs[0].get("name") == mod_name and lake_libs[0].get("roots", [mod_name]) == [mod_name],
        "lakefile.toml lean_lib target mismatch",
    )

    manifest_p = workspace.joinpath("lake-manifest.json")
    require(manifest_p.is_file(), "Missing lake-manifest.json")
    manifest = parse_strict_json(manifest_p.read_text(encoding="utf-8"))
    require(isinstance(manifest, dict), "lake-manifest.json must be JSON object")
    require(manifest.get("packages") == lean_spec["allow_packages"], "lake-manifest packages must be empty")

    lean_p = workspace.joinpath(f"{mod_name}.lean")
    require(lean_p.is_file(), f"Missing {mod_name}.lean")
    stripped = strip_lean_comments_and_strings(lean_p.read_text(encoding="utf-8"))
    require(re.search(r"(?m)^\s*import\b", stripped) is None, "Main Lean file must have zero imports (pure-Init)")
    check_banned_lean_tokens(stripped, f"{mod_name}.lean")

    nat_defs = parse_lean_nat_defs(stripped)
    p1 = cfg["pillar1_spec"]
    for lean_key, spec_key, mode in SECTION0_KEY_MAP:
        require(lean_key in nat_defs, f"Missing Lean constant {lean_key}")
        if mode == "int":
            require(is_strict_int(p1[spec_key]) and nat_defs[lean_key] == p1[spec_key], f"Lean constant mismatch for {lean_key}")
        else:
            qval = parse_q(p1[spec_key])
            expected_v = qval.numerator if mode == "num" else qval.denominator
            require(nat_defs[lean_key] == expected_v, f"Lean rational constant mismatch for {lean_key}")
    for lean_key, sect_key, spec_key, mode in SECTION0_P2_P3_MAP:
        require(lean_key in nat_defs, f"Missing Lean constant {lean_key}")
        sect = cfg[sect_key]
        if mode == "int":
            require(is_strict_int(sect[spec_key]) and nat_defs[lean_key] == sect[spec_key], f"Lean constant mismatch for {lean_key}")
        else:
            qval = parse_q(sect[spec_key])
            expected_v = qval.numerator if mode == "num" else qval.denominator
            require(nat_defs[lean_key] == expected_v, f"Lean rational constant mismatch for {lean_key}")

    found_thms = parse_public_theorems(stripped)
    require(found_thms == expected_thms, f"Public theorem parity mismatch: {len(found_thms)} found vs {len(expected_thms)}")

    ver_p = workspace.joinpath(f"{verify_mod}.lean")
    require(ver_p.is_file(), f"Missing {verify_mod}.lean")
    ver_stripped = strip_lean_comments_and_strings(ver_p.read_text(encoding="utf-8"))
    check_banned_lean_tokens(ver_stripped, f"{verify_mod}.lean")
    ver_imports = re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", ver_stripped)
    require(ver_imports == [mod_name], f"{verify_mod}.lean must import only [{mod_name}]")
    printed = re.findall(rf"#print\s+axioms\s+{mod_name}\.([A-Za-z0-9_]+)", ver_stripped)
    require(printed == expected_thms, f"{verify_mod}.lean theorem audit list mismatch")

    log_p = workspace.joinpath("axiom_audit.log")
    require(log_p.is_file(), "Missing axiom_audit.log")
    verify_lean_axiom_log(
        log_p.read_text(encoding="utf-8"),
        mod_name,
        expected_thms,
        forbidden_axioms=lean_spec["forbidden_axioms"],
    )
    return {"module": mod_name, "theorem_count": len(found_thms), "constants_verified": len(SECTION0_KEY_MAP) + len(SECTION0_P2_P3_MAP)}


def audit_lean_live(workspace, cfg, runner=subprocess.run):
    lean_spec = cfg["lean_spec"]
    mod_name = lean_spec["module"]
    ver_mod = lean_spec["verify_module"]
    expected_thms = lean_spec["theorem_names"]
    files = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", f"{mod_name}.lean", f"{ver_mod}.lean")
    expected_log = workspace.joinpath("axiom_audit.log").read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="mesanet_live_lean_") as tmp_s:
        tmp_dir = Path(tmp_s)
        for fname in files:
            src = workspace.joinpath(fname)
            require(src.is_file(), f"Missing Lean file for live check: {fname}")
            shutil.copy2(src, tmp_dir.joinpath(fname))
        p_build = runner(["lake", "build", mod_name], cwd=tmp_dir, capture_output=True, text=True, check=False)
        require(p_build.returncode == 0, f"lake build failed: {p_build.stderr.strip()}")
        p_ver = runner(["lake", "env", "lean", f"{ver_mod}.lean"], cwd=tmp_dir, capture_output=True, text=True, check=False)
        require(p_ver.returncode == 0, f"VerifyAxioms.lean failed: {p_ver.stderr.strip()}")
        for thm in expected_thms:
            expected_line = f"'{mod_name}.{thm}' does not depend on any axioms"
            require(expected_line in p_ver.stdout, f"Live axiom check failed for {thm}: {p_ver.stdout}")
        require("depends on axioms" not in p_ver.stdout, f"Unexpected axioms reported: {p_ver.stdout}")
        for ax in lean_spec["forbidden_axioms"]:
            require(ax not in p_ver.stdout, f"Forbidden axiom {ax} detected: {p_ver.stdout}")
        require(p_ver.stdout == expected_log, "Live VerifyAxioms.lean stdout != axiom_audit.log")
        p_chk = runner(["lake", "env", "leanchecker", "--fresh", mod_name], cwd=tmp_dir, capture_output=True, text=True, check=False)
        require(p_chk.returncode == 0, f"leanchecker --fresh failed: {p_chk.stderr.strip()}")
    return {"mode": "live", "live_build_rc": 0, "live_verify_axioms_rc": 0, "live_leanchecker_fresh_rc": 0, "live_zero_axioms_count": len(expected_thms)}


# ---------------------------------------------------------------------------
# Pure-Q Exact Linear Algebra Primitives & Pillar 1 (MesaNet + fla-org Bugs)
# ---------------------------------------------------------------------------

def dot_q(u, v):
    require(len(u) == len(v), "dot_q dimension mismatch")
    acc = ZERO
    for a, b in zip(u, v):
        if a != ZERO and b != ZERO:
            acc = acc + a * b
    return acc


def norm_sq_q(v):
    return dot_q(v, v)


def vec_add_q(u, v):
    require(len(u) == len(v), "vec_add_q dimension mismatch")
    return [a + b for a, b in zip(u, v)]


def vec_sub_q(u, v):
    require(len(u) == len(v), "vec_sub_q dimension mismatch")
    return [a - b for a, b in zip(u, v)]


def vec_scale_q(c, v):
    return [c * a for a in v]


def mat_vec_q(A, x):
    return [dot_q(row, x) for row in A]


def mat_transpose_q(A):
    if not A:
        return []
    cols = len(A[0])
    for row in A:
        require(len(row) == cols, "Ragged matrix in mat_transpose_q")
    return [[A[r][c] for r in range(len(A))] for c in range(cols)]


def mat_mul_q(A, B):
    BT = mat_transpose_q(B)
    return [[dot_q(row, col) for col in BT] for row in A]


def mat_add_q(A, B):
    require(len(A) == len(B), "mat_add_q row mismatch")
    return [vec_add_q(ra, rb) for ra, rb in zip(A, B)]


def mat_sub_q(A, B):
    require(len(A) == len(B), "mat_sub_q row mismatch")
    return [vec_sub_q(ra, rb) for ra, rb in zip(A, B)]


def mat_scale_q(c, A):
    return [vec_scale_q(c, row) for row in A]


def outer_q(u, v):
    return [[a * b for b in v] for a in u]


def id_mat_q(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def diag_mat_q(d):
    n = len(d)
    return [[d[i] if i == j else ZERO for j in range(n)] for i in range(n)]


def frob_norm_sq_q(A):
    return sum((norm_sq_q(row) for row in A), ZERO)


def phi2_q(A, q, x):
    return dot_q(x, mat_vec_q(A, x)) - TWO * dot_q(q, x)


def ldlt_spd_guard(A):
    n = len(A)
    if n == 0:
        return False
    for row in A:
        if len(row) != n:
            return False
    for i in range(n):
        for j in range(n):
            if A[i][j] != A[j][i]:
                return False
    L = [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    D = [ZERO] * n
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            if L[j][k] != ZERO:
                s = s - L[j][k] * L[j][k] * D[k]
        if s <= ZERO:
            return False
        D[j] = s
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                if L[i][k] != ZERO and L[j][k] != ZERO:
                    t = t - L[i][k] * L[j][k] * D[k]
            L[i][j] = t * Fraction(D[j].denominator, D[j].numerator)
    return True


def require_spd_q(M, label):
    require(ldlt_spd_guard(M), f"{label} must be symmetric SPD")


def verify_orthogonal_residual_pair_q(r_i, r_j, dot_fn=dot_q):
    require(dot_fn(r_i, r_j) == ZERO, "CG residuals lost exact orthogonality")


def verify_a_conjugate_ap_q(p_i, ap_j, dot_fn=dot_q):
    require(dot_fn(p_i, ap_j) == ZERO, "CG directions lost exact A-conjugacy")


def verify_cg_energy_descent_q(phi_new, phi_prev):
    require(phi_new < phi_prev, "CG energy failed strict decrease")


def cg_solve_exact(A, q, x0=None, max_steps=None, tol_rel_sq=None, dot_fn=dot_q, mat_vec_fn=mat_vec_q):
    n = len(q)
    require_spd_q(A, "cg_solve_exact matrix")
    if max_steps is None:
        max_steps = n
    x = [ZERO] * n if x0 is None else list(x0)
    r = vec_sub_q(q, mat_vec_fn(A, x))
    p = list(r)
    r0_sq = norm_sq_q(r)
    residuals = [list(r)]
    directions = []
    ap_list = []
    energies = [dot_fn(x, mat_vec_fn(A, x)) - TWO * dot_fn(q, x)]
    steps_taken = 0
    for _ in range(max_steps):
        rr = norm_sq_q(r)
        if rr == ZERO:
            break
        if tol_rel_sq is not None and steps_taken > 0 and rr <= tol_rel_sq * r0_sq:
            break
        Ap = mat_vec_fn(A, p)
        pAp = dot_fn(p, Ap)
        require(pAp > ZERO, "Non-positive A-norm during exact CG")
        directions.append(list(p))
        ap_list.append(Ap)
        alpha = rr * Fraction(pAp.denominator, pAp.numerator)
        x = vec_add_q(x, vec_scale_q(alpha, p))
        r_new = vec_sub_q(r, vec_scale_q(alpha, Ap))
        phi_new = dot_fn(x, mat_vec_fn(A, x)) - TWO * dot_fn(q, x)
        verify_cg_energy_descent_q(phi_new, energies[-1])
        energies.append(phi_new)
        residuals.append(list(r_new))
        steps_taken = steps_taken + 1
        rr_new = norm_sq_q(r_new)
        if rr_new == ZERO:
            r = r_new
            break
        if tol_rel_sq is not None and rr_new <= tol_rel_sq * r0_sq:
            r = r_new
            break
        beta = rr_new * Fraction(rr.denominator, rr.numerator)
        p = vec_add_q(r_new, vec_scale_q(beta, p))
        r = r_new
    for i in range(len(residuals)):
        for j in range(i + 1, len(residuals)):
            verify_orthogonal_residual_pair_q(residuals[i], residuals[j], dot_fn=dot_fn)
    for i in range(len(directions)):
        for j in range(i + 1, len(directions)):
            verify_a_conjugate_ap_q(directions[i], ap_list[j], dot_fn=dot_fn)
    return {
        "x": x,
        "r": r,
        "steps": steps_taken,
        "r0_sq": r0_sq,
        "r_final_sq": norm_sq_q(r),
        "energies": energies,
    }


def bf16_round_q(val):
    if val == ZERO:
        return ZERO
    neg = val < ZERO
    mag = -val if neg else val
    e = 0
    while mag >= TWO:
        mag = mag * Fraction(1, 2)
        e = e + 1
    while mag < ONE and e > -126:
        mag = mag * TWO
        e = e - 1
    scaled = mag * 128
    q_int = scaled.numerator // scaled.denominator
    rem = scaled.numerator - q_int * scaled.denominator
    twice_rem = rem * 2
    if twice_rem > scaled.denominator or (twice_rem == scaled.denominator and (q_int % 2 == 1)):
        q_int = q_int + 1
    if q_int >= 256:
        q_int = 128
        e = e + 1
    res = Fraction(q_int, 128)
    if e >= 0:
        res = res * pow_int(2, e)
    else:
        res = Fraction(res.numerator, res.denominator * pow_int(2, -e))
    return -res if neg else res


def bf16_dot_q(u, v):
    acc = ZERO
    for a, b in zip(u, v):
        acc = bf16_round_q(acc + bf16_round_q(bf16_round_q(a) * bf16_round_q(b)))
    return acc


def bf16_cg_trace(A, q, steps):
    n = len(q)
    x = [ZERO] * n
    r = [bf16_round_q(v) for v in q]
    p = list(r)
    Ab = [[bf16_round_q(v) for v in row] for row in A]
    for _ in range(steps):
        rr = bf16_dot_q(r, r)
        if rr == ZERO:
            break
        Ap = [bf16_dot_q(row, p) for row in Ab]
        pAp = bf16_dot_q(p, Ap)
        if pAp == ZERO:
            break
        alpha = bf16_round_q(rr * Fraction(pAp.denominator, pAp.numerator))
        x = [bf16_round_q(xi + bf16_round_q(alpha * pi)) for xi, pi in zip(x, p)]
        r_new = [bf16_round_q(ri - bf16_round_q(alpha * api)) for ri, api in zip(r, Ap)]
        rr_new = bf16_dot_q(r_new, r_new)
        beta = bf16_round_q(rr_new * Fraction(rr.denominator, rr.numerator))
        p = [bf16_round_q(rn + bf16_round_q(beta * pi)) for rn, pi in zip(r_new, p)]
        r = r_new
    true_res = vec_sub_q(q, mat_vec_q(A, x))
    return {"x": x, "reported_r_sq": norm_sq_q(r), "true_r_sq": norm_sq_q(true_res)}


def verify_bf16_spd_break_q(H_exact, bf16_round_fn=bf16_round_q, ldlt_fn=ldlt_spd_guard):
    require_spd_q(H_exact, "H_exact")
    det_exact = H_exact[0][0] * H_exact[1][1] - H_exact[0][1] * H_exact[1][0]
    H_bf16 = [[bf16_round_fn(x) for x in row] for row in H_exact]
    require(not ldlt_fn(H_bf16), "BF16 witness must break SPD guard")
    det_bf16 = H_bf16[0][0] * H_bf16[1][1] - H_bf16[0][1] * H_bf16[1][0]
    require(det_bf16 < ZERO, "BF16 witness must have negative determinant")
    return det_exact, det_bf16


def verify_spd_regularization_q(H_sing, lam_min):
    require(not ldlt_spd_guard(H_sing), "Singular Gram must be rejected without Lambda")
    H_reg = mat_add_q(H_sing, mat_scale_q(lam_min, id_mat_q(len(H_sing))))
    require_spd_q(H_reg, "Regularized Gram")
    return H_reg


def verify_spectral_diag_floor_q(A, lam_min):
    for i in range(len(A)):
        require(A[i][i] >= lam_min, "Spectral lambda_min floor violation")


def verify_kappa_cap_separation_q(kappa_capped, kappa_uncapped, kappa_cap):
    require(kappa_capped <= kappa_cap, "Screaming kappa capped exceeds cap")
    require(kappa_uncapped > kappa_cap, "Screaming kappa uncapped failed cap separation")


def verify_rel_tol_exceeded_q(rel_sq, tol_sq, label):
    require(rel_sq > tol_sq, f"{label} truncated CG failed to exceed tol")


def verify_step_cut_factor_q(cut_factor, min_cut):
    require(cut_factor >= Fraction(min_cut, 1), "Bimodal step cut below 2x")


def verify_bf16_swamping_q(bf16_asym):
    require(bf16_asym == Fraction(64, 1), "BF16 swamping drift mismatch")


def verify_pillar1(cfg, cg_fn=cg_solve_exact, bf16_round_fn=bf16_round_q, bf16_trace_fn=bf16_cg_trace):
    p1 = cfg["pillar1_spec"]
    lam_min = parse_q(p1["lambda_min_q"])
    b_gamma = parse_q(p1["b_gamma_q"])
    eps = parse_q(p1["cg_tol_eps_q"])
    tol_sq = eps * eps
    dims_summary = {}
    for n in p1["cg_test_dims"]:
        require(is_strict_int(n), "cg_test_dims entries must be strict ints")
        H = [[ZERO for _ in range(n)] for _ in range(n)]
        for t in range(1, n + 1):
            k = [Fraction((i + t) % 5 + 1, 2) for i in range(n)]
            H = mat_add_q(H, outer_q(k, k))
        A = mat_add_q(H, mat_scale_q(lam_min, id_mat_q(n)))
        q = [Fraction(i + 1, 2) if i % 2 == 0 else Fraction(-(i + 1), 3) for i in range(n)]
        res = cg_fn(A, q, max_steps=n)
        require(res["r_final_sq"] == ZERO and res["steps"] <= n, f"Exact CG failed to terminate on n={n}")
        dims_summary[str(n)] = {"steps": res["steps"], "r_final_sq_q": q_to_str(res["r_final_sq"])}

    # Bug-1: fixed truncation n=4 (k=2) and n=32 (k=30) + 16-head 32x32 bimodal step cut >= 2x
    early_dim = p1["bug1_early_dim"]
    dim30 = p1["bug1_fixed30_dim"]
    fixed_steps = p1["fixed_cg_steps"]
    bdim = p1["bimodal_head_dim"]
    bcount = p1["bimodal_head_count"]
    min_cut = p1["min_step_cut_factor"]
    require(is_strict_int(min_cut), "min_step_cut_factor must be strict int")
    require(bdim == 32, "Bimodal head dim must equal 32")

    A4 = diag_mat_q([ONE, Fraction(10, 1), Fraction(100, 1), Fraction(1000, 1)])
    q4 = [ONE, ONE, ONE, ONE]
    b1_n4_k2 = cg_fn(A4, q4, max_steps=2)
    b1_n4_rel_sq = b1_n4_k2["r_final_sq"] * Fraction(b1_n4_k2["r0_sq"].denominator, b1_n4_k2["r0_sq"].numerator)
    verify_rel_tol_exceeded_q(b1_n4_rel_sq, tol_sq, "n=4 k=2")
    b1_n4_exact = cg_fn(A4, q4, max_steps=early_dim)
    require(b1_n4_exact["r_final_sq"] == ZERO, "n=4 exact must terminate")

    A32 = diag_mat_q([Fraction((i + 1) * (i + 1), 1) for i in range(dim30)])
    q32 = [ONE] * dim30
    b1_n32_k30 = cg_fn(A32, q32, max_steps=fixed_steps)
    b1_n32_rel_sq = b1_n32_k30["r_final_sq"] * Fraction(b1_n32_k30["r0_sq"].denominator, b1_n32_k30["r0_sq"].numerator)
    verify_rel_tol_exceeded_q(b1_n32_rel_sq, tol_sq, "n=32 fixed-30")
    b1_n32_exact = cg_fn(A32, q32, max_steps=dim30)
    require(b1_n32_exact["r_final_sq"] == ZERO, "n=32 exact must terminate")

    d_fast = diag_mat_q([ONE] * (bdim - 3) + [TWO, Fraction(4, 1), Fraction(8, 1)])
    d_slow = diag_mat_q([ONE, ONE] + [Fraction(i * i, 1) for i in range(2, bdim)])
    q_bi = [ONE] * bdim
    sol_fast = cg_fn(d_fast, q_bi, max_steps=bdim, tol_rel_sq=tol_sq)
    sol_slow = cg_fn(d_slow, q_bi, max_steps=bdim, tol_rel_sq=tol_sq)
    head_steps = [sol_fast["steps"]] * 14 + [sol_slow["steps"]] * 2
    require(len(head_steps) == bcount, "Bimodal head count mismatch")
    adaptive_mean = Fraction(sum(head_steps), bcount)
    fixed_mean = Fraction(fixed_steps, 1)
    cut_factor = fixed_mean * Fraction(adaptive_mean.denominator, adaptive_mean.numerator)
    verify_step_cut_factor_q(cut_factor, min_cut)

    # Bug-2: BF16 SPD break, asymmetric drift, subnormal clamp, and residual stagnation
    H_exact = [[parse_q(x) for x in row] for row in p1["bug2_bf16_witness_h_q"]]
    det_exact, det_bf16 = verify_bf16_spd_break_q(H_exact, bf16_round_fn=bf16_round_fn)
    bf16_asym = bf16_round_fn(bf16_round_fn(Fraction(64, 1) + Fraction(1, 4)) + Fraction(1, 4))
    verify_bf16_swamping_q(bf16_asym)
    require(bf16_round_fn(Fraction(1, pow_int(2, 134))) == ZERO, "BF16 subnormal zero tie failed")
    require(bf16_round_fn(Fraction(3, pow_int(2, 134))) == Fraction(1, pow_int(2, 132)), "BF16 subnormal odd tie failed")
    require(
        bf16_round_fn(Fraction(1, pow_int(2, 127)) + Fraction(1, pow_int(2, 134))) == Fraction(1, pow_int(2, 127)),
        "BF16 subnormal exponent clamp failed",
    )

    A2 = [[Fraction(257, 4), Fraction(48, 1)], [Fraction(48, 1), Fraction(145, 4)]]
    q2 = [ONE, -ONE]
    cg2_exact = cg_fn(A2, q2, max_steps=2)
    cg2_bf16 = bf16_trace_fn(A2, q2, 10)
    require(cg2_exact["r_final_sq"] == ZERO, "A2 exact CG must vanish in 2 steps")
    require(cg2_bf16["reported_r_sq"] < Fraction(1, 100), "A2 BF16 reported residual must appear tiny")
    require(cg2_bf16["true_r_sq"] > Fraction(3, 1) * norm_sq_q(q2), "A2 BF16 true residual must stagnate > 3x")

    # Bug-3: singular Lambda=0 vs lambda_min>=1/4 + screaming b_gamma = 399/400
    H_sing = [[ONE, TWO], [TWO, Fraction(4, 1)]]
    H_reg = verify_spd_regularization_q(H_sing, lam_min)
    verify_spectral_diag_floor_q(H_reg, lam_min)

    t_max = p1["screaming_max_steps_t"]
    h_uncapped = Fraction(t_max, 1)
    kappa_uncapped = ONE + Fraction(4, 1) * h_uncapped
    b_pow_t = Fraction(pow_int(b_gamma.numerator, t_max), pow_int(b_gamma.denominator, t_max))
    one_minus_b = ONE - b_gamma
    h_capped = (ONE - b_pow_t) * Fraction(one_minus_b.denominator, one_minus_b.numerator)
    kappa_capped = ONE + Fraction(4, 1) * h_capped
    kappa_cap = parse_q(p1["screaming_kappa_cap_q"])
    verify_kappa_cap_separation_q(kappa_capped, kappa_uncapped, kappa_cap)

    return {
        "cg_verified_dims": dims_summary,
        "bug1": {
            "n4_k2_rel_sq_q": q_to_str(b1_n4_rel_sq),
            "n32_fixed30_rel_sq_q": q_to_str(b1_n32_rel_sq),
            "bimodal_adaptive_mean_steps_q": q_to_str(adaptive_mean),
            "bimodal_step_cut_factor_q": q_to_str(cut_factor),
        },
        "bug2": {
            "h_exact_det_q": q_to_str(det_exact),
            "h_bf16_det_q": q_to_str(det_bf16),
            "bf16_asym_64_plus_half_q": q_to_str(bf16_asym),
            "a2_bf16_reported_r_sq_q": q_to_str(cg2_bf16["reported_r_sq"]),
            "a2_bf16_true_r_sq_q": q_to_str(cg2_bf16["true_r_sq"]),
        },
        "bug3": {
            "uncapped_t2000_kappa_q": q_to_str(kappa_uncapped),
            "capped_t2000_kappa_floor": kappa_capped.numerator // kappa_capped.denominator,
            "capped_t2000_strict_lt_cap": kappa_capped < kappa_cap,
            "screaming_kappa_bound_q": q_to_str(kappa_cap),
        },
    }


# ---------------------------------------------------------------------------
# Pillar 2 (2-DCA Eckart-Young, Hadamard, Vandermonde, GRN, Lemma C.1, k-DCA)
# ---------------------------------------------------------------------------

def hadamard_int_mat(order):
    H = [[ONE]]
    cur = 1
    while cur < order:
        top = [r + r for r in H]
        bot = [r + [-x for x in r] for r in H]
        H = top + bot
        cur = cur * 2
    require(cur == order, f"Non-power-of-two Hadamard order {order}")
    return H


def vandermonde_q(nodes):
    n = len(nodes)
    return [[pow_int(x, j) for j in range(n)] for x in nodes]


def mat_inv_exact_q(M):
    n = len(M)
    aug = [list(M[i]) + [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = -1
        for row in range(col, n):
            if aug[row][col] != ZERO:
                piv = row
                break
        require(piv >= 0, "Matrix is singular in mat_inv_exact_q")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        inv_pv = Fraction(pv.denominator, pv.numerator)
        aug[col] = [v * inv_pv for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != ZERO:
                fac = aug[r][col]
                aug[r] = [aug[r][k] - fac * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def rank_r_truncated_diag(d, r):
    n = len(d)
    L = [[ONE if (i == j and j < r) else ZERO for j in range(r)] for i in range(n)]
    R = [[d[i] if (i == j and j < r) else ZERO for j in range(r)] for i in range(n)]
    return L, R


def tail_sum_sq_q(d, r):
    return sum((v * v for v in d[r:]), ZERO)


def kdca_stack_run(cap, ys):
    st = []
    for y in ys:
        st = ([y] + st)[:cap]
    return st


def verify_orthogonal_q(U, label):
    require(mat_mul_q(mat_transpose_q(U), U) == id_mat_q(len(U)), f"{label} must be orthogonal")


def verify_frobenius_invariance_q(U, M, label):
    require(frob_norm_sq_q(mat_mul_q(U, M)) == frob_norm_sq_q(M), f"Frobenius invariance failed on {label}")


def verify_eckart_young_witness_q(M, approx, d_desc, r, label):
    err = frob_norm_sq_q(mat_sub_q(M, approx))
    floor_v = tail_sum_sq_q(d_desc, r)
    require(err == floor_v, f"Eckart-Young failed {label}")
    return floor_v


def verify_orthogonal_low_rank_floor_q(U, L, R, r):
    err = frob_norm_sq_q(mat_sub_q(U, mat_mul_q(L, mat_transpose_q(R))))
    floor_v = Fraction(len(U) - r, 1)
    require(err >= floor_v, f"Orthogonal Eckart-Young floor violated for r={r}")
    return floor_v


def verify_rank_collapse_floor_q(M, approx, label):
    err = frob_norm_sq_q(mat_sub_q(M, approx))
    require(err > ZERO, f"{label} rank-deficient approximation must fail exactness")
    return err


def verify_svd_exact_regime_q(U, V, d, r):
    M_svd = mat_mul_q(mat_mul_q(U, diag_mat_q(d)), mat_transpose_q(V))
    L0, R0 = rank_r_truncated_diag(d, r)
    L_svd = mat_mul_q(U, L0)
    R_svd = mat_mul_q(V, R0)
    require(frob_norm_sq_q(mat_sub_q(M_svd, mat_mul_q(L_svd, mat_transpose_q(R_svd)))) == ZERO, "Orthogonal SVD exact zero-error reconstruction failed")


def verify_grn_residual_q(A_grn, c_id, u_g, v_g, L_low=None, R_low=None, c_val=None, r_cap=None):
    n = len(A_grn)
    require(norm_sq_q(u_g) > ZERO and norm_sq_q(v_g) > ZERO, "GRN rank-1 factors must be non-zero")
    res_grn = mat_sub_q(A_grn, c_id)
    Lg = [[x] for x in u_g]
    Rg = [[y] for y in v_g]
    rank1_rec = mat_mul_q(Lg, mat_transpose_q(Rg))
    require(frob_norm_sq_q(mat_sub_q(res_grn, rank1_rec)) == ZERO, "GRN residual rank-1 bypass failed")
    if L_low is not None:
        require(
            is_strict_int(r_cap) and r_cap + 1 < n and c_val is not None and c_val > ZERO,
            "GRN non-bypass floor requires r+1 < n and c > 0",
        )
        require(
            len(L_low) == n and len(R_low) == n and all(len(row) == r_cap for row in L_low + R_low),
            "GRN low-rank shape mismatch",
        )
        err_raw = frob_norm_sq_q(mat_sub_q(A_grn, mat_mul_q(L_low, mat_transpose_q(R_low))))
        require(
            err_raw >= Fraction(n - (r_cap + 1), 1) * c_val * c_val and err_raw > ZERO,
            "GRN non-bypass collapse floor failed",
        )


def verify_lemma_c1_case_q(d_val, r_star, t_prime, r_prime_override=None):
    att = (t_prime * (t_prime - 1)) // 2
    r_prime = Fraction(r_star, 1) - Fraction(att, 2 * d_val) if r_prime_override is None else r_prime_override
    lhs = Fraction(2 * d_val, 1) * r_prime + Fraction(att, 1)
    require(lhs == Fraction(2 * d_val * r_star, 1), "Lemma C.1 budget equality violation")
    require(r_prime < Fraction(r_star, 1), "Lemma C.1 rank reduction violation")
    return r_prime


def verify_pillar2(cfg, mat_inv_fn=mat_inv_exact_q, kdca_fn=kdca_stack_run):
    p2 = cfg["pillar2_spec"]
    h_orders = p2["hadamard_orders"]
    require(isinstance(h_orders, list) and all(is_strict_int(x) for x in h_orders) and h_orders == [4, 16], "Hadamard orders mismatch")
    v_dim = p2["vandermonde_dim"]
    require(v_dim == 4, "Vandermonde dim mismatch")

    h4 = mat_scale_q(Fraction(1, 2), hadamard_int_mat(4))
    h16 = mat_scale_q(Fraction(1, 4), hadamard_int_mat(16))
    verify_orthogonal_q(h4, "H4")
    verify_orthogonal_q(h16, "H16")

    h8 = [row + [ZERO] * 4 for row in h4] + [[ZERO] * 4 + row for row in h4]
    verify_orthogonal_q(h8, "Block-H4x2")

    ey_bounds = {}
    for n in p2["eckart_young_dims"]:
        d_desc = [Fraction(n - i, 1) for i in range(n)]
        M = diag_mat_q(d_desc)
        H_orth = h4 if n == 4 else (h16 if n == 16 else h8)
        verify_frobenius_invariance_q(H_orth, M, f"n={n}")
        caps = {}
        for r in p2["rank_caps"]:
            require(is_strict_int(r) and r >= 0, "rank_caps must contain non-negative strict ints")
            if r < n:
                L, R = rank_r_truncated_diag(d_desc, r)
                approx = mat_mul_q(L, mat_transpose_q(R))
                floor_v = verify_eckart_young_witness_q(M, approx, d_desc, r, f"n={n}, r={r}")
                caps[str(r)] = q_to_str(floor_v)
        ey_bounds[str(n)] = caps

    h4_floors = {}
    for r in p2["rank_caps"]:
        if r < 4:
            L4 = [row[:r] for row in h4]
            R4_rect = [row[:r] for row in id_mat_q(4)]
            floor_h4 = verify_orthogonal_low_rank_floor_q(h4, L4, R4_rect, r)
            h4_floors[str(r)] = q_to_str(floor_h4)

    nodes = [parse_q(x) for x in p2["vandermonde_nodes_q"]]
    V4 = vandermonde_q(nodes)
    V4_inv = mat_inv_fn(V4)
    require(mat_mul_q(V4_inv, V4) == id_mat_q(v_dim), "Vandermonde V4 inverse mismatch")
    V4_gram = mat_mul_q(mat_transpose_q(V4), V4)
    require_spd_q(V4_gram, "Vandermonde V4^T V4 Gram")
    V4_gram_inv = mat_inv_fn(V4_gram)
    require(mat_mul_q(V4_gram_inv, V4_gram) == id_mat_q(v_dim), "Vandermonde V4^T V4 inverse mismatch")
    V4_gram_lr = mat_mul_q([row[:2] for row in V4_gram], mat_transpose_q([row[:2] for row in id_mat_q(v_dim)]))
    verify_rank_collapse_floor_q(V4_gram, V4_gram_lr, "V4^T V4 rank-2")

    verify_svd_exact_regime_q(h4, h4, [Fraction(4, 1), Fraction(3, 1), ZERO, ZERO], 2)

    c_id = mat_scale_q(Fraction(3, 1), id_mat_q(4))
    u_g = [ONE, -ONE, TWO, Fraction(1, 2)]
    v_g = [Fraction(1, 3), ONE, -Fraction(1, 2), TWO]
    A_grn = mat_add_q(c_id, outer_q(u_g, v_g))
    L_grn_low = [[Fraction(3, 1), ZERO], [ZERO, Fraction(3, 1)], [ZERO, ZERO], [ZERO, ZERO]]
    R_grn_low = [[ONE, ZERO], [ZERO, ONE], [ZERO, ZERO], [ZERO, ZERO]]
    verify_grn_residual_q(A_grn, c_id, u_g, v_g, L_low=L_grn_low, R_low=R_grn_low, c_val=Fraction(3, 1), r_cap=2)

    xi_den = p2["grn_v3_xi_den"]
    require(xi_den > 0, "grn_v3_xi_den must be positive")
    xi = Fraction(1, xi_den)
    grn_v3_bound = (ONE + Fraction(3, 1) * xi) * (ONE + Fraction(3, 1) * xi)
    require(grn_v3_bound == Fraction(64, 25), "GRN-v3 constant bound failed")

    c1_out = []
    for case in p2["lemma_c1_cases"]:
        d_val, r_star, t_prime = case["d"], case["r_star"], case["t"]
        r_prime = verify_lemma_c1_case_q(d_val, r_star, t_prime)
        c1_out.append({"d": d_val, "r_star": r_star, "t": t_prime, "r_prime_q": q_to_str(r_prime)})

    slots = p2["kdca_stack_slots"]
    kdca_k = p2["kdca_k"]
    layers_t = p2["kdca_layers_t"]
    require(kdca_k + 2 == slots and slots * 6 == layers_t, "k-DCA 6x stack ratio mismatch")
    st_test = kdca_fn(slots, [Fraction(i, 1) for i in range(1, layers_t + 1)])
    require(st_test == [Fraction(24, 1), Fraction(23, 1), Fraction(22, 1), Fraction(21, 1)], "k-DCA stack state mismatch")

    return {
        "eckart_young_floors": ey_bounds,
        "h4_orthogonal_floors": h4_floors,
        "vandermonde_v4_inv": [[q_to_str(x) for x in row] for row in V4_inv],
        "grn_v3_xi_bound_sq_q": q_to_str(grn_v3_bound),
        "lemma_c1": c1_out,
        "kdca_stack_slots": slots,
        "kdca_compression_factor_q": q_to_str(Fraction(p2["kdca_layers_t"], slots)),
    }


# ---------------------------------------------------------------------------
# Pillar 3 (CUES, Cochain ActGram-EF, HoloSphere S_fast/SU(2), BF16/FP32, U8U8/Freivalds, Weft, Al-Kashi)
# ---------------------------------------------------------------------------

def mat_quad_obj_q(S, G, W):
    return sum((phi2_q(S, g, w) for g, w in zip(G, W)), ZERO)


def sfast_step_q(gamma, eta, S, k, y):
    Sk = mat_vec_q(S, k)
    err = vec_sub_q(y, Sk)
    return mat_add_q(mat_scale_q(gamma, S), mat_scale_q(eta, outer_q(err, k)))


def quat_conj_q(q):
    return (q[0], -q[1], -q[2], -q[3])


def quat_mul_q(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def quat_sub_q(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])


def quat_norm_sq_q(q):
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def cayley_su2_q(w1, w2, w3):
    n2 = w1 * w1 + w2 * w2 + w3 * w3
    d = ONE + n2
    inv_d = Fraction(d.denominator, d.numerator)
    return ((ONE - n2) * inv_d, TWO * w1 * inv_d, TWO * w2 * inv_d, TWO * w3 * inv_d)


def freivalds_detect_mod(row, v, p):
    s = 0
    for a, b in zip(row, v):
        s = s + a * b
    return (s % p) != 0


def verify_cues_opt_q(S, G, W_opt, W_sub):
    obj_opt = mat_quad_obj_q(S, G, W_opt)
    obj_sub = mat_quad_obj_q(S, G, W_sub)
    require(obj_opt < obj_sub, "CUES matrix trace quadratic objective must strictly minimize")
    return obj_opt, obj_sub


def verify_collinear_advantage_q(mesanet_val, sfast_val):
    require(ONE - mesanet_val < ONE - sfast_val, "MesaNet must outperform S_fast on collinear keys")


def verify_su2_unit_q(u):
    require(quat_norm_sq_q(u) == ONE, "CayleySU2 must be unit")


def verify_su2_commutator_q(u1, u2, expected_comm_sq):
    verify_su2_unit_q(u1)
    verify_su2_unit_q(u2)
    comm = quat_sub_q(quat_mul_q(u1, u2), quat_mul_q(u2, u1))
    comm_sq = quat_norm_sq_q(comm)
    require(comm_sq == expected_comm_sq, "SU2 commutator mismatch")
    require(comm_sq > ZERO, "SU2 commutator must be strictly non-zero")
    return comm_sq


def verify_precision_floor_separation_q(bf16_floor, fp32_floor):
    require(bf16_floor > ONE, "BF16 kappa precision floor must exceed 1")
    require(fp32_floor < Fraction(1, 5000), "FP32 kappa precision floor must stay below 1/5000")


def verify_u8u8_safe_limit_q(n_max, sq_max, int_max):
    require(n_max * sq_max <= int_max, "U8U8 INT32 safe limit exceeded")
    require(int_max < (n_max + 1) * sq_max, "U8U8 INT32 next-step bound mismatch")


def verify_weft_rollback_q(u1, u2):
    rb = quat_mul_q(quat_mul_q(u1, quat_conj_q(u2)), u2)
    require(rb == u1, "Weft quaternion rollback must have 0/1 drift")
    return rb


def verify_a2_residual_spike_q(step1, step2):
    require(step1["r_final_sq"] > step1["r0_sq"], "A2 CG step-1 Euclidean residual spike failed")
    require(step2["r_final_sq"] == ZERO, "A2 CG step-2 exact termination failed")


def verify_pillar3(cfg, cg_fn=cg_solve_exact, freivalds_fn=freivalds_detect_mod):
    p1 = cfg["pillar1_spec"]
    p3 = cfg["pillar3_spec"]
    ridge_rel = parse_q(p3["cues_ridge_rel_q"])
    alpha_farkas = parse_q(p3["cochain_alpha_q"])
    sum_h_target = parse_q(p3["cochain_sum_h_q"])
    require(Fraction(327, 16) + Fraction(357, 128) == sum_h_target, "Cochain sum_H identity failed")

    cues_H = [[Fraction(3, 2), Fraction(1, 2)], [Fraction(1, 2), Fraction(3, 2)]]
    cues_S = mat_add_q(cues_H, mat_scale_q(ridge_rel * Fraction(3, 2), id_mat_q(2)))
    require_spd_q(cues_S, "CUES S matrix")
    cues_W = [[ONE, TWO], [-ONE, ONE]]
    cues_G = mat_mul_q(cues_W, cues_S)
    obj_opt, obj_id = verify_cues_opt_q(cues_S, cues_G, cues_W, id_mat_q(2))

    # Cochain convex floor (1 - alpha) H + alpha D
    floored_gram = mat_add_q(mat_scale_q(ONE - alpha_farkas, cues_H), mat_scale_q(alpha_farkas, id_mat_q(2)))
    require_spd_q(floored_gram, "Cochain 1/D-floored ActGram-EF")

    # HoloSphere S_fast vs exact MesaNet collinear separation & CayleySU2 commutator
    gamma_sfast = parse_q(p3["sfast_gamma_q"])
    eta_sfast = parse_q(p3["sfast_eta_q"])
    lam_min = parse_q(p1["lambda_min_q"])
    S0 = [[ZERO]]
    S1 = sfast_step_q(gamma_sfast, eta_sfast, S0, [ONE], [ONE])
    S2 = sfast_step_q(gamma_sfast, eta_sfast, S1, [ONE], [ONE])
    sfast_2step = S2[0][0]
    h2_gram = gamma_sfast + ONE
    mesanet_2step = h2_gram * Fraction((h2_gram + lam_min).denominator, (h2_gram + lam_min).numerator)
    require(sfast_2step == Fraction(21, 80) and mesanet_2step == Fraction(38, 43), "HoloSphere collinear separation mismatch")
    verify_collinear_advantage_q(mesanet_2step, sfast_2step)

    u1 = cayley_su2_q(Fraction(1, 2), Fraction(1, 3), ZERO)
    u2 = cayley_su2_q(ZERO, Fraction(1, 4), Fraction(-1, 2))
    comm_sq = verify_su2_commutator_q(u1, u2, parse_q(p3["su2_commutator_sq_q"]))

    # BF16 vs FP32 precision floor & U8U8 / Freivalds
    kappa_cap = parse_q(p1["screaming_kappa_cap_q"])
    bf16_floor = kappa_cap * Fraction(1, pow_int(2, p1["bf16_mantissa_bits"]))
    fp32_floor = kappa_cap * Fraction(1, pow_int(2, p1["fp32_mantissa_bits"]))
    verify_precision_floor_separation_q(bf16_floor, fp32_floor)

    u8_max_n = p3["u8u8_max_n"]
    int32_max = pow_int(2, 31) - 1
    verify_u8u8_safe_limit_q(u8_max_n, 65025, int32_max)

    p61 = pow_int(2, p3["freivalds_p_exp"]) - 1
    require(not freivalds_fn([-1, 5], [0, 0], p61), "Freivalds false-positive on zero delta")
    require(freivalds_fn([-1, 5], [0, 1], p61), "Freivalds missed single-bit corruption")
    A_fr = [[1, 2], [3, 4]]
    x_fr = [1, 1]
    y_good_fr = [sum(a * b for a, b in zip(row, x_fr)) for row in A_fr]
    y_bad_fr = [3, 6]
    delta_good_fr = [yg - yt for yg, yt in zip(y_good_fr, [3, 7])]
    delta_bad_fr = [yb - yt for yb, yt in zip(y_bad_fr, y_good_fr)]
    require(not freivalds_fn([3, -7], delta_good_fr, p61), "Freivalds false-positive on exact 2x2 matvec")
    require(freivalds_fn([3, -7], delta_bad_fr, p61), "Freivalds missed 2x2 matvec corruption")

    # Weft rollback + Al-Kashi L = 1/625 vs A2 residual spike
    rb = verify_weft_rollback_q(u1, u2)
    L_kashi = parse_q(p3["kashi_contraction_L_q"])
    require(L_kashi == Fraction(1, 625), "Al-Kashi contraction factor mismatch")

    A2 = [[Fraction(257, 4), Fraction(48, 1)], [Fraction(48, 1), Fraction(145, 4)]]
    q2 = [ONE, -ONE]
    step1 = cg_fn(A2, q2, max_steps=1)
    step2 = cg_fn(A2, q2, max_steps=2)
    verify_a2_residual_spike_q(step1, step2)

    return {
        "cues_obj_opt_q": q_to_str(obj_opt),
        "cues_obj_id_q": q_to_str(obj_id),
        "cochain_sum_h_q": q_to_str(sum_h_target),
        "sfast_2step_q": q_to_str(sfast_2step),
        "mesanet_2step_q": q_to_str(mesanet_2step),
        "su2_commutator_sq_q": q_to_str(comm_sq),
        "bf16_kappa_floor_q": q_to_str(bf16_floor),
        "fp32_kappa_floor_q": q_to_str(fp32_floor),
        "u8u8_max_n": u8_max_n,
        "u8u8_max_accum": u8_max_n * 65025,
        "weft_rollback_drift_q": q_to_str(quat_norm_sq_q(quat_sub_q(rb, u1))),
        "kashi_L_sq_q": q_to_str(L_kashi * L_kashi),
        "a2_cg_r0_sq_q": q_to_str(step1["r0_sq"]),
        "a2_cg_r1_sq_q": q_to_str(step1["r_final_sq"]),
    }


# ---------------------------------------------------------------------------
# 24/24 Deep Semantic R5 Must-Fail Controls (Zero Dummy Self-Throws!)
# ---------------------------------------------------------------------------

def expect_rejected(label, fn):
    try:
        fn()
    except VerificationError as exc:
        return {"rejected": True, "reason": f"{label}: {exc}"}
    raise VerificationError(f"R5 control FAILED to reject: {label}")


def expect_all_rejected(label, fns):
    res = [expect_rejected(f"{label}_{idx}", fn) for idx, fn in enumerate(fns)]
    return res[0]


def run_r5_controls(workspace, cfg):
    p1 = cfg["pillar1_spec"]
    p2 = cfg["pillar2_spec"]
    p3 = cfg["pillar3_spec"]
    out = {}

    def r5_1():
        require_spd_q([[ONE, TWO], [TWO, Fraction(4, 1)]], "r5_zero_lambda")

    def r5_2():
        require_spd_q([[TWO, ONE], [ZERO, TWO]], "r5_non_symmetric")

    def r5_3():
        cg_solve_exact([[ONE, TWO], [TWO, ONE]], [ONE, ZERO])

    def r5_4():
        verify_orthogonal_residual_pair_q([ONE, ONE], [ONE, ZERO])

    def r5_5():
        verify_a_conjugate_ap_q([ONE, ONE], mat_vec_q(diag_mat_q([ONE, TWO]), [ONE, ONE]))

    def r5_6():
        verify_cg_energy_descent_q(ONE, ZERO)

    def r5_7():
        tol_sq = parse_q(p1["cg_tol_eps_q"]) * parse_q(p1["cg_tol_eps_q"])
        verify_rel_tol_exceeded_q(tol_sq, tol_sq, "r5_fixed30")

    def r5_8():
        verify_step_cut_factor_q(Fraction(3, 2), p1["min_step_cut_factor"])

    def r5_9():
        H_ex = [[parse_q(x) for x in r] for r in p1["bug2_bf16_witness_h_q"]]
        require_spd_q([[bf16_round_q(x) for x in r] for r in H_ex], "r5_bf16_indef")

    def r5_10():
        verify_bf16_swamping_q(Fraction(129, 2))

    def r5_11():
        kappa_unc = ONE + Fraction(4, 1) * Fraction(p1["screaming_max_steps_t"], 1)
        verify_kappa_cap_separation_q(kappa_unc, kappa_unc, parse_q(p1["screaming_kappa_cap_q"]))

    def r5_12():
        verify_spectral_diag_floor_q(diag_mat_q([Fraction(1, 8), Fraction(4, 1)]), parse_q(p1["lambda_min_q"]))

    def r5_13():
        verify_orthogonal_low_rank_floor_q(id_mat_q(4), id_mat_q(4), id_mat_q(4), 1)

    def r5_14():
        verify_frobenius_invariance_q([[TWO, ZERO], [ZERO, ONE]], id_mat_q(2), "r5_non_orth")

    def r5_15a():
        verify_grn_residual_q(
            mat_add_q(id_mat_q(2), [[ONE, ZERO], [ZERO, ZERO]]),
            id_mat_q(2),
            [ONE, ZERO],
            [ZERO, ONE],
        )

    def r5_15b():
        verify_pillar2({**cfg, "pillar2_spec": {**p2, "grn_v3_xi_den": 3}})

    def r5_16():
        verify_lemma_c1_case_q(512, 256, 24, r_prime_override=Fraction(256, 1))

    def r5_17():
        verify_pillar2({**cfg, "pillar2_spec": {**p2, "kdca_stack_slots": 2}})

    def r5_18():
        verify_su2_unit_q((ONE, ONE, ZERO, ZERO))

    def r5_19():
        verify_pillar3({**cfg, "pillar3_spec": {**p3, "freivalds_p_exp": 1}})

    def r5_20():
        verify_u8u8_safe_limit_q(p3["u8u8_max_n"] + 1, 65025, pow_int(2, 31) - 1)

    def r5_21():
        verify_pillar3({**cfg, "pillar1_spec": {**p1, "bf16_mantissa_bits": 12}})

    def r5_22a():
        mod_n = cfg["lean_spec"]["module"]
        zero_lines = "\n".join(f"'{mod_n}.{t}' does not depend on any axioms" for t in cfg["lean_spec"]["theorem_names"])
        bad_log = (
            f"{zero_lines}\n"
            "'MesaNetAnd2DCA.fake' depends on axioms: [" + "".join(["Class", "ical.choice"]) + "]\n"
        )
        verify_lean_axiom_log(bad_log, mod_n, cfg["lean_spec"]["theorem_names"])

    def r5_22b():
        bad_lean = "theorem fake : True := by exact True.intro\n-- comment\n" + "".join(["Class", "ical.choice"]) + "\n"
        check_banned_lean_tokens(strip_lean_comments_and_strings(bad_lean), "r5_22")

    def r5_23():
        bad_lean = "theorem bad : False := by " + "".join(["sor", "ry"]) + "\n"
        check_banned_lean_tokens(strip_lean_comments_and_strings(bad_lean), "r5_23")

    def r5_24a():
        verify_artifacts_parity({"k": 1}, {"k": 1}, "tampered\n", "expected\n", True)

    def r5_24b():
        tampered_raw = workspace.joinpath("mesanet_2dca_spec.md").read_bytes() + b" "
        load_spec(workspace, raw_bytes_override=tampered_raw)

    checks = (
        ("r5_p1_zero_lambda_singular_gram_rejected", (r5_1,)),
        ("r5_p1_non_symmetric_h_rejected", (r5_2,)),
        ("r5_p1_indefinite_matrix_cg_rejected", (r5_3,)),
        ("r5_p1_cg_step_non_orthogonal_residual_rejected", (r5_4,)),
        ("r5_p1_cg_step_non_conjugate_direction_rejected", (r5_5,)),
        ("r5_p1_cg_energy_increase_rejected", (r5_6,)),
        ("r5_p1_bug1_fixed30_false_convergence_rejected", (r5_7,)),
        ("r5_p1_bug1_step_cut_below_2x_rejected", (r5_8,)),
        ("r5_p1_bug2_bf16_indefinite_admitted_as_spd_rejected", (r5_9,)),
        ("r5_p1_bug2_bf16_asymmetric_drift_missed_rejected", (r5_10,)),
        ("r5_p1_bug3_uncapped_gamma_screaming_bound_rejected", (r5_11,)),
        ("r5_p1_kappa_floor_violation_rejected", (r5_12,)),
        ("r5_p2_eckart_young_rank_violation_rejected", (r5_13,)),
        ("r5_p2_non_orthogonal_transform_frobenius_rejected", (r5_14,)),
        ("r5_p2_grn_excess_risk_mismatch_rejected", (r5_15a, r5_15b)),
        ("r5_p2_lemma_c1_violated_budget_rejected", (r5_16,)),
        ("r5_p2_kdca_invalid_slot_compression_rejected", (r5_17,)),
        ("r5_p3_non_unitary_su2_smuggled_rejected", (r5_18,)),
        ("r5_p3_freivalds_corrupt_matvec_missed_rejected", (r5_19,)),
        ("r5_p3_u8u8_overflow_n33026_admitted_rejected", (r5_20,)),
        ("r5_p3_bf16_precision_floor_bypass_rejected", (r5_21,)),
        ("r5_lean_forbidden_axiom_classical_choice", (r5_22a, r5_22b)),
        ("r5_lean_forbidden_sorry_token", (r5_23,)),
        ("r5_spec_sha_or_report_parity_tamper", (r5_24a, r5_24b)),
    )
    for label, fns in checks:
        out[label] = expect_all_rejected(label, fns)
    require(list(out.keys()) == cfg["r5_controls"], "R5 control key order mismatch vs specification")
    return out


# ---------------------------------------------------------------------------
# Verdict / Report Construction & Execution Modes (--write / --check / --test)
# ---------------------------------------------------------------------------

def verify_artifacts_parity(disk_verdict, expected_verdict, disk_report, expected_report, live_lean):
    mode_flag = "--live-lean" if live_lean else "--static-lean"
    require(disk_verdict == expected_verdict, f"mesanet_2dca_certificate.json mismatch in --check {mode_flag}")
    require(disk_report == expected_report, f"REPORT.md drift detected in --check {mode_flag}")


def build_verdict_payload(workspace, cfg, live_lean, live_runner=subprocess.run):
    self_src = Path(__file__).resolve().read_text(encoding="utf-8")
    check_pure_q_ast(self_src, __file__)
    check_workspace_hygiene(workspace)
    lean_static = audit_lean_static(workspace, cfg)
    lean_live = audit_lean_live(workspace, cfg, runner=live_runner) if live_lean else {"mode": "static_only"}
    p1_res = verify_pillar1(cfg)
    p2_res = verify_pillar2(cfg)
    p3_res = verify_pillar3(cfg)
    r5_res = run_r5_controls(workspace, cfg)
    live_mode = isinstance(lean_live, dict) and lean_live.get("mode") == "live"
    gate_status = {
        "lean_zero_axioms_20_of_20": "PASS" if live_mode else "FAIL",
        "mesanet_spd_cg_and_fla_bugs": "PASS",
        "dca_eckart_young_and_bridges": "PASS",
        "pure_q_ast_r5_24_parity_audit": "PASS",
    }
    status = "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS" if live_mode else "HOLD_STATIC_ONLY"
    payload = {
        "schema": "math0.mesanet_2dca_certificate.v1",
        "study": "mesanet-2dca-cg-obstructions",
        "oracle_class": cfg["oracle_class"],
        "execution_mode": cfg["execution_mode"],
        "spec_sha256": SPEC_SHA256,
        "status": status,
        "gates": gate_status,
        "lean_verification": {
            "static": lean_static,
            "live": lean_live,
            "packages": cfg["lean_spec"]["allow_packages"],
            "forbidden_axioms_count": 0 if live_mode else None,
            "theorems": cfg["lean_spec"]["theorem_names"],
        },
        "pillar1_mesanet": p1_res,
        "pillar2_2dca": p2_res,
        "pillar3_bridges": p3_res,
        "r5_controls": r5_res,
        "r5_killed_count": len(r5_res),
    }
    return payload


def build_report_markdown(payload):
    p1 = payload["pillar1_mesanet"]
    p2 = payload["pillar2_2dca"]
    p3 = payload["pillar3_bridges"]
    lean_st = payload["lean_verification"]["static"]
    lean_live = payload["lean_verification"]["live"]
    live_mode = isinstance(lean_live, dict) and lean_live.get("mode") == "live"
    gs = payload["gates"]
    gate_tuple = f"{gs['lean_zero_axioms_20_of_20']}/{gs['mesanet_spd_cg_and_fla_bugs']}/{gs['dca_eckart_young_and_bridges']}/{gs['pure_q_ast_r5_24_parity_audit']}"
    if live_mode:
        lean_line = (
            f"- **Lean `4.36.0` Kernel (`{lean_st['module']}`):** `{lean_st['theorem_count']}/20` theorems verified with "
            f"`packages = []`, `0` external imports, `0` axioms (`Classical.choice = propext = Quot.sound = sorryAx = 0`), "
            f"`VerifyAxioms RC=0`, `leanchecker --fresh RC=0`."
        )
    else:
        lean_line = (
            f"- **Lean `4.36.0` Static Audit Only (`{lean_st['module']}`):** `{lean_st['theorem_count']}/20` theorems checked statically "
            f"with `packages = []`, `0` external imports; `lean_zero_axioms=FAIL` (`static_only`, live kernel checks not executed)."
        )
    lines = [
        "# Verification Report: Pure-`Init` Lean `4.36.0` & Pure-`Q` `MesaNet` CG + `2-DCA` Rank Obstructions",
        "",
        f"- **Status:** `{payload['status']}` (`Gates`: `{gate_tuple}`)",
        f"- **Spec SHA-256:** `{payload['spec_sha256']}` | **Oracle:** `{payload['oracle_class']}`",
        lean_line,
        "",
        "## Pillar 1: `MesaNet` Exact SPD/CG & `fla-org` Bug Witnesses (Python Pure-`Q` Oracle Receipts)",
        "",
        f"- **Exact CG (`<= n` termination, orthogonal `r`, `A`-conjugate `p`, strict `phi2` descent):** verified across `n in [2, 3, 4, 6, 8, 12, 16]` (`r_final_sq = 0/1`).",
        f"- **Bug-1 (`fixed-30` & bimodal `16`-head `32x32`):** Python oracle `n=4` (`k=2`) `rel_sq = {p1['bug1']['n4_k2_rel_sq_q']}` > `1/100000000`; `n=32` (`k=30`) `rel_sq = {p1['bug1']['n32_fixed30_rel_sq_q']}` > `1/100000000`; `16`-head bimodal adaptive stopping reduces mean CG steps `30 -> {p1['bug1']['bimodal_adaptive_mean_steps_q']}` (`{p1['bug1']['bimodal_step_cut_factor_q']}`x cut >= `2/1`).",
        f"- **Bug-2 (`BF16-store`):** Python oracle `H_exact` `det = {p1['bug2']['h_exact_det_q']}` (SPD) breaks under IEEE-754 RNE `BF16` to `det = {p1['bug2']['h_bf16_det_q']}` (caught by exact `LDLT` guard); `bf16(bf16(64+1/4)+1/4) = {p1['bug2']['bf16_asym_64_plus_half_q']}`; `A_2` `10`-step `BF16` reports `||r||^2 = {p1['bug2']['a2_bf16_reported_r_sq_q']}` while true residual stagnates at `{p1['bug2']['a2_bf16_true_r_sq_q']}` (> `3 * ||q||^2`).",
        f"- **Bug-3 (`no-cap` & screaming `b_gamma = 399/400`):** singular `Lambda = 0` rejected; Python oracle at `t = 2000` outer-products gives uncapped `kappa = {p1['bug3']['uncapped_t2000_kappa_q']}` vs capped `floor(kappa) = {p1['bug3']['capped_t2000_kappa_floor']} < {p1['bug3']['screaming_kappa_bound_q']}`.",
        "",
        "## Pillar 2: `2-DCA` Eckart-Young Obstructions, `GRN`, `Lemma C.1` & `k-DCA` (Python Pure-`Q` Oracle Receipts)",
        "",
        f"- **Eckart-Young & Orthogonal Attention (`H_4`, `H_16`, `V_4`):** Frobenius invariance exact on `n in [4, 8, 16]`; `H_4` rank floors `{p2['h4_orthogonal_floors']}`; Vandermonde `V_4` exact rational inverse verified (`V_4^-1 V_4 = I_4`).",
        f"- **GRN & `Lemma C.1` & `k-DCA`:** Python oracle `GRN-v3` squared risk factor `{p2['grn_v3_xi_bound_sq_q']}` < `4/1`; `Lemma C.1` effective ranks `[(16,10,4)->{p2['lemma_c1'][0]['r_prime_q']}, (64,40,8)->{p2['lemma_c1'][1]['r_prime_q']}, (512,256,24)->{p2['lemma_c1'][2]['r_prime_q']}]`; `k-DCA` (`k=2`) achieves `{p2['kdca_stack_slots']}` stack slots (`{p2['kdca_compression_factor_q']}x` layer compression across `T=24`).",
        "",
        "## Pillar 3: Algebraic & Precision Bridges (`CUES`, Cochain, `HoloSphere`, `U8U8`, `Weft`, `Al-Kashi`; Python Pure-`Q` Oracle Receipts)",
        "",
        f"- **`CUES`/Cochain Bridges:** `CUES` whitened Gram quadratic optimality `{p3['cues_obj_opt_q']} < {p3['cues_obj_id_q']}`; 1-cochain `sum_H = {p3['cochain_sum_h_q']}` and convex `1/16`-floored `ActGram-EF` SPD.",
        f"- **`HoloSphere` `S_fast` vs `MesaNet` & `CayleySU2`:** 2-step collinear coefficient `{p3['sfast_2step_q']}` vs exact `MesaNet` `{p3['mesanet_2step_q']}`; `CayleySU2` unitarity `1/1` with commutator squared norm `{p3['su2_commutator_sq_q']}` > `0`.",
        f"- **`BF16`/`FP32`, `U8U8`, `Weft`, `Al-Kashi`:** `BF16` ULP*kappa `{p3['bf16_kappa_floor_q']}` > `1` vs `FP32` `{p3['fp32_kappa_floor_q']}` < `1/5000`; `U8U8` safe limit `n = {p3['u8u8_max_n']}` (`{p3['u8u8_max_accum']} <= 2^31-1`); `GF(2^61-1)` Freivalds bit-flip detection verified; `Weft` quaternion rollback drift `{p3['weft_rollback_drift_q']}`; `Al-Kashi` `L^2 = {p3['kashi_L_sq_q']}` vs `A_2` CG residual spike `{p3['a2_cg_r0_sq_q']} -> {p3['a2_cg_r1_sq_q']} -> 0/1`.",
        "",
        f"## R5 Negative Controls (`{payload['r5_killed_count']}/24` Killed)",
        "",
        "- All `24/24` specified deep semantic R5 controls failed closed deterministically.",
        "",
    ]
    return "\n".join(lines)


def verify_mode(workspace, live_lean, write_outputs, live_runner=subprocess.run, payload_builder=build_verdict_payload, emit_json=False):
    cfg = load_spec(workspace)
    verdict_p = workspace.joinpath("mesanet_2dca_certificate.json")
    report_p = workspace.joinpath("REPORT.md")
    if not write_outputs:
        require(verdict_p.is_file(), "Missing mesanet_2dca_certificate.json in --check mode")
        require(report_p.is_file(), "Missing REPORT.md in --check mode")
    payload = payload_builder(workspace, cfg, live_lean=live_lean, live_runner=live_runner)
    verdict_text = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    report_text = build_report_markdown(payload)
    if write_outputs:
        verdict_p.write_text(verdict_text, encoding="utf-8")
        report_p.write_text(report_text, encoding="utf-8")
    else:
        disk_verdict = parse_strict_json(verdict_p.read_text(encoding="utf-8"))
        verify_artifacts_parity(
            disk_verdict,
            payload,
            report_p.read_text(encoding="utf-8"),
            report_text,
            live_lean,
        )
    payload_sha = sha256_bytes(verdict_text.encode("utf-8"))
    report_sha = sha256_bytes(report_text.encode("utf-8"))
    if emit_json:
        summary = {
            "status": payload["status"],
            "payload_sha256": payload_sha,
            "report_sha256": report_sha,
            "spec_sha256": payload["spec_sha256"],
            "live_lean": live_lean,
            "lean_theorems": payload["lean_verification"]["static"]["theorem_count"],
            "r5_killed": payload["r5_killed_count"],
            "gates": payload["gates"],
        }
        print(json.dumps(summary, sort_keys=True, separators=(",", ":"), allow_nan=False))
    else:
        print(f"CERTIFICATE_SHA256={payload_sha}")
        print(f"REPORT_SHA256={report_sha}")
        print(f"MESANET_2DCA_STATUS={payload['status']} R5_KILLED={payload['r5_killed_count']} LIVE_LEAN={live_lean}")


# ---------------------------------------------------------------------------
# Self-Contained Mutation-Killing Test Suite (unittest.TestCase)
# ---------------------------------------------------------------------------

class TestMesaNetAnd2DCA(unittest.TestCase):
    """Comprehensive unit, boundary, adversarial, and mutation-killing tests for MesaNet & 2-DCA."""

    @classmethod
    def setUpClass(cls):
        cls.workspace = Path(__file__).resolve().parent
        cls.cfg = load_spec(cls.workspace)
        cls.payload = build_verdict_payload(cls.workspace, cls.cfg, live_lean=False)

    def _clone_cfg(self):
        return parse_strict_json(json.dumps(self.cfg, sort_keys=True))

    def _copy_lean_workspace(self, dst_dir):
        for fname in (
            "mesanet_2dca_spec.md",
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            "MesaNetAnd2DCA.lean",
            "VerifyAxioms.lean",
            "axiom_audit.log",
        ):
            shutil.copy2(self.workspace.joinpath(fname), dst_dir.joinpath(fname))

    def _mock_live_lean_runner(self, mod_name, thms, *, build_rc=0, ver_rc=0, chk_rc=0, ver_stdout=None):
        ok_out = "\n".join(f"'{mod_name}.{t}' does not depend on any axioms" for t in thms) + "\n"
        out_txt = ok_out if ver_stdout is None else ver_stdout

        def _runner(cmd, cwd=None, capture_output=True, text=True, check=False):
            if cmd[:2] == ["lake", "build"]:
                return subprocess.CompletedProcess(cmd, build_rc, stdout="", stderr="mock build err" if build_rc else "")
            if cmd[:3] == ["lake", "env", "lean"]:
                return subprocess.CompletedProcess(cmd, ver_rc, stdout=out_txt, stderr="mock ver err" if ver_rc else "")
            return subprocess.CompletedProcess(cmd, chk_rc, stdout="", stderr="mock chk err" if chk_rc else "")

        return _runner

    def test_01_scalar_json_and_prereg_guards(self):
        self.assertTrue(is_strict_int(0))
        self.assertFalse(is_strict_int(True))
        self.assertFalse(is_strict_int(False))
        self.assertEqual(pow_int(2, 0), 1)
        self.assertEqual(pow_int(2, 2), 4)
        self.assertEqual(pow_int(2, 3), 8)
        with self.assertRaises(VerificationError):
            pow_int(2, -1)
        with self.assertRaises(VerificationError):
            pow_int(2, True)

        self.assertEqual(parse_q("-3/4"), Fraction(-3, 4))
        self.assertEqual(q_to_str(Fraction(4, 2)), "2/1")
        self.assertEqual(q_abs(Fraction(-3, 4)), Fraction(3, 4))
        self.assertEqual(q_abs(ZERO), ZERO)
        self.assertEqual(q_abs(ONE), ONE)
        for bad_q in (123, "1", "1/2/3", "a/2", "1/a", "1/0", "1/-2"):
            with self.assertRaises(VerificationError):
                parse_q(bad_q)

        for bad_j in ('{"a": 1, "a": 2}', '{"a": 1.5}', '{"a": NaN}'):
            with self.assertRaises(VerificationError):
                parse_strict_json(bad_j)

        with tempfile.TemporaryDirectory(prefix="mesanet_spec_") as td:
            tp = Path(td)
            with self.assertRaises(VerificationError):
                load_spec(tp)
            raw_real = self.workspace.joinpath("mesanet_2dca_spec.md").read_bytes()
            tp.joinpath("mesanet_2dca_spec.md").write_bytes(raw_real)
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha="0" * 64)
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None, raw_bytes_override=b"# crlf\r\n" + raw_real)
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None, raw_bytes_override=b"no json here\n")
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None, raw_bytes_override=b"```json\n[]\n```\n")
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None, raw_bytes_override=b"```json\n{}\n```\n")
            for k, bad_v in (("schema", "bad"), ("study", "other"), ("oracle_class", "float")):
                bad_cfg = self._clone_cfg()
                bad_cfg[k] = bad_v
                bad_md = ("```json\n" + json.dumps(bad_cfg) + "\n```\n").encode("utf-8")
                with self.assertRaises(VerificationError):
                    load_spec(tp, expected_sha=None, raw_bytes_override=bad_md)
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None, raw_bytes_override=b'```json\n{"schema":"x"}\n```\n')
            # List root rejected inside JSON block via match pattern or dict check
            tp.joinpath("mesanet_2dca_spec.md").write_bytes(raw_real.replace(b'"schema":', b'"badschema":'))
            with self.assertRaises(VerificationError):
                load_spec(tp, expected_sha=None)

    def test_02_ast_hygiene_and_lean_lexer_guards(self):
        for bad_py in (
            "def f():\n    x: int = 1.5\n",
            "if (x := 1.25):\n    pass\n",
            "d = [1.5]\nz = d[0]\n",
            "x = 1 / 2\n",
            "x = 2 ** 3\n",
            "assert True\n",
            "def dup():\n    return 1\ndef dup():\n    return 2\n",
            "import torch\n",
            "from importlib import import_module\n",
            "import math\nx = math.pi\n",
            "x = math.pi\n",
            "x = import_module\n",
            "x = float(1)\n",
            "x = ().__class__.__subclasses__()\n",
            "x = Fraction.__new__\n",
        ):
            with self.assertRaises(VerificationError):
                check_pure_q_ast(bad_py, "bad.py")

        lex_ok = 'def x : Nat := 1 /- outer /- inner -/ outer -/ + 0 -- sorry\ndef s := r#"sorry axiom Classical.choice"#\ndef c := \'"\'\ndef si := s!"hello {1}"\n'
        stripped_ok = strip_lean_comments_and_strings(lex_ok)
        self.assertNotIn("sor" + "ry", stripped_ok)
        self.assertNotIn("Class" + "ical", stripped_ok)
        self.assertIn("1", stripped_ok)
        self.assertIn("s :=", stripped_ok)
        for bad_lean in (
            "/- unterminated",
            'def s := "unterminated',
            'def s := r#"unterminated',
            "def c := '\\a",
        ):
            with self.assertRaises(VerificationError):
                strip_lean_comments_and_strings(bad_lean)

        with tempfile.TemporaryDirectory(prefix="mesanet_hyg_") as td:
            tp = Path(td)
            tp.joinpath("ok.txt").write_text("clean\n", encoding="utf-8")
            real_sub = tp.joinpath("sub")
            real_sub.mkdir()
            real_sub.joinpath("a.txt").write_text("hi\n", encoding="utf-8")
            check_workspace_hygiene(tp)

            for dir_bad in (".lake", "__pycache__"):
                tp.joinpath(dir_bad).mkdir()
                with self.assertRaises(VerificationError):
                    check_workspace_hygiene(tp)
                tp.joinpath(dir_bad).rmdir()

            link_dir = tp.joinpath("linkdir")
            os.symlink(real_sub, link_dir)
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(tp)
            link_dir.unlink()

            link_file = tp.joinpath("linkfile.txt")
            os.symlink(tp.joinpath("ok.txt"), link_file)
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(tp)
            link_file.unlink()

            for fname, data in (
                ("bad.PYC", b"\x00"),
                ("bad.bin", b"\x7fELF\x02\x01"),
                ("crlf.txt", b"a\r\nb\n"),
                ("badutf8.txt", b"\xff\xfe"),
                ("leak.txt", (_SLASH + "ho" + "me" + _SLASH + "alice" + _SLASH + "x").encode("utf-8")),
            ):
                p_bad = tp.joinpath(fname)
                p_bad.write_bytes(data)
                with self.assertRaises(VerificationError):
                    check_workspace_hygiene(tp)
                p_bad.unlink()

    def test_03_lean_static_and_live_guards(self):
        mod_n = self.cfg["lean_spec"]["module"]
        thms = self.cfg["lean_spec"]["theorem_names"]
        good_log = "\n".join(
            f"'{mod_n}.{t}' does not depend on any axioms" for t in thms
        ) + "\n"
        verify_lean_axiom_log(good_log, mod_n, thms)
        for bad_log in (
            good_log.replace(thms[0], "other_thm"),
            good_log + "'MesaNetAnd2DCA.extra' does not depend on any axioms\n",
            good_log + "'MesaNetAnd2DCA.bad' depends on axioms: [CustomAx]\n",
            good_log.splitlines()[0] + "\n",
        ):
            with self.assertRaises(VerificationError):
                verify_lean_axiom_log(bad_log, mod_n, thms)

        with tempfile.TemporaryDirectory(prefix="mesanet_lean_") as td:
            tp = Path(td)
            self._copy_lean_workspace(tp)
            self.assertEqual(audit_lean_static(tp, self.cfg)["theorem_count"], 20)

            bad_cnt = self._clone_cfg()
            bad_cnt["lean_spec"]["expected_theorem_count"] = 19
            with self.assertRaises(VerificationError):
                audit_lean_static(tp, bad_cnt)

            # Check missing/tampered Lean project files one at a time
            for fname in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", f"{mod_n}.lean", "VerifyAxioms.lean", "axiom_audit.log"):
                orig = tp.joinpath(fname).read_bytes()
                tp.joinpath(fname).unlink()
                with self.assertRaises(VerificationError):
                    audit_lean_static(tp, self.cfg)
                tp.joinpath(fname).write_bytes(orig)

            tp.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.11.0\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                audit_lean_static(tp, self.cfg)
            self._copy_lean_workspace(tp)

            for bad_toml in (
                'name = "Wrong"\ndefaultTargets = ["MesaNetAnd2DCA"]\n',
                'name = "MesaNetAnd2DCA"\ndefaultTargets = ["Wrong"]\n',
                'name = "MesaNetAnd2DCA"\ndefaultTargets = ["MesaNetAnd2DCA"]\nrequire = []\n',
            ):
                tp.joinpath("lakefile.toml").write_text(bad_toml, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    audit_lean_static(tp, self.cfg)
            self._copy_lean_workspace(tp)

            tp.joinpath("lake-manifest.json").write_text('{"packages": ["std"]}\n', encoding="utf-8")
            with self.assertRaises(VerificationError):
                audit_lean_static(tp, self.cfg)
            self._copy_lean_workspace(tp)

            lean_orig = tp.joinpath(f"{mod_n}.lean").read_text(encoding="utf-8")
            for repl in (
                lambda s: "import Init\n" + s,
                lambda s: s + "\n-- ok\ntheorem _x : True := by " + "sor" + "ry\n",
                lambda s: s.replace("def fixedCgSteps : Nat := 30", "-- removed"),
                lambda s: s.replace("def fixedCgSteps : Nat := 30", "def fixedCgSteps : Nat := 29"),
                lambda s: s.replace("def lambdaMinDen : Nat := 4", "def lambdaMinDen : Nat := 5"),
                lambda s: s.replace("def kdcaStackSlots : Nat := 4", "-- removed"),
                lambda s: s.replace("def kdcaStackSlots : Nat := 4", "def kdcaStackSlots : Nat := 5"),
                lambda s: s.replace("def sfastGammaDen : Nat := 10", "def sfastGammaDen : Nat := 11"),
                lambda s: s.replace("theorem " + thms[0], "theorem renamed_thm"),
            ):
                tp.joinpath(f"{mod_n}.lean").write_text(repl(lean_orig), encoding="utf-8")
                with self.assertRaises(VerificationError):
                    audit_lean_static(tp, self.cfg)
            tp.joinpath(f"{mod_n}.lean").write_text(lean_orig, encoding="utf-8")

            ver_orig = tp.joinpath("VerifyAxioms.lean").read_text(encoding="utf-8")
            for vtxt in (
                ver_orig + "\n-- " + "comment\n" + "sor" + "ry\n",
                ver_orig.replace(f"import {mod_n}", f"import {mod_n}\nimport Init"),
                "\n".join(ver_orig.splitlines()[:-1]) + "\n",
            ):
                tp.joinpath("VerifyAxioms.lean").write_text(vtxt, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    audit_lean_static(tp, self.cfg)
            tp.joinpath("VerifyAxioms.lean").write_text(ver_orig, encoding="utf-8")

            # Live Lean runner checks (mocked subprocess.run)
            ok_run = self._mock_live_lean_runner(mod_n, thms)
            live_res = audit_lean_live(tp, self.cfg, runner=ok_run)
            self.assertEqual(live_res["live_zero_axioms_count"], 20)
            for bad_run in (
                self._mock_live_lean_runner(mod_n, thms, build_rc=1),
                self._mock_live_lean_runner(mod_n, thms, ver_rc=1),
                self._mock_live_lean_runner(mod_n, thms, ver_stdout="incomplete\n"),
                self._mock_live_lean_runner(
                    mod_n,
                    thms,
                    ver_stdout="\n".join(f"'{mod_n}.{t}' does not depend on any axioms" for t in thms)
                    + "\n'x' depends on axioms: [Class"
                    + "ical.choice]\n",
                ),
                self._mock_live_lean_runner(mod_n, thms, chk_rc=1),
            ):
                with self.assertRaises(VerificationError):
                    audit_lean_live(tp, self.cfg, runner=bad_run)
            tp.joinpath("VerifyAxioms.lean").unlink()
            with self.assertRaises(VerificationError):
                audit_lean_live(tp, self.cfg, runner=ok_run)

    def test_04_linalg_cg_bf16_and_pillar_guards(self):
        # Dimension mismatch & degenerate arithmetic guards
        self.assertEqual(dot_q([ZERO, TWO], [Fraction(3, 1), ZERO]), ZERO)
        with self.assertRaises(VerificationError):
            dot_q([ONE], [ONE, TWO])
        with self.assertRaises(VerificationError):
            vec_add_q([ONE], [ONE, TWO])
        with self.assertRaises(VerificationError):
            vec_sub_q([ONE], [ONE, TWO])
        with self.assertRaises(VerificationError):
            mat_add_q([[ONE]], [[ONE], [ONE]])
        with self.assertRaises(VerificationError):
            mat_sub_q([[ONE]], [[ONE], [ONE]])

        self.assertTrue(ldlt_spd_guard([[TWO, ONE, ZERO], [ONE, TWO, ONE], [ZERO, ONE, TWO]]))
        self.assertFalse(ldlt_spd_guard([]))
        self.assertFalse(ldlt_spd_guard([[ONE, ZERO], [ZERO]]))
        self.assertFalse(ldlt_spd_guard([[ONE, ZERO], [ONE, ONE]]))
        self.assertFalse(ldlt_spd_guard([[ZERO, ZERO], [ZERO, ONE]]))
        self.assertEqual(mat_transpose_q([]), [])
        with self.assertRaises(VerificationError):
            mat_transpose_q([[ONE], [ONE, TWO]])
        with self.assertRaises(VerificationError):
            mat_inv_exact_q([[ONE, TWO], [TWO, Fraction(4, 1)]])
        self.assertEqual(mat_inv_exact_q([[ZERO, ONE], [ONE, ZERO]]), [[ZERO, ONE], [ONE, ZERO]])
        with self.assertRaises(VerificationError):
            hadamard_int_mat(3)

        # CG internal invariant guards (A not SPD, zero pAp, non-decreasing phi2, bad orthogonality / conjugacy)
        with self.assertRaises(VerificationError):
            cg_solve_exact([[ZERO]], [ONE])
        with self.assertRaises(VerificationError):
            cg_solve_exact([[ONE]], [ONE], mat_vec_fn=lambda A, v: [ZERO])
        with self.assertRaises(VerificationError):
            cg_solve_exact([[TWO]], [ONE], dot_fn=lambda u, v: dot_q(u, v) if u == v else ZERO)
        with self.assertRaises(VerificationError):
            cg_solve_exact(diag_mat_q([ONE, TWO]), [ONE, ONE], dot_fn=lambda u, v: ONE if u != v and u == [ONE, ONE] and v == [Fraction(1, 3), Fraction(-1, 3)] else dot_q(u, v))
        with self.assertRaises(VerificationError):
            verify_a_conjugate_ap_q([ONE, ONE], mat_vec_q(diag_mat_q([ONE, TWO]), [ONE, ONE]))
        with self.assertRaises(VerificationError):
            verify_cg_energy_descent_q(ZERO, ZERO)

        # BF16 RNE rounding boundaries
        self.assertEqual(bf16_round_q(ZERO), ZERO)
        self.assertEqual(bf16_round_q(-Fraction(3, 2)), -Fraction(3, 2))
        self.assertEqual(bf16_round_q(Fraction(257, 256)), ONE)
        self.assertEqual(bf16_round_q(Fraction(259, 256)), Fraction(65, 64))
        self.assertEqual(bf16_round_q(Fraction(515, 512)), Fraction(129, 128))
        self.assertEqual(bf16_round_q(Fraction(511, 256)), TWO)
        self.assertEqual(bf16_round_q(Fraction(1, 2)), Fraction(1, 2))
        self.assertEqual(bf16_dot_q([ONE, TWO], [Fraction(3, 1), ZERO]), Fraction(3, 1))

        # Pillar 1 boundary & tampering controls
        verify_kappa_cap_separation_q(TWO, Fraction(3, 1), TWO)
        with self.assertRaises(VerificationError):
            verify_kappa_cap_separation_q(Fraction(3, 1), Fraction(4, 1), TWO)
        with self.assertRaises(VerificationError):
            verify_kappa_cap_separation_q(ONE, TWO, TWO)
        with self.assertRaises(VerificationError):
            verify_bf16_spd_break_q([[ONE, ONE], [ONE, ONE]])
        with self.assertRaises(VerificationError):
            verify_bf16_spd_break_q([[TWO, ZERO], [ZERO, TWO]])
        with self.assertRaises(VerificationError):
            verify_bf16_spd_break_q([[Fraction(257, 256), ONE], [ONE, ONE]])
        H_ex_real = [[parse_q(x) for x in r] for r in self.cfg["pillar1_spec"]["bug2_bf16_witness_h_q"]]
        with self.assertRaises(VerificationError):
            verify_bf16_spd_break_q(H_ex_real, ldlt_fn=lambda M: True)
        with self.assertRaises(VerificationError):
            verify_spd_regularization_q(id_mat_q(2), ONE)
        with self.assertRaises(VerificationError):
            verify_spd_regularization_q([[ONE, TWO], [TWO, Fraction(4, 1)]], ZERO)
        verify_spectral_diag_floor_q(diag_mat_q([Fraction(1, 4)]), Fraction(1, 4))

        def ok_cg_stub(A, q, **kw):
            ms = kw.get("max_steps")
            tol = kw.get("tol_rel_sq")
            if tol is not None:
                return {"r_final_sq": ZERO, "r0_sq": ONE, "steps": 1}
            if (len(q) == 4 and ms == 2) or (len(q) == 32 and ms == 30):
                return {"r_final_sq": ONE, "r0_sq": ONE, "steps": ms}
            return {"r_final_sq": ZERO, "r0_sq": ONE, "steps": 1}

        def make_fail_cg(pred, *, r_final=ONE, steps=1):
            def _fn(A, q, **kw):
                if pred(A, q, kw):
                    return {"r_final_sq": r_final, "r0_sq": ONE, "steps": steps}
                return ok_cg_stub(A, q, **kw)
            return _fn

        # Single-branch negative controls for each CG contract inside verify_pillar1
        for bad_cg in (
            make_fail_cg(lambda A, q, kw: len(q) == 16 and kw.get("tol_rel_sq") is None, r_final=ONE),
            make_fail_cg(lambda A, q, kw: len(q) == 16 and kw.get("tol_rel_sq") is None, r_final=ZERO, steps=17),
            make_fail_cg(lambda A, q, kw: len(q) == 4 and kw.get("max_steps") == 2, r_final=ZERO),
            make_fail_cg(lambda A, q, kw: len(q) == 4 and kw.get("max_steps") == 4 and A[3][3] == Fraction(1000, 1), r_final=ONE),
            make_fail_cg(lambda A, q, kw: len(q) == 32 and kw.get("max_steps") == 30, r_final=ZERO),
            make_fail_cg(lambda A, q, kw: len(q) == 32 and kw.get("max_steps") == 32 and kw.get("tol_rel_sq") is None, r_final=ONE),
            make_fail_cg(lambda A, q, kw: len(q) == 2 and A[0][0] == Fraction(257, 4), r_final=ONE),
        ):
            with self.assertRaises(VerificationError):
                verify_pillar1(self.cfg, cg_fn=bad_cg)

        # Exact boundary equality cut_factor == 2 (all heads take 15 steps -> mean 15 -> 30/15 == 2 >= 2)
        c_eq2 = self._clone_cfg()
        fast_cg = make_fail_cg(lambda A, q, kw: kw.get("tol_rel_sq") is not None, r_final=ZERO, steps=15)
        verify_pillar1(c_eq2, cg_fn=fast_cg)
        c_bad_hc = self._clone_cfg()
        c_bad_hc["pillar1_spec"]["bimodal_head_count"] = 8
        with self.assertRaises(VerificationError):
            verify_pillar1(c_bad_hc, cg_fn=ok_cg_stub)
        with self.assertRaises(VerificationError):
            verify_step_cut_factor_q(Fraction(3, 2), 2)
        with self.assertRaises(VerificationError):
            verify_pillar1(self.cfg, cg_fn=ok_cg_stub, bf16_trace_fn=lambda A, q, s: {"reported_r_sq": Fraction(1, 100), "true_r_sq": Fraction(8, 1)})
        with self.assertRaises(VerificationError):
            verify_pillar1(self.cfg, cg_fn=ok_cg_stub, bf16_trace_fn=lambda A, q, s: {"reported_r_sq": ZERO, "true_r_sq": Fraction(6, 1)})

        # Pillar 2 boundary & tampering controls
        with self.assertRaises(VerificationError):
            verify_orthogonal_q([[TWO, ZERO], [ZERO, TWO]], "bad_orth")
        with self.assertRaises(VerificationError):
            verify_eckart_young_witness_q(id_mat_q(2), id_mat_q(2), [ONE, ONE], 1, "bad_ey")
        self.assertEqual(verify_orthogonal_low_rank_floor_q(id_mat_q(2), [[ONE], [ZERO]], [[ONE], [ZERO]], 1), ONE)
        with self.assertRaises(VerificationError):
            verify_pillar2(self.cfg, mat_inv_fn=lambda M: id_mat_q(len(M)))
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(id_mat_q(2), id_mat_q(2), [ONE, ZERO], [ONE, ZERO])
        with self.assertRaises(VerificationError):
            verify_lemma_c1_case_q(16, 10, 4, r_prime_override=ONE)
        with self.assertRaises(VerificationError):
            verify_lemma_c1_case_q(16, 10, 1)
        c_bad_k = self._clone_cfg()
        c_bad_k["pillar2_spec"]["kdca_k"] = 3
        with self.assertRaises(VerificationError):
            verify_pillar2(c_bad_k)
        c_bad_kdca = self._clone_cfg()
        c_bad_kdca["pillar2_spec"]["kdca_layers_t"] = 18
        with self.assertRaises(VerificationError):
            verify_pillar2(c_bad_kdca)
        with self.assertRaises(VerificationError):
            verify_pillar2(self.cfg, kdca_fn=lambda cap, ys: ys[:cap])

        # Pillar 3 boundary & tampering controls
        c_bad_sumh = self._clone_cfg()
        c_bad_sumh["pillar3_spec"]["cochain_sum_h_q"] = "1/1"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_sumh)
        c_bad_ridge = self._clone_cfg()
        c_bad_ridge["pillar3_spec"]["cues_ridge_rel_q"] = "-2/1"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_ridge)
        c_bad_alpha = self._clone_cfg()
        c_bad_alpha["pillar3_spec"]["cochain_alpha_q"] = "3/1"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_alpha)
        with self.assertRaises(VerificationError):
            verify_cues_opt_q(id_mat_q(2), id_mat_q(2), id_mat_q(2), id_mat_q(2))
        c_bad_sfast = self._clone_cfg()
        c_bad_sfast["pillar3_spec"]["sfast_gamma_q"] = "1/5"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_sfast)
        with self.assertRaises(VerificationError):
            verify_collinear_advantage_q(Fraction(1, 2), Fraction(1, 2))
        with self.assertRaises(VerificationError):
            verify_su2_commutator_q(cayley_su2_q(ONE, ZERO, ZERO), cayley_su2_q(ONE, ZERO, ZERO), ZERO)
        c_bad_comm = self._clone_cfg()
        c_bad_comm["pillar3_spec"]["su2_commutator_sq_q"] = "0/1"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_comm)
        with self.assertRaises(VerificationError):
            verify_precision_floor_separation_q(ONE, Fraction(1, 10000))
        with self.assertRaises(VerificationError):
            verify_precision_floor_separation_q(TWO, Fraction(1, 5000))
        verify_u8u8_safe_limit_q(2, 5, 10)
        with self.assertRaises(VerificationError):
            verify_u8u8_safe_limit_q(2, 5, 15)
        with self.assertRaises(VerificationError):
            verify_pillar3(self.cfg, freivalds_fn=lambda row, v, p: True)
        with self.assertRaises(VerificationError):
            verify_weft_rollback_q((ONE, ZERO, ZERO, ZERO), (TWO, ZERO, ZERO, ZERO))
        c_bad_kashi = self._clone_cfg()
        c_bad_kashi["pillar3_spec"]["kashi_contraction_L_q"] = "1/1"
        with self.assertRaises(VerificationError):
            verify_pillar3(c_bad_kashi)
        with self.assertRaises(VerificationError):
            verify_a2_residual_spike_q({"r0_sq": TWO, "r_final_sq": TWO}, {"r_final_sq": ZERO})
        with self.assertRaises(VerificationError):
            verify_a2_residual_spike_q({"r0_sq": TWO, "r_final_sq": Fraction(3, 1)}, {"r_final_sq": ONE})

    def test_05_r5_verdict_mode_and_cli_gates(self):
        with self.assertRaises(VerificationError):
            expect_rejected("no_raise", lambda: None)

        bad_r5_cfg = self._clone_cfg()
        bad_r5_cfg["r5_controls"] = list(reversed(bad_r5_cfg["r5_controls"]))
        with self.assertRaises(VerificationError):
            run_r5_controls(self.workspace, bad_r5_cfg)

        self.assertEqual(self.payload["r5_killed_count"], 24)
        self.assertEqual(self.payload["status"], "HOLD_STATIC_ONLY")
        self.assertEqual(self.payload["gates"]["lean_zero_axioms_20_of_20"], "FAIL")
        self.assertIsNone(self.payload["lean_verification"]["forbidden_axioms_count"])
        self.assertEqual(self.payload["pillar1_mesanet"]["bug1"]["bimodal_step_cut_factor_q"], "240/59")
        self.assertEqual(self.payload["pillar2_2dca"]["kdca_compression_factor_q"], "6/1")
        self.assertEqual(self.payload["pillar3_bridges"]["mesanet_2step_q"], "38/43")
        rep = build_report_markdown(self.payload)
        self.assertIn("HOLD_STATIC_ONLY", rep)
        self.assertIn("lean_zero_axioms=FAIL", rep)
        self.assertNotIn("PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS", rep)
        self.assertNotIn("VerifyAxioms RC=0", rep)
        self.assertNotIn("leanchecker --fresh RC=0", rep)
        self.assertIn("24/24", rep)

        mod_n = self.cfg["lean_spec"]["module"]
        thms = self.cfg["lean_spec"]["theorem_names"]
        ok_run = self._mock_live_lean_runner(mod_n, thms)
        live_payload = parse_strict_json(json.dumps(self.payload, sort_keys=True))
        live_payload["lean_verification"]["live"] = {"mode": "live", "live_build_rc": 0, "live_verify_axioms_rc": 0, "live_leanchecker_fresh_rc": 0, "live_zero_axioms_count": 20}
        live_payload["lean_verification"]["forbidden_axioms_count"] = 0
        live_payload["status"] = "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS"
        live_payload["gates"]["lean_zero_axioms_20_of_20"] = "PASS"
        live_rep = build_report_markdown(live_payload)
        self.assertIn("PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS", live_rep)
        self.assertIn("VerifyAxioms RC=0", live_rep)
        self.assertIn("leanchecker --fresh RC=0", live_rep)
        self.assertIn("PASS/PASS/PASS/PASS", live_rep)

        def cached_pb(ws, cfg, live_lean, live_runner=subprocess.run):
            return live_payload if live_lean else self.payload

        with tempfile.TemporaryDirectory(prefix="mesanet_mode_") as td:
            tp = Path(td)
            self._copy_lean_workspace(tp)
            tp.joinpath("REPORT.md").write_text("placeholder\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=False, write_outputs=False, payload_builder=cached_pb)
            with redirect_stdout(io.StringIO()):
                verify_mode(tp, live_lean=False, write_outputs=True, payload_builder=cached_pb)
            with redirect_stdout(io.StringIO()):
                verify_mode(tp, live_lean=False, write_outputs=False, payload_builder=cached_pb)
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=True, write_outputs=False, live_runner=ok_run, payload_builder=cached_pb)
            tp.joinpath("REPORT.md").unlink()
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=False, write_outputs=False, payload_builder=cached_pb)

            buf = io.StringIO()
            with redirect_stdout(buf):
                verify_mode(tp, live_lean=True, write_outputs=True, live_runner=ok_run)
            live_out = parse_strict_json(tp.joinpath("mesanet_2dca_certificate.json").read_text(encoding="utf-8"))
            self.assertIn("LIVE_LEAN=True", buf.getvalue())
            self.assertEqual(live_out["status"], "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS")
            self.assertEqual(live_out["gates"]["lean_zero_axioms_20_of_20"], "PASS")
            self.assertEqual(live_out["lean_verification"]["forbidden_axioms_count"], 0)

            with redirect_stdout(io.StringIO()):
                verify_mode(tp, live_lean=True, write_outputs=False, live_runner=ok_run, payload_builder=cached_pb)
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=False, write_outputs=False, payload_builder=cached_pb)

            v_orig = tp.joinpath("mesanet_2dca_certificate.json").read_text(encoding="utf-8")
            v_bad = json.loads(v_orig)
            v_bad["r5_killed_count"] = 23
            tp.joinpath("mesanet_2dca_certificate.json").write_text(json.dumps(v_bad, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=True, write_outputs=False, live_runner=ok_run, payload_builder=cached_pb)
            tp.joinpath("mesanet_2dca_certificate.json").write_text(v_orig, encoding="utf-8")

            tp.joinpath("REPORT.md").write_text("tampered\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                verify_mode(tp, live_lean=True, write_outputs=False, live_runner=ok_run, payload_builder=cached_pb)

        seen_calls = []

        def fake_verify(ws, live_lean, write_outputs):
            seen_calls.append((ws, live_lean, write_outputs))

        self.assertEqual(main([], verify_fn=fake_verify), 0)
        self.assertEqual(seen_calls, [(self.workspace, True, False)])
        self.assertEqual(main(["--check", "--static-lean"], verify_fn=fake_verify), 0)
        self.assertEqual(seen_calls[-1], (self.workspace, False, False))

        for bad_args in (["--check", "--test"], ["--bogus"], ["--check", "--bogus"], ["--static-lean"], ["--check", "--static-lean", "--live-lean"]):
            with self.assertRaises(VerificationError):
                main(bad_args, verify_fn=fake_verify)

    def test_06_r1_fixes_and_boundaries(self):
        # M4: all 7 AST bypass closures + valid sibling/sys/Fraction usage
        good_src = (
            "import sys\n"
            "from fractions import Fraction\n"
            "ARGV = sys.argv\n"
            "HALF = Fraction(1, 2)\n"
            "def f1():\n"
            "    def helper():\n"
            "        return 1\n"
            "    return helper()\n"
            "def f2():\n"
            "    def helper():\n"
            "        return 2\n"
            "    return helper()\n"
        )
        check_pure_q_ast(good_src, "good.py")

        bad_py_cases = (
            "x = pow(2, 3)\n",
            "x = round(1)\n",
            "x = divmod(5, 2)\n",
            "x = obj.pow(2)\n",
            "x = obj.compile('x')\n",
            "x = (1).__truediv__(2)\n",
            "x = (1).__rtruediv__(2)\n",
            "x = (1).__itruediv__(2)\n",
            "x = (1).__pow__(2)\n",
            "x = (1).__rpow__(2)\n",
            "x = (1).__ipow__(2)\n",
            "x = (1).__float__()\n",
            "x = (1).__complex__()\n",
            "import operator\n",
            "from operator import truediv\n",
            "import importlib\n",
            "import builtins\n",
            "from importlib import import_module\n",
            "from builtins import float\n",
            "from sys import modules\n",
            "from sys import _getframe\n",
            "from sys import pow as p\n",
            "import sys\nx = sys.modules\n",
            "import sys\nx = sys._getframe()\n",
            "from fractions import Fraction\nx = Fraction('0.5')\n",
            "from fractions import Fraction\nx = Fraction(1)\n",
            "from fractions import Fraction\nx = Fraction(numerator=1, denominator=2)\n",
            "from fractions import Fraction\nx = Fraction(*[1, 2])\n",
            "from fractions import Fraction\nx = Fraction('1', 2)\n",
            "from fractions import Fraction\nx = Fraction(1, '2')\n",
            "import fractions\nx = fractions.Fraction('0.5')\n",
            "def outer():\n    def dup():\n        return 1\n    def dup():\n        return 2\n",
            "def outer():\n    async def dup():\n        return 1\n    async def dup():\n        return 2\n",
            "def outer():\n    if True:\n        def dup():\n            return 1\n    if False:\n        def dup():\n            return 2\n",
            "class C:\n    def m(self):\n        return 1\n    def m(self):\n        return 2\n",
        )
        for src in bad_py_cases:
            with self.assertRaises(VerificationError, msg=f"AST failed to reject: {src}"):
                check_pure_q_ast(src, "bad.py")

        # L2: Lean lexer interpolated strings, recursive braces, prime identifiers, char escapes, banned tokens, dup nat defs
        self.assertEqual(strip_lean_comments_and_strings('def x := s!"a {"}"} b" + 1\n').count("}"), 0)
        m_res = strip_lean_comments_and_strings('def x := m!"hi {foo}" ++ ' + "sor" + "ry\n")
        check_banned_lean_tokens(strip_lean_comments_and_strings('def x := m!"' + "sor" + 'ry"\n'), "interp_ok.lean")
        with self.assertRaises(VerificationError):
            check_banned_lean_tokens(strip_lean_comments_and_strings('def x := m!"{' + "sor" + 'ry}"\n'), "interp_expr.lean")
        with self.assertRaises(VerificationError):
            check_banned_lean_tokens(m_res, "after_m_interp.lean")
        f_res = strip_lean_comments_and_strings('def x := f!"{1 + {2}} " ++ ad' + "mit\n")
        with self.assertRaises(VerificationError):
            check_banned_lean_tokens(f_res, "after_f_interp.lean")
        cmt_res = strip_lean_comments_and_strings('def x := s!"a {-- }\n1} b" ++ sor' + "ry\n")
        with self.assertRaises(VerificationError):
            check_banned_lean_tokens(cmt_res, "after_brace_cmt.lean")
        prime_res = strip_lean_comments_and_strings("def f (L' R' : Nat) := " + "sor" + "ry\n")
        with self.assertRaises(VerificationError):
            check_banned_lean_tokens(prime_res, "prime_guard.lean")
        char_stripped = strip_lean_comments_and_strings("def c := '\\x41' + '\\u0041' + '\\u{1F}'\n")
        self.assertEqual(char_stripped.count("x") + char_stripped.count("u") + char_stripped.count("}"), 0)

        for bad_lex in ('def s := s!"unclosed {', 'def s := s!"a {1 + {2"', 'def s := m!"unclosed', "def c := '\\x4\n", "def c := '\\"):
            with self.assertRaises(VerificationError):
                strip_lean_comments_and_strings(bad_lex)

        for tok in BANNED_LEAN_TOKENS:
            with self.assertRaises(VerificationError):
                check_banned_lean_tokens(f"def bad := {tok}\n", "tok.lean")

        with self.assertRaises(VerificationError):
            parse_lean_nat_defs("def fixedCgSteps : Nat := 30\ndef fixedCgSteps : Nat := 30\n")

        # L4: Spec cross-bindings & HOST_PATH_PATTERN & bool-as-int rejection
        raw_real = self.workspace.joinpath("mesanet_2dca_spec.md").read_text(encoding="utf-8")
        json_block = raw_real.split("```json\n", 1)[1].split("\n```", 1)[0]

        def _spec_check(mut_fn):
            d = parse_strict_json(json_block)
            mut_fn(d)
            md = "# Spec\n\n```json\n" + json.dumps(d, indent=2) + "\n```\n"
            with tempfile.TemporaryDirectory(prefix="mesanet_spec_l4_") as td:
                tp = Path(td)
                with self.assertRaises(VerificationError):
                    load_spec(tp, expected_sha=None, raw_bytes_override=md.encode("utf-8"))

        _spec_check(lambda d: d.__setitem__("oracle_class", "float"))
        _spec_check(lambda d: d.__setitem__("execution_mode", "gpu"))
        _spec_check(lambda d: d.__setitem__("expected_r5_controls", True))
        _spec_check(lambda d: d.__setitem__("expected_r5_controls", 25))
        _spec_check(lambda d: d["gates"].pop("lean_zero_axioms_20_of_20"))
        _spec_check(lambda d: d["lean_spec"].__setitem__("toolchain", "leanprover/lean4:v4.0.0"))
        _spec_check(lambda d: d["lean_spec"].__setitem__("forbidden_axioms", ["Classical.choice"]))

        with tempfile.TemporaryDirectory(prefix="mesanet_hygiene_paths_") as td:
            tp = Path(td)
            tp.joinpath("ok.md").write_text("`" + _SLASH + "ho" + "me" + _SLASH + "<user>" + _SLASH + "` safe\n", encoding="utf-8")
            check_workspace_hygiene(tp)
            for leak in (
                _SLASH + "ho" + "me" + _SLASH + "alice" + _SLASH + "x",
                _SLASH + "Us" + "ers" + _SLASH + "bob" + _SLASH + "x",
                _SLASH + "pri" + "vate" + _SLASH + "var" + _SLASH + "folders" + _SLASH + "x",
                _SLASH + "ro" + "ot",
                _SLASH + "ro" + "ot" + _SLASH + "secret",
                "C:" + _BSLASH + "Us" + "ers" + _BSLASH + "alice" + _BSLASH + "x",
                "C:" + _SLASH + "Us" + "ers" + _SLASH + "alice" + _SLASH + "x",
            ):
                tp.joinpath("bad.txt").write_text(f"path={leak}\n", encoding="utf-8")
                with self.assertRaises(VerificationError, msg=f"Missed leak {leak}"):
                    check_workspace_hygiene(tp)
                tp.joinpath("bad.txt").unlink()

        # M5 & L2 & L4 in audit_lean_static / audit_lean_live
        with tempfile.TemporaryDirectory(prefix="mesanet_lake_") as td:
            tp = Path(td)
            self._copy_lean_workspace(tp)
            tp.joinpath("lakefile.toml").write_text(
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n\n'
                '[[lean_lib]]\nname = "MesaNetAnd2DCA"\nroots = ["MesaNetAnd2DCA"]\n',
                encoding="utf-8",
            )
            audit_lean_static(tp, self.cfg)

            bad_lakes = (
                'name = "Wrong"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["Wrong"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\nleanOptions = { pp.all = true }\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\nmoreLeanArgs = ["--trust=0"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\nmoreServerArgs = []\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = ""\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n[[lean_exe]]\nname = "x"\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\nroots = ["Other"]\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\nleanOptions = {}\n',
                'name = "MesaNetAnd2DCA"\nversion = "0.1.0"\ndefaultTargets = ["MesaNetAnd2DCA"]\n[[lean_lib]]\nname = "MesaNetAnd2DCA"\n[[lean_lib]]\nname = "Extra"\n',
            )
            for ltxt in bad_lakes:
                tp.joinpath("lakefile.toml").write_text(ltxt, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    audit_lean_static(tp, self.cfg)
            shutil.copy2(self.workspace.joinpath("lakefile.toml"), tp.joinpath("lakefile.toml"))

            tp.joinpath("lake-manifest.json").write_text("[]\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                audit_lean_static(tp, self.cfg)
            shutil.copy2(self.workspace.joinpath("lake-manifest.json"), tp.joinpath("lake-manifest.json"))

            bad_cnt_cfg = self._clone_cfg()
            bad_cnt_cfg["lean_spec"]["expected_theorem_count"] = True
            with self.assertRaises(VerificationError):
                audit_lean_static(tp, bad_cnt_cfg)

            mod_n = self.cfg["lean_spec"]["module"]
            thms = self.cfg["lean_spec"]["theorem_names"]
            ok_lines = "\n".join(f"'{mod_n}.{t}' does not depend on any axioms" for t in thms)
            for bad_stdout in (
                ok_lines + "\nClassical.choice note\n",
                ok_lines + f"\n'{mod_n}.extra' depends on axioms: [CustomAxiom]\n",
            ):
                sneaky_runner = self._mock_live_lean_runner(mod_n, thms, ver_stdout=bad_stdout)
                with self.assertRaises(VerificationError):
                    audit_lean_live(tp, self.cfg, runner=sneaky_runner)

        # L5/M3/L4: BF16 subnormal boundaries, GRN checks, V4^T V4 Gram, 2x2 Freivalds, expect_all_rejected
        sub_134 = Fraction(1, pow_int(2, 134))
        sub_3_134 = Fraction(3, pow_int(2, 134))
        sub_127_134 = Fraction(1, pow_int(2, 127)) + Fraction(1, pow_int(2, 134))
        self.assertEqual(bf16_round_q(sub_134), ZERO)
        self.assertEqual(bf16_round_q(sub_3_134), Fraction(1, pow_int(2, 132)))
        self.assertEqual(bf16_round_q(sub_127_134), Fraction(1, pow_int(2, 127)))

        for bad_map in ({sub_134: ONE}, {sub_3_134: ZERO}, {sub_127_134: ZERO}):
            with self.assertRaises(VerificationError):
                verify_pillar1(self.cfg, bf16_round_fn=lambda v, m=bad_map: m.get(v, bf16_round_q(v)))

        p1_cg_bool = self._clone_cfg()
        p1_cg_bool["pillar1_spec"]["cg_test_dims"] = [True, 2]
        with self.assertRaises(VerificationError):
            verify_pillar1(p1_cg_bool)

        p1_cut_bool = self._clone_cfg()
        p1_cut_bool["pillar1_spec"]["min_step_cut_factor"] = True
        with self.assertRaises(VerificationError):
            verify_pillar1(p1_cut_bool)

        p1_bad_dim = self._clone_cfg()
        p1_bad_dim["pillar1_spec"]["bimodal_head_dim"] = 16
        with self.assertRaises(VerificationError):
            verify_pillar1(p1_bad_dim)

        with self.assertRaises(VerificationError):
            verify_grn_residual_q(id_mat_q(2), id_mat_q(2), [ZERO, ZERO], [ONE, ZERO])
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(id_mat_q(2), id_mat_q(2), [ONE], [ONE, ZERO])
        c4_grn = id_mat_q(4)
        u4_grn = [ONE, ZERO, ZERO, ZERO]
        a4_grn = mat_add_q(c4_grn, outer_q(u4_grn, u4_grn))
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(a4_grn, c4_grn, u4_grn, u4_grn, L_low=[[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE], [ZERO, ZERO, ZERO]], R_low=[[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE], [ZERO, ZERO, ZERO]], c_val=ONE, r_cap=3)
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(a4_grn, c4_grn, u4_grn, u4_grn, L_low=[[ONE, ZERO], [ZERO, ONE], [ZERO, ZERO], [ZERO, ZERO]], R_low=[[ONE, ZERO], [ZERO, ONE], [ZERO, ZERO], [ZERO, ZERO]], c_val=ZERO, r_cap=2)
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(a4_grn, c4_grn, u4_grn, u4_grn, L_low=[[TWO], [ZERO], [ZERO], [ZERO]], R_low=[[ONE], [ZERO], [ZERO], [ZERO]], c_val=ONE, r_cap=True)
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(a4_grn, c4_grn, u4_grn, u4_grn, L_low=[[ONE]] * 4, R_low=[[ONE]] * 4, c_val=ONE, r_cap=2)
        with self.assertRaises(VerificationError):
            verify_grn_residual_q(
                mat_add_q(mat_scale_q(TWO, id_mat_q(4)), outer_q(u4_grn, u4_grn)),
                mat_scale_q(TWO, id_mat_q(4)),
                u4_grn,
                u4_grn,
                L_low=[[TWO, ZERO], [ZERO, TWO], [ZERO, ZERO], [ZERO, ZERO]],
                R_low=[[ONE, ZERO], [ZERO, ONE], [ZERO, ZERO], [ZERO, ZERO]],
                c_val=Fraction(4, 1),
                r_cap=2,
            )

        with self.assertRaises(VerificationError):
            verify_rank_collapse_floor_q(id_mat_q(2), id_mat_q(2), "exact")
        with self.assertRaises(VerificationError):
            verify_svd_exact_regime_q(id_mat_q(2), id_mat_q(2), [ONE, ONE], 1)

        p2_bad_h = self._clone_cfg()
        p2_bad_h["pillar2_spec"]["hadamard_orders"] = [True, 16]
        with self.assertRaises(VerificationError):
            verify_pillar2(p2_bad_h)
        p2_bad_r = self._clone_cfg()
        p2_bad_r["pillar2_spec"]["rank_caps"] = [True, 2]
        with self.assertRaises(VerificationError):
            verify_pillar2(p2_bad_r)
        p2_bad_v = self._clone_cfg()
        p2_bad_v["pillar2_spec"]["vandermonde_dim"] = 3
        p2_bad_v["pillar2_spec"]["vandermonde_nodes_q"] = ["1/1", "2/1", "3/1"]
        with self.assertRaises(VerificationError):
            verify_pillar2(p2_bad_v)
        p2_bad_xi = self._clone_cfg()
        p2_bad_xi["pillar2_spec"]["grn_v3_xi_den"] = 0
        with self.assertRaises(VerificationError):
            verify_pillar2(p2_bad_xi)

        with self.assertRaises(VerificationError):
            verify_pillar2(self.cfg, mat_inv_fn=lambda M: {ONE: id_mat_q(4)}.get(M[0][0], mat_inv_exact_q(M)))
        with self.assertRaises(VerificationError):
            verify_pillar2(self.cfg, mat_inv_fn=lambda M: {Fraction(4, 1): id_mat_q(4)}.get(M[0][0], mat_inv_exact_q(M)))

        for bad_fr in (
            {(-1, 5, 0, 0): True},
            {(-1, 5, 0, 1): False},
            {(3, -7, 0, 0): True},
            {(3, -7, 0, -1): False},
        ):
            with self.assertRaises(VerificationError):
                verify_pillar3(
                    self.cfg,
                    freivalds_fn=lambda row, v, p, m=bad_fr: m.get(
                        (row[0], row[1], v[0], v[1]),
                        freivalds_detect_mod(row, v, p),
                    ),
                )

        def _raise_verr():
            raise VerificationError("ok")

        with self.assertRaises(VerificationError):
            expect_all_rejected("no_raise", [_raise_verr, lambda: None])


def main(argv=None, verify_fn=verify_mode):
    args = list(sys.argv[1:] if argv is None else argv)
    if not args:
        args = ["--check"]
    allowed_flags = {"--write", "--check", "--test", "--static-lean", "--live-lean", "--json"}
    unknown = [a for a in args if a not in allowed_flags]
    require(not unknown, f"Unknown CLI argument(s): {unknown}")
    require(not ("--static-lean" in args and "--live-lean" in args), "Cannot specify both --static-lean and --live-lean")
    workspace = Path(__file__).resolve().parent
    mode_write = "--write" in args
    mode_check = "--check" in args
    mode_test = "--test" in args
    mode_json = "--json" in args
    use_static = "--static-lean" in args
    use_live = not use_static
    selected = (1 if mode_write else 0) + (1 if mode_check else 0) + (1 if mode_test else 0)
    if selected != 1:
        raise VerificationError("Specify exactly one of --write, --check, or --test")
    if mode_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestMesaNetAnd2DCA)
        res = unittest.TextTestRunner(verbosity=1, stream=sys.stdout).run(suite)
        if not res.wasSuccessful():
            return 1
        print("TESTS_PASSED=1 R5_CONTROLS=24 AST_AND_LEAN_LEXER=PASS")
        return 0
    if mode_json:
        verify_fn(workspace, live_lean=use_live, write_outputs=mode_write, emit_json=True)
    else:
        verify_fn(workspace, live_lean=use_live, write_outputs=mode_write)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
