#!/usr/bin/env python3
"""Hypersphere Tensors & Torus exact pure-Q verifier, wave-grid CPU simulator, and Lean 4.36.0 kernel auditor.

Covers:
  - Pillar 1 (Beyond-2D Tensors): Monarch-2 / TT rank-2 contractions vs FNS Kolmogorov bound,
    Cl^+(3,0) ~= H quaternion isomorphism & Euler 4-square identity, SU(2) -> SO(3),
    Cayley-Dickson octonions (Degen 8-square, Fano table, [e1,e2,e4]=2*e7 scan failure),
    and Niemeier A_8^3 (216 roots, |G_glue|=27, det=1) vs Leech (0 norm-2 roots).
  - Pillar 2 (Silicon-Hypersphere & Wave-Grid): Clifford torus T^2 -> S^3, Hopf S^3 -> S^2,
    Cayley 2x2 SO(2) conservation over 10^4 steps vs Euler blowup & binary32 drift,
    conformal stereographic metric, and 16x16 active-pixel spatial vs spectral wave-grid.
  - Pillar 3 (Klein V_4 Codon Torus): Klein V_4 (1056+1024+1024+992=4096), Pi_env (496+3600=4096),
    447/512 isotropy ceiling, 1/32 palindromic share, 705/256 wobble norm, U-debiasing,
    and statistical phylogenetic/numerology quarantine.
  - Pillar 4 (Historical-Corpus Anchor): Al-Biruni stereographic sphere/circle-line/rim invariants and
    Ibn Sina 2/1 flat-diagonal obstruction (c^2 != 2*a^2).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
import contextlib
from fractions import Fraction
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from typing import Any, Callable


EXPECTED_SPEC_MD_SHA256 = (
    "658035e28d0db59cf423a875494bc304a44d2ae9f5c61d19de4f145caa2408b9"
)

BANNED_PYTHON_IMPORTS = frozenset(
    {
        "numpy",
        "torch",
        "cuda",
        "math",
        "cmath",
        "random",
        "scipy",
        "sympy",
        "jax",
        "tensorflow",
        "cupy",
        "decimal",
        "statistics",
        "importlib",
        "builtins",
        "ctypes",
        "pickle",
        "marshal",
        "types",
        "inspect",
        "operator",
        "multiprocessing",
        "concurrent",
    }
)

BANNED_PYTHON_NAMES = frozenset(
    {
        "float",
        "complex",
        "pow",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "eval",
        "exec",
        "compile",
        "__import__",
        "__builtins__",
        "__dict__",
        "__globals__",
        "__subclasses__",
        "__class__",
        "__code__",
        "__closure__",
        "__loader__",
        "__spec__",
    }
)

BANNED_PYTHON_ATTRS = frozenset({"from_float", "from_decimal", "truediv"})

BANNED_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "dsimp",
    "simp",
    "omega",
    "native_decide",
    "bv_decide",
    "ac_rfl",
    "implemented_by",
    "set_option",
    "noncomputable",
    "run_cmd",
    "elab_rules",
    "elab",
    "macro_rules",
    "macro",
    "syntax",
    "initialize",
    "register_simp_attr",
    "csimp",
    "dbg_trace",
    "mkSorry",
    "addDecl",
    "Classical.choice",
    "Classical",
    "classical",
    "propext",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "unsafe",
    "opaque",
    "partial",
    "@[extern",
    "#eval",
    "#check",
    "#print",
)

BANNED_LEAN_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_])("
    + "|".join(re.escape(tok) for tok in BANNED_LEAN_TOKENS)
    + r")(?![A-Za-z0-9_])"
)
LEAN_IMPORT_RE = re.compile(r"(?<![A-Za-z0-9_])import(?![A-Za-z0-9_])")
RAW_HOME_RE = re.compile(r"(?:" + chr(47) + "ho" + "me" + chr(47) + r"|" + chr(47) + "Us" + "ers" + chr(47) + r")[A-Za-z0-9_.-]+")
STRICT_Q_RE = re.compile(r"^(?:0|-?[1-9][0-9]*)(?:/[1-9][0-9]*)?$")
INVISIBLE_UNICODE_RE = re.compile(r"[\u200b-\u200f\u202a-\u202e\u2060\ufeff]")
JSON_FENCE_RE = re.compile(r"```json\s*\n(.*?)\n```", re.DOTALL)


class VerificationError(RuntimeError):
    """Fail-closed exception raised when any study invariant or hygiene gate fails."""


def require_ok(cond: bool, message: str) -> None:
    """Fail-closed assertion replacement (kept free of bare Python assert)."""
    if not cond:
        raise VerificationError(message)


def require_strict_int(val: Any, name: str) -> int:
    """Enforce exact Python int type (rejecting bool/str/float)."""
    require_ok(type(val) is int, f"Expected strict int for {name}, got {type(val)!r}: {val!r}")
    return val


def strict_eq(a: Any, b: Any, message: str) -> None:
    """Enforce recursive type-strict equality rejecting bool == int tricks."""
    require_ok(type(a) is type(b), f"{message} (type {type(a)!r} != {type(b)!r})")
    if isinstance(a, dict):
        require_ok(set(a.keys()) == set(b.keys()), f"{message} (dict keys mismatch)")
        for k in a:
            strict_eq(a[k], b[k], f"{message} [key={k!r}]")
    elif isinstance(a, list):
        require_ok(len(a) == len(b), f"{message} (list len mismatch)")
        for idx, (va, vb) in enumerate(zip(a, b)):
            strict_eq(va, vb, f"{message} [idx={idx}]")
    else:
        require_ok(a == b, message)


def sha256_bytes(data: bytes) -> str:
    """Return lowercase SHA-256 hex digest for byte payload."""
    return hashlib.sha256(data).hexdigest()


def parse_q(text: Any) -> Fraction:
    """Parse an exact ASCII rational string 'p/q' or integer string without floats or bools."""
    require_ok(type(text) is str and bool(text), f"Invalid rational string: {text!r}")
    require_ok(STRICT_Q_RE.fullmatch(text) is not None, f"Malformed or non-ASCII rational syntax: {text!r}")
    parts = text.split("/")
    num = int(parts[0])
    den = int(parts[1]) if len(parts) == 2 else 1
    return Fraction(num, den)


def qdiv(a: Fraction | int, b: Fraction | int) -> Fraction:
    """Exact rational division a / b without ast.Div."""
    fa = a if type(a) is Fraction else Fraction(require_strict_int(a, "qdiv_a"), 1)
    fb = b if type(b) is Fraction else Fraction(require_strict_int(b, "qdiv_b"), 1)
    require_ok(fb.numerator != 0, "Zero divisor in qdiv")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def parse_strict_json(raw: str) -> Any:
    """Parse JSON while rejecting floats, NaN/Infinity, and duplicate object keys."""

    def reject_float(val: str) -> Any:
        raise VerificationError(f"JSON float literal forbidden: {val!r}")

    def reject_const(val: str) -> Any:
        raise VerificationError(f"JSON non-finite constant forbidden: {val!r}")

    def check_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            require_ok(k not in out, f"Duplicate JSON key: {k!r}")
            out[k] = v
        return out

    return json.loads(
        raw,
        parse_float=reject_float,
        parse_constant=reject_const,
        object_pairs_hook=check_pairs,
    )


def canonical_json_bytes(obj: Any) -> bytes:
    """Encode JSON object deterministically with LF ending."""
    return (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode("utf-8")


def load_spec_from_markdown(
    md_path: Path, expected_sha256: str = EXPECTED_SPEC_MD_SHA256
) -> tuple[dict[str, Any], str]:
    """Load and verify all locked hypersphere_tensors_torus_spec.md fields and SHA-256."""
    require_ok(md_path.is_file(), f"Missing hypersphere_tensors_torus_spec.md: {md_path.name}")
    raw_bytes = md_path.read_bytes()
    require_ok(b"\r" not in raw_bytes, "CRLF detected in hypersphere_tensors_torus_spec.md")
    actual_sha = sha256_bytes(raw_bytes)
    require_ok(
        actual_sha == expected_sha256,
        f"hypersphere_tensors_torus_spec.md SHA mismatch: {actual_sha} != {expected_sha256}",
    )
    text = raw_bytes.decode("utf-8")
    require_ok(RAW_HOME_RE.search(text) is None, "Raw user home path leak in hypersphere_tensors_torus_spec.md")
    blocks = JSON_FENCE_RE.findall(text)
    require_ok(len(blocks) == 1, f"Expected exactly 1 json block, got {len(blocks)}")
    cfg = parse_strict_json(blocks[0])
    require_ok(type(cfg) is dict, "Spec root must be a JSON object")

    strict_eq(cfg.get("schema"), "math0.spec.hypersphere_tensors_torus.v1", "Spec schema mismatch")
    strict_eq(cfg.get("study"), "hypersphere-tensors-torus", "Spec study mismatch")
    strict_eq(cfg.get("oracle_class"), "exact", "Spec oracle_class mismatch")
    strict_eq(cfg.get("execution_mode"), "cpu_only_pure_q_and_pure_init_lean436", "Spec execution_mode mismatch")
    strict_eq(cfg.get("expected_r5_controls"), 20, "Spec expected_r5_controls mismatch")
    strict_eq(
        cfg.get("verification_gates"),
        {
            "G1": "beyond_2d_tensors_verified",
            "G2": "silicon_hypersphere_and_wavegrid_verified",
            "G3": "klein_v4_codon_torus_and_biruni_verified",
            "G4": "lean_zero_axioms_and_pure_q_r5_audit_pass",
        },
        "Spec verification_gates mismatch",
    )
    gvs = cfg.get("gate_verification_scope")
    require_ok(type(gvs) is dict and set(gvs.keys()) == {"in_script_checks", "external_cli_gates"}, "Spec gate_verification_scope schema mismatch")
    require_ok(
        type(gvs["in_script_checks"]) is list and len(gvs["in_script_checks"]) == 8 and all(type(x) is str and x for x in gvs["in_script_checks"]),
        "Spec in_script_checks invalid",
    )
    require_ok(
        type(gvs["external_cli_gates"]) is list and len(gvs["external_cli_gates"]) == 3 and all(type(x) is str and x for x in gvs["external_cli_gates"]),
        "Spec external_cli_gates invalid",
    )
    for pkey in (
        "lean_spec",
        "pillar1_beyond_2d_tensors",
        "pillar2_silicon_hypersphere",
        "pillar3_klein_v4_codon_torus",
        "pillar4_heritage_biruni",
    ):
        require_ok(type(cfg.get(pkey)) is dict, f"Spec {pkey} must be a JSON object")

    ls = cfg["lean_spec"]
    strict_eq(ls.get("toolchain"), "leanprover/lean4:v4.36.0", "Spec lean toolchain mismatch")
    strict_eq(ls.get("module"), "HypersphereTensorsTorus", "Spec lean module mismatch")
    strict_eq(ls.get("verify_module"), "VerifyAxioms", "Spec lean verify_module mismatch")
    strict_eq(ls.get("allow_packages"), [], "Spec allow_packages must be []")
    strict_eq(ls.get("expected_theorem_count"), 22, "Spec expected_theorem_count must be 22")
    require_ok(
        type(ls.get("forbidden_axioms")) is list and len(ls["forbidden_axioms"]) >= 7,
        "Spec forbidden_axioms invalid",
    )
    p1 = cfg["pillar1_beyond_2d_tensors"]
    strict_eq(p1.get("leech_kissing"), 196560, "Spec leech_kissing mismatch")
    strict_eq(p1.get("leech_norm2_roots"), 0, "Spec leech_norm2_roots mismatch")
    p4 = cfg["pillar4_heritage_biruni"]
    require_ok(
        type(p4.get("biruni_sha256_prefix")) is str and len(p4["biruni_sha256_prefix"]) == 16,
        "Spec biruni_sha256_prefix invalid",
    )
    return cfg, actual_sha


def _collect_target_names(target: ast.AST) -> set[str]:
    """Collect assigned identifier names from any target pattern."""
    names: set[str] = set()
    for sub in ast.walk(target):
        if isinstance(sub, ast.Name):
            names.add(sub.id)
    return names


def _check_scope_duplicate_defs(stmts: list[ast.stmt]) -> None:
    """Reject duplicate def/async def/class definitions within the same lexical scope."""
    seen: set[str] = set()
    stack: list[ast.stmt] = list(stmts)
    while stack:
        st = stack.pop()
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in seen, f"Duplicate definition in scope forbidden: {st.name!r}")
            seen.add(st.name)
            _check_scope_duplicate_defs(st.body)
        elif isinstance(st, ast.If):
            stack.extend(st.body)
            stack.extend(st.orelse)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            stack.extend(st.body)
            stack.extend(st.orelse)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            stack.extend(st.body)
        elif isinstance(st, ast.Try):
            stack.extend(st.body)
            stack.extend(st.orelse)
            stack.extend(st.finalbody)
            for h in st.handlers:
                stack.extend(h.body)
        elif hasattr(ast, "Match") and isinstance(st, ast.Match):
            for mc in st.cases:
                stack.extend(mc.body)


def check_python_hygiene(script_path: Path) -> dict[str, Any]:
    """Check Python AST for zero floats/complex, Div/Pow/Assert, aliases, dunders, CRLF, and home leaks."""
    raw = script_path.read_bytes()
    require_ok(b"\r" not in raw, f"CRLF detected in {script_path.name}")
    src = raw.decode("utf-8")
    require_ok(RAW_HOME_RE.search(src) is None, f"Raw home path leak in {script_path.name}")
    tree = ast.parse(src, filename=script_path.name)
    _check_scope_duplicate_defs(tree.body)

    float_nodes = 0
    complex_nodes = 0
    div_nodes = 0
    pow_nodes = 0
    assert_nodes = 0
    banned_imports: list[str] = []
    frac_aliases: set[str] = set()
    frac_mod_aliases: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            t_repr = repr(type(node.value))
            if t_repr == "<class 'fl" + "oat'>":
                float_nodes += 1
            elif t_repr == "<class 'comp" + "lex'>":
                complex_nodes += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
        elif isinstance(node, ast.Pow):
            pow_nodes += 1
        elif isinstance(node, ast.Assert):
            assert_nodes += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_PYTHON_IMPORTS:
                    banned_imports.append(alias.name)
                if alias.name == "fractions":
                    frac_mod_aliases.add(alias.asname or "fractions")
        elif isinstance(node, ast.ImportFrom):
            for alias in node.names:
                require_ok(alias.name != "*", f"Wildcard import forbidden: from {node.module} import *")
                if node.module == "fractions" and alias.name == "Fraction":
                    frac_aliases.add(alias.asname or "Fraction")
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_PYTHON_IMPORTS:
                    banned_imports.append(node.module)
        elif isinstance(node, ast.Name):
            require_ok(node.id not in BANNED_PYTHON_NAMES, f"Forbidden Python name: {node.id!r}")
        elif isinstance(node, ast.Attribute):
            require_ok(
                not (node.attr.startswith("__") and node.attr.endswith("__")),
                f"Forbidden dunder attribute access: .{node.attr}",
            )
            require_ok(
                node.attr not in BANNED_PYTHON_ATTRS,
                f"Forbidden float/division attribute: .{node.attr}",
            )

    def _expr_has_frac(expr: ast.AST) -> bool:
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Name) and sub.id in frac_aliases:
                return True
            if (
                isinstance(sub, ast.Attribute)
                and sub.attr == "Fraction"
                and isinstance(sub.value, ast.Name)
                and sub.value.id in frac_mod_aliases
            ):
                return True
        return False

    def _expr_has_mod(expr: ast.AST) -> bool:
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Name) and sub.id in frac_mod_aliases:
                return True
        return False

    # Fixpoint alias tracking across Assign, AnnAssign, NamedExpr, For, With, comprehension, Match
    changed = True
    all_nodes = list(ast.walk(tree))
    while changed:
        changed = False
        for node in all_nodes:
            if isinstance(node, ast.Assign):
                if _expr_has_frac(node.value):
                    for t in node.targets:
                        before = len(frac_aliases)
                        frac_aliases.update(_collect_target_names(t))
                        changed = changed or len(frac_aliases) > before
                if _expr_has_mod(node.value):
                    for t in node.targets:
                        before = len(frac_mod_aliases)
                        frac_mod_aliases.update(_collect_target_names(t))
                        changed = changed or len(frac_mod_aliases) > before
            elif isinstance(node, ast.AnnAssign) and node.value is not None:
                if _expr_has_frac(node.value):
                    before = len(frac_aliases)
                    frac_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_aliases) > before
                if _expr_has_mod(node.value):
                    before = len(frac_mod_aliases)
                    frac_mod_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_mod_aliases) > before
            elif isinstance(node, ast.NamedExpr):
                if _expr_has_frac(node.value):
                    before = len(frac_aliases)
                    frac_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_aliases) > before
                if _expr_has_mod(node.value):
                    before = len(frac_mod_aliases)
                    frac_mod_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_mod_aliases) > before
            elif isinstance(node, (ast.For, ast.comprehension)):
                if _expr_has_frac(node.iter):
                    before = len(frac_aliases)
                    frac_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_aliases) > before
                if _expr_has_mod(node.iter):
                    before = len(frac_mod_aliases)
                    frac_mod_aliases.update(_collect_target_names(node.target))
                    changed = changed or len(frac_mod_aliases) > before
            elif isinstance(node, ast.With):
                for item in node.items:
                    if item.optional_vars is not None:
                        if _expr_has_frac(item.context_expr):
                            before = len(frac_aliases)
                            frac_aliases.update(_collect_target_names(item.optional_vars))
                            changed = changed or len(frac_aliases) > before
                        if _expr_has_mod(item.context_expr):
                            before = len(frac_mod_aliases)
                            frac_mod_aliases.update(_collect_target_names(item.optional_vars))
                            changed = changed or len(frac_mod_aliases) > before
            elif hasattr(ast, "Match") and isinstance(node, ast.Match):
                if _expr_has_frac(node.subject):
                    for mc in node.cases:
                        for sub in ast.walk(mc.pattern):
                            if isinstance(sub, ast.MatchAs) and sub.name is not None and sub.name not in frac_aliases:
                                frac_aliases.add(sub.name)
                                changed = True
                if _expr_has_mod(node.subject):
                    for mc in node.cases:
                        for sub in ast.walk(mc.pattern):
                            if isinstance(sub, ast.MatchAs) and sub.name is not None and sub.name not in frac_mod_aliases:
                                frac_mod_aliases.add(sub.name)
                                changed = True

    for node in all_nodes:
        if isinstance(node, ast.Call):
            require_ok(
                isinstance(node.func, (ast.Name, ast.Attribute)),
                f"Indirect dynamic call forbidden at line {node.lineno}",
            )
            is_frac_call = (
                isinstance(node.func, ast.Name) and node.func.id in frac_aliases
            ) or (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "Fraction"
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id in frac_mod_aliases
            )
            if is_frac_call:
                for arg in list(node.args) + [kw.value for kw in node.keywords]:
                    require_ok(
                        not isinstance(arg, (ast.JoinedStr, ast.Starred)),
                        "Dynamic string/starred argument forbidden in Fraction(...)",
                    )
                    if isinstance(arg, ast.Constant):
                        require_ok(
                            type(arg.value) is int,
                            f"Non-integer constant forbidden in Fraction(...): {arg.value!r}",
                        )

    require_ok(float_nodes == 0, f"Forbidden float literals in Python AST: {float_nodes}")
    require_ok(complex_nodes == 0, f"Forbidden complex literals in Python AST: {complex_nodes}")
    require_ok(div_nodes == 0, f"Forbidden ast.Div operators in Python AST: {div_nodes}")
    require_ok(pow_nodes == 0, f"Forbidden ast.Pow operators in Python AST: {pow_nodes}")
    require_ok(assert_nodes == 0, f"Forbidden bare assert statements in Python AST: {assert_nodes}")
    require_ok(not banned_imports, f"Forbidden imports: {banned_imports}")
    return {
        "float_nodes": float_nodes,
        "complex_nodes": complex_nodes,
        "div_nodes": div_nodes,
        "pow_nodes": pow_nodes,
        "assert_nodes": assert_nodes,
        "banned_imports": banned_imports,
        "script_sha256": sha256_bytes(raw),
    }


def check_workspace_hygiene(track_dir: Path) -> None:
    """Recursively enforce zero .lake, zero __pycache__, zero symlinks, LF line endings, and no raw home paths."""
    stack: list[Path] = [track_dir]
    while stack:
        cur = stack.pop()
        for item in sorted(cur.iterdir()):
            rel = str(item.relative_to(track_dir))
            require_ok(not item.is_symlink(), f"Symlink forbidden in workspace: {rel}")
            require_ok(item.name != ".lake", f".lake directory must not remain in track workspace: {rel}")
            require_ok(item.name != "__pycache__", f"__pycache__ must not remain in track workspace: {rel}")
            if item.is_dir():
                stack.append(item)
                continue
            require_ok(
                item.suffix not in {".pyc", ".pyo", ".so", ".dll", ".olean", ".ilean"},
                f"Forbidden compiled artifact in workspace: {rel}",
            )
            if item.is_file():
                raw = item.read_bytes()
                require_ok(b"\r" not in raw, f"CRLF forbidden in {rel}")
                text = raw.decode("utf-8")
                require_ok(RAW_HOME_RE.search(text) is None, f"Raw home path leak in {rel}")
                require_ok(INVISIBLE_UNICODE_RE.search(text) is None, f"Invisible Unicode char in {rel}")


def _is_lean_ident_char(ch: str) -> bool:
    """Return True if ch continues a Lean identifier (making trailing ' a prime suffix)."""
    return ch.isalnum() or ch in {"_", "'"}


def strip_lean_comments_and_strings(src: str) -> str:
    """Stateful scanner stripping Lean `--`, nested `/- -/`, chars, raw strings, and interpolated text."""
    require_ok(INVISIBLE_UNICODE_RE.search(src) is None, "Invisible Unicode character forbidden in Lean source")
    out: list[str] = []
    i = 0
    n = len(src)
    # Track interpolated string stack: each entry is open brace depth inside { ... }
    interp_stack: list[int] = []

    def skip_std_string_chunk(start_idx: int, allow_interp: bool) -> tuple[int, bool]:
        """Scan inside `"..."` from start_idx; return (next_idx, paused_for_interp)."""
        k = start_idx
        while k < n:
            sc = src[k]
            if sc == "\\":
                k += 2
            elif allow_interp and sc == "{":
                return k + 1, True
            elif sc == '"':
                return k + 1, False
            else:
                if sc == "\n":
                    out.append("\n")
                k += 1
        raise VerificationError("Unclosed Lean string literal")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if interp_stack and ch == "{":
            interp_stack[-1] += 1
            out.append("{")
            i += 1
        elif interp_stack and ch == "}":
            interp_stack[-1] -= 1
            out.append("}")
            i += 1
            if interp_stack[-1] == 0:
                interp_stack.pop()
                next_i, paused = skip_std_string_chunk(i, allow_interp=True)
                i = next_i
                if paused:
                    interp_stack.append(1)
                    out.append(" ")
                else:
                    out.append('""')
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                c1 = src[i]
                c2 = src[i + 1] if i + 1 < n else ""
                if c1 == "/" and c2 == "-":
                    depth += 1
                    i += 2
                elif c1 == "-" and c2 == "/":
                    depth -= 1
                    i += 2
                else:
                    if c1 == "\n":
                        out.append("\n")
                    i += 1
            require_ok(depth == 0, "Unclosed Lean block comment /-")
        elif ch in {"s", "m", "v"} and nxt == "!" and (i + 2 < n and src[i + 2] == '"') and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            next_i, paused = skip_std_string_chunk(i + 3, allow_interp=True)
            i = next_i
            if paused:
                interp_stack.append(1)
                out.append(" ")
            else:
                out.append('""')
        elif ch == "r" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            h = i + 1
            while h < n and src[h] == "#":
                h += 1
            hashes = h - (i + 1)
            if h < n and src[h] == '"':
                close_seq = '"' + ("#" * hashes)
                end_pos = src.find(close_seq, h + 1)
                require_ok(end_pos != -1, "Unclosed Lean raw string literal")
                for c in src[h + 1 : end_pos]:
                    if c == "\n":
                        out.append("\n")
                i = end_pos + len(close_seq)
                out.append('""')
                continue
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            j = i + 1
            if j < n and src[j] == "\\":
                j += 2
            elif j < n and src[j] != "'":
                j += 1
            require_ok(j < n and src[j] == "'", "Unclosed or malformed Lean Char literal")
            i = j + 1
            out.append("''")
        elif ch == '"':
            next_i, _ = skip_std_string_chunk(i + 1, allow_interp=False)
            i = next_i
            out.append('""')
        else:
            out.append(ch)
            i += 1

    require_ok(not interp_stack, "Unclosed Lean interpolated string expression")
    return "".join(out)


def parse_axiom_audit_log(log_text: str, module: str, theorem_names: list[str], forbidden_axioms: list[str]) -> list[str]:
    """Verify VerifyAxioms output: exact theorems present and strictly zero axioms."""
    pat = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")
    seen: list[str] = []
    for raw_line in log_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m = pat.match(line)
        if m is None:
            bad_hits = [bad for bad in forbidden_axioms if bad in line]
            prefix = f"Forbidden axiom {bad_hits[0]!r}" if bad_hits else "Unexpected axiom audit line"
            raise VerificationError(f"{prefix}: {line!r}")
        seen.append(m.group(1))
    expected = [f"{module}.{name}" for name in theorem_names]
    require_ok(seen == expected, f"Axiom log theorem mismatch: got={len(seen)} expected={len(expected)}")
    return seen


def extract_lean_nat_constants(stripped_src: str) -> dict[str, int]:
    """Extract `def <name> : Nat := <int>` bindings from stripped Lean source, rejecting duplicates."""
    out: dict[str, int] = {}
    for m in re.finditer(r"(?m)^\s*def\s+([A-Za-z0-9_]+)\s*:\s*Nat\s*:=\s*([0-9]+)\b", stripped_src):
        name = m.group(1)
        require_ok(name not in out, f"Duplicate Lean Nat constant definition: {name!r}")
        out[name] = int(m.group(2))
    return out


def check_lean_static(track_dir: Path, prereg: dict[str, Any]) -> dict[str, Any]:
    """Audit Lean 4.36.0 pure-Init project structure, AST/lexer hygiene, and cross-bindings."""
    lean_spec = prereg["lean_spec"]
    module = str(lean_spec["module"])
    verify_mod = str(lean_spec["verify_module"])
    theorem_names = list(lean_spec["theorem_names"])
    require_ok(
        len(theorem_names) == require_strict_int(lean_spec["expected_theorem_count"], "expected_theorem_count"),
        "Spec theorem_names count mismatch",
    )

    tc_path = track_dir.joinpath("lean-toolchain")
    require_ok(tc_path.is_file(), "Missing lean-toolchain")
    tc_val = tc_path.read_text(encoding="utf-8").strip()
    require_ok(tc_val == lean_spec["toolchain"], f"Toolchain mismatch: {tc_val!r}")

    lakefile_path = track_dir.joinpath("lakefile.toml")
    require_ok(lakefile_path.is_file(), "Missing lakefile.toml")
    lake_raw = lakefile_path.read_text(encoding="utf-8")
    require_ok(INVISIBLE_UNICODE_RE.search(lake_raw) is None, "Invisible Unicode char in lakefile.toml")
    lake_cfg = tomllib.loads(lake_raw)
    require_ok(
        set(lake_cfg.keys()) <= {"name", "version", "defaultTargets", "packages", "require", "lean_lib"},
        f"Forbidden extra keys in lakefile.toml: {sorted(lake_cfg.keys())}",
    )
    require_ok(lake_cfg.get("name") == module, "lakefile.toml package name mismatch")
    require_ok(lake_cfg.get("defaultTargets") == [module], "lakefile.toml defaultTargets mismatch")
    require_ok(lake_cfg.get("packages", []) == [], "lakefile.toml must have zero external packages")
    require_ok(lake_cfg.get("require", []) == [], "lakefile.toml must have zero [[require]] dependencies")
    libs = lake_cfg.get("lean_lib", [])
    require_ok(
        type(libs) is list
        and len(libs) == 1
        and type(libs[0]) is dict
        and libs[0].get("name") == module
        and set(libs[0].keys()) <= {"name", "roots"},
        "lakefile.toml lean_lib must specify exact module without compiler override flags",
    )

    manifest_path = track_dir.joinpath("lake-manifest.json")
    require_ok(manifest_path.is_file(), "Missing lake-manifest.json")
    manifest_raw = manifest_path.read_text(encoding="utf-8")
    require_ok(INVISIBLE_UNICODE_RE.search(manifest_raw) is None, "Invisible Unicode char in lake-manifest.json")
    manifest = parse_strict_json(manifest_raw)
    require_ok(
        type(manifest) is dict
        and set(manifest.keys()) <= {"version", "packagesDir", "packages", "name", "lakeDir"}
        and manifest.get("name") == module
        and manifest.get("packages") == [],
        "lake-manifest.json must be pure empty-packages manifest",
    )

    lean_path = track_dir.joinpath(f"{module}.lean")
    verify_path = track_dir.joinpath(f"{verify_mod}.lean")
    audit_path = track_dir.joinpath("axiom_audit.log")
    require_ok(lean_path.is_file(), f"Missing {module}.lean")
    require_ok(verify_path.is_file(), f"Missing {verify_mod}.lean")
    require_ok(audit_path.is_file(), "Missing axiom_audit.log")

    lean_raw = lean_path.read_bytes()
    lean_stripped = strip_lean_comments_and_strings(lean_raw.decode("utf-8"))
    bad_main = BANNED_LEAN_TOKEN_RE.search(lean_stripped)
    if bad_main is not None:
        raise VerificationError(f"Banned token in {module}.lean: {bad_main.group(0)}")
    require_ok(
        LEAN_IMPORT_RE.search(lean_stripped) is None,
        f"Forbidden import in pure-Init {module}.lean",
    )
    require_ok(
        re.search(r"(?<![A-Za-z0-9_])decide\s*\+\s*native", lean_stripped) is None,
        f"Banned decide + native in {module}.lean",
    )

    all_decls = re.findall(
        r"(?:^|[\n;])\s*(?:private\s+|protected\s+)?(?:def|theorem|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)",
        lean_stripped,
    )
    require_ok(len(all_decls) == len(set(all_decls)), f"Duplicate declaration name in {module}.lean")

    found_theorems = re.findall(r"(?:^|[\n;])\s*(?:protected\s+)?theorem\s+([A-Za-z0-9_']+)", lean_stripped)
    require_ok(
        sorted(found_theorems) == sorted(theorem_names),
        f"Theorem mismatch: found={len(found_theorems)} expected={len(theorem_names)}",
    )

    # Cross-bind ALL numeric constants between Lean defs and specification JSON
    lean_nats = extract_lean_nat_constants(lean_stripped)
    p1 = prereg["pillar1_beyond_2d_tensors"]
    p3 = prereg["pillar3_klein_v4_codon_torus"]
    p4 = prereg["pillar4_heritage_biruni"]
    expected_bindings = {
        "monarchP": require_strict_int(p1["monarch2_p"], "monarch2_p"),
        "monarchQ": require_strict_int(p1["monarch2_q"], "monarch2_q"),
        "monarchN": require_strict_int(p1["monarch2_n"], "monarch2_n"),
        "monarchParams": require_strict_int(p1["monarch2_params"], "monarch2_params"),
        "denseParams": require_strict_int(p1["dense_params"], "dense_params"),
        "fnsSeedBits": require_strict_int(p1["fns_seed_bits"], "fns_seed_bits"),
        "fnsSeedBytes": require_strict_int(p1["fns_seed_bytes"], "fns_seed_bytes"),
        "a8Rank": require_strict_int(p1["a8_rank"], "a8_rank"),
        "a8Det": require_strict_int(p1["a8_det"], "a8_det"),
        "a8CoxeterH": require_strict_int(p1["a8_coxeter_h"], "a8_coxeter_h"),
        "a8Roots": require_strict_int(p1["a8_roots"], "a8_roots"),
        "a8CubedRank": require_strict_int(p1["a8_cubed_rank"], "a8_cubed_rank"),
        "a8CubedRoots": require_strict_int(p1["a8_cubed_roots"], "a8_cubed_roots"),
        "a8CubedGlueOrder": require_strict_int(p1["a8_cubed_glue_order"], "a8_cubed_glue_order"),
        "a8CubedDet": require_strict_int(p1["a8_cubed_det"], "a8_cubed_det"),
        "leechNorm2Roots": require_strict_int(p1["leech_norm2_roots"], "leech_norm2_roots"),
        "leechKissing": require_strict_int(p1["leech_kissing"], "leech_kissing"),
        "kleinCodons": require_strict_int(p3["codons_n"], "codons_n"),
        "kleinMatrixDim": require_strict_int(p3["matrix_dim"], "matrix_dim"),
        "kleinDimPP": require_strict_int(p3["irrep_dims"]["W_pp"], "W_pp"),
        "kleinDimPM": require_strict_int(p3["irrep_dims"]["W_pm"], "W_pm"),
        "kleinDimMP": require_strict_int(p3["irrep_dims"]["W_mp"], "W_mp"),
        "kleinDimMM": require_strict_int(p3["irrep_dims"]["W_mm"], "W_mm"),
        "kleinEnvRank": require_strict_int(p3["envelope_split"]["env"], "env"),
        "kleinNonEnvRank": require_strict_int(p3["envelope_split"]["nonenv"], "nonenv"),
        "kleinIsotropyNum": parse_q(p3["isotropy_ceiling_q"]).numerator,
        "kleinIsotropyDen": parse_q(p3["isotropy_ceiling_q"]).denominator,
        "kleinPalNum": parse_q(p3["palindromic_quantum_q"]).numerator,
        "kleinPalDen": parse_q(p3["palindromic_quantum_q"]).denominator,
        "kleinWobbleNum": parse_q(p3["wobble_norm_q"]).numerator,
        "kleinWobbleDen": parse_q(p3["wobble_norm_q"]).denominator,
        "biruniTokens": require_strict_int(p4["biruni_tokens"], "biruni_tokens"),
    }
    require_ok(
        set(lean_nats.keys()) == set(expected_bindings.keys()),
        f"Unbound or missing Lean Nat defs: extra={sorted(set(lean_nats) - set(expected_bindings))} missing={sorted(set(expected_bindings) - set(lean_nats))}",
    )
    for lname, pval in expected_bindings.items():
        require_ok(
            lean_nats.get(lname) == pval,
            f"Lean/prereg constant mismatch for {lname}: {lean_nats.get(lname)} != {pval}",
        )

    verify_stripped = strip_lean_comments_and_strings(verify_path.read_text(encoding="utf-8"))
    for v_line in verify_stripped.splitlines():
        s_line = v_line.strip()
        if not s_line:
            continue
        require_ok(
            s_line == f"import {module}" or re.fullmatch(rf"#print\s+axioms\s+{re.escape(module)}\.[A-Za-z0-9_']+", s_line) is not None,
            f"Unexpected statement in {verify_mod}.lean: {s_line!r}",
        )
    v_imports = re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)\s*$", verify_stripped)
    require_ok(v_imports == [module], f"{verify_mod}.lean imports must be exactly [{module!r}]")
    v_prints = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$", verify_stripped)
    expected_prints = [f"{module}.{name}" for name in theorem_names]
    require_ok(v_prints == expected_prints, f"{verify_mod}.lean #print axioms list mismatch")

    audit_text = audit_path.read_text(encoding="utf-8")
    seen_log = parse_axiom_audit_log(
        audit_text, module, theorem_names, list(lean_spec["forbidden_axioms"])
    )
    return {
        "module": module,
        "theorem_count": len(seen_log),
        "lean_sha256": sha256_bytes(lean_raw),
        "verify_sha256": sha256_bytes(verify_path.read_bytes()),
        "audit_log_sha256": sha256_bytes(audit_path.read_bytes()),
        "constants_bound": len(expected_bindings),
    }


CmdRunner = Callable[[list[str], Path, dict[str, str]], tuple[int, str, str]]


def default_cmd_runner(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
    """Run external command safely in clean subprocess without shell invocation."""
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, check=False)
    return proc.returncode, proc.stdout, proc.stderr


def run_live_lean_verification(
    track_dir: Path,
    prereg: dict[str, Any],
    cmd_runner: CmdRunner = default_cmd_runner,
) -> dict[str, Any]:
    """Build Lean 4.36.0 module and run leanchecker --fresh + VerifyAxioms in isolated tempdir."""
    lean_spec = prereg["lean_spec"]
    module = str(lean_spec["module"])
    verify_mod = str(lean_spec["verify_module"])
    theorem_names = list(lean_spec["theorem_names"])
    forbidden_axioms = list(lean_spec["forbidden_axioms"])

    env = dict(os.environ)
    elan_bin = str(Path.home().joinpath(".elan", "bin"))
    if Path(elan_bin).is_dir():
        env["PATH"] = env.get("PATH", "") + os.pathsep + elan_bin

    with tempfile.TemporaryDirectory(prefix="htt_live_lean_") as tmp_str:
        tmp = Path(tmp_str)
        for fname in (
            "lean-toolchain",
            "lakefile.toml",
            "lake-manifest.json",
            f"{module}.lean",
            f"{verify_mod}.lean",
        ):
            shutil.copy2(track_dir.joinpath(fname), tmp.joinpath(fname))

        rc_ver, out_v, err_v = cmd_runner(["lake", "env", "lean", "--version"], tmp, env)
        lean_ver = out_v.strip()
        require_ok(
            rc_ver == 0 and "4.36.0" in lean_ver,
            f"Unexpected Lean version (rc={rc_ver}): {err_v or lean_ver}",
        )

        rc_build, out_b, err_b = cmd_runner(["lake", "build"], tmp, env)
        require_ok(rc_build == 0, f"lake build failed (rc={rc_build}): {err_b or out_b}")

        rc_chk, out_c, err_c = cmd_runner(
            ["lake", "env", "leanchecker", "--fresh", module], tmp, env
        )
        require_ok(rc_chk == 0, f"leanchecker --fresh failed (rc={rc_chk}): {err_c or out_c}")

        rc_ax, out_a, err_a = cmd_runner(
            ["lake", "env", "lean", f"{verify_mod}.lean"], tmp, env
        )
        require_ok(rc_ax == 0, f"VerifyAxioms.lean failed (rc={rc_ax}): {err_a or out_a}")

        seen = parse_axiom_audit_log(out_a, module, theorem_names, forbidden_axioms)
        disk_log = track_dir.joinpath("axiom_audit.log").read_text(encoding="utf-8")
        require_ok(
            out_a.replace("\r\n", "\n").strip() == disk_log.strip(),
            "Live VerifyAxioms output differs from pinned axiom_audit.log",
        )
        return {
            "lean_version": lean_ver,
            "lake_build_rc": rc_build,
            "leanchecker_rc": rc_chk,
            "verify_axioms_rc": rc_ax,
            "verified_theorems": len(seen),
        }


# ============================================================================
# Exact Algebra Primitives (Pure int / Fraction, Zero Floats / Div / Pow)
# ============================================================================

def quat_mul(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Exact Hamilton quaternion product over Z^4."""
    pw, px, py, pz = p
    qw, qx, qy, qz = q
    return (
        pw * qw - px * qx - py * qy - pz * qz,
        pw * qx + px * qw + py * qz - pz * qy,
        pw * qy - px * qz + py * qw + pz * qx,
        pw * qz + px * qy - py * qx + pz * qw,
    )


def quat_conj(q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Exact quaternion conjugate."""
    return (q[0], -q[1], -q[2], -q[3])


def quat_norm(q: tuple[int, int, int, int]) -> int:
    """Exact quaternion squared norm."""
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def cl30_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Exact 8-basis Cl(3,0) geometric product over (s, e1, e2, e3, e12, e13, e23, e123)."""
    as_, a1, a2, a3, a12, a13, a23, a123 = a
    bs, b1, b2, b3, b12, b13, b23, b123 = b
    return (
        as_ * bs + a1 * b1 + a2 * b2 + a3 * b3 - a12 * b12 - a13 * b13 - a23 * b23 - a123 * b123,
        as_ * b1 + a1 * bs - a2 * b12 - a3 * b13 + a12 * b2 + a13 * b3 - a23 * b123 - a123 * b23,
        as_ * b2 + a1 * b12 + a2 * bs - a3 * b23 - a12 * b1 + a13 * b123 + a23 * b3 + a123 * b13,
        as_ * b3 + a1 * b13 + a2 * b23 + a3 * bs - a12 * b123 - a13 * b1 - a23 * b2 - a123 * b12,
        as_ * b12 + a1 * b2 - a2 * b1 + a3 * b123 + a12 * bs - a13 * b23 + a23 * b13 + a123 * b3,
        as_ * b13 + a1 * b3 - a2 * b123 - a3 * b1 + a12 * b23 + a13 * bs - a23 * b12 - a123 * b2,
        as_ * b23 + a1 * b123 + a2 * b3 - a3 * b2 - a12 * b13 + a13 * b12 + a23 * bs + a123 * b1,
        as_ * b123 + a1 * b23 - a2 * b13 + a3 * b12 + a12 * b3 - a13 * b2 + a23 * b1 + a123 * bs,
    )


def so3_mat(q: tuple[int, int, int, int]) -> list[list[int]]:
    """Homogeneous SO(3) rotation matrix of quaternion q scaled by quat_norm(q)."""
    w, x, y, z = q
    return [
        [w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)],
        [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)],
        [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z],
    ]


def mat3_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    """Exact 3x3 integer matrix multiplication."""
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def mat3_det(m: list[list[int]]) -> int:
    """Exact 3x3 determinant."""
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def oct_mul(x: tuple[int, ...], y: tuple[int, ...]) -> tuple[int, ...]:
    """Exact Cayley-Dickson octonion product over Z^8."""
    a = (x[0], x[1], x[2], x[3])
    b = (x[4], x[5], x[6], x[7])
    c = (y[0], y[1], y[2], y[3])
    d = (y[4], y[5], y[6], y[7])
    lo_1 = quat_mul(a, c)
    lo_2 = quat_mul(quat_conj(d), b)
    hi_1 = quat_mul(d, a)
    hi_2 = quat_mul(b, quat_conj(c))
    return (
        lo_1[0] - lo_2[0],
        lo_1[1] - lo_2[1],
        lo_1[2] - lo_2[2],
        lo_1[3] - lo_2[3],
        hi_1[0] + hi_2[0],
        hi_1[1] + hi_2[1],
        hi_1[2] + hi_2[2],
        hi_1[3] + hi_2[3],
    )


def oct_norm(x: tuple[int, ...]) -> int:
    """Exact octonion squared norm."""
    return sum(v * v for v in x)


def oct_basis(idx: int) -> tuple[int, ...]:
    """Return basis unit e_idx in O."""
    return tuple(1 if i == idx else 0 for i in range(8))


def mat_det_exact(mat_in: list[list[Fraction]]) -> Fraction:
    """Exact matrix determinant via Gaussian elimination over Fraction."""
    n = len(mat_in)
    mat = [list(row) for row in mat_in]
    det = Fraction(1)
    for col in range(n):
        piv = mat[col][col]
        require_ok(piv != 0, "Singular matrix in exact det")
        det *= piv
        for r in range(col + 1, n):
            factor = qdiv(mat[r][col], piv)
            for c in range(col, n):
                mat[r][c] -= factor * mat[col][c]
    return det


def exact_int_det(mat_in: list[list[Fraction]]) -> int:
    """Exact integer determinant asserting denominator == 1."""
    det = mat_det_exact(mat_in)
    require_ok(det.denominator == 1, "Exact integer determinant violated")
    return det.numerator


def cartan_det_an(n: int) -> int:
    """Exact determinant of A_n Cartan matrix."""
    mat = [[Fraction(2 if i == j else (-1 if abs(i - j) == 1 else 0)) for j in range(n)] for i in range(n)]
    return exact_int_det(mat)


def verify_monarch_dims(p: int, q: int, n: int, monarch_params: int, dense_params: int) -> None:
    """Verify Monarch-2 factorization dimensions p*q=n and p*q*(p+q) parameter scaling."""
    p = require_strict_int(p, "monarch2_p")
    q = require_strict_int(q, "monarch2_q")
    n = require_strict_int(n, "monarch2_n")
    monarch_params = require_strict_int(monarch_params, "monarch2_params")
    dense_params = require_strict_int(dense_params, "dense_params")
    require_ok(p * q == n, "Monarch p*q != n")
    require_ok(p * q * (p + q) == monarch_params, "Monarch param count mismatch (must equal p*q*(p+q))")
    require_ok(n * n == dense_params, "Dense param count mismatch")


def tt2_contract(
    g1: list[list[list[Fraction]]],
    g2: list[list[list[Fraction]]],
    p: int,
    q: int,
    chi: int,
) -> list[list[Fraction]]:
    """Contract exact 2-core Tensor-Train G1[p,p,chi] * G2[chi,q,q] into (p*q)x(p*q) matrix."""
    out: list[list[Fraction]] = []
    for i1 in range(p):
        for i2 in range(q):
            row: list[Fraction] = []
            for j1 in range(p):
                for j2 in range(q):
                    row.append(sum((g1[i1][j1][r] * g2[r][i2][j2] for r in range(chi)), Fraction(0)))
            out.append(row)
    return out


def verify_tt_rank2_kronecker_sum(
    p: int = 3,
    q: int = 2,
    chi: int = 2,
    b_scale: int = 1,
) -> tuple[int, int]:
    """Verify exact TT chi=2 Kronecker-sum representation and rank-2 unfolding minor."""
    p = require_strict_int(p, "tt_p")
    q = require_strict_int(q, "tt_q")
    chi = require_strict_int(chi, "tt_chi")
    require_ok(p >= 2 and q >= 2 and chi >= 1, "Invalid TT dimensions")
    a_mat = [
        [Fraction(i + 1) if i == j else Fraction((i + 1) if j == (i + 1) % p else 0) for j in range(p)]
        for i in range(p)
    ]
    b_mat = [
        [Fraction(b_scale * (2 * i + 3)) if i == j else Fraction(b_scale) for j in range(q)]
        for i in range(q)
    ]
    kron = [
        [
            (a_mat[i1][j1] if i2 == j2 else Fraction(0))
            + (b_mat[i2][j2] if i1 == j1 else Fraction(0))
            for j1 in range(p)
            for j2 in range(q)
        ]
        for i1 in range(p)
        for i2 in range(q)
    ]
    g1 = [
        [
            [
                a_mat[i1][j1] if r == 0 else (Fraction(1 if i1 == j1 else 0) if r == 1 else Fraction(0))
                for r in range(chi)
            ]
            for j1 in range(p)
        ]
        for i1 in range(p)
    ]
    g2 = [
        [
            [
                Fraction(1 if i2 == j2 else 0) if r == 0 else (b_mat[i2][j2] if r == 1 else Fraction(0))
                for j2 in range(q)
            ]
            for i2 in range(q)
        ]
        for r in range(chi)
    ]
    minor_2x2 = (
        kron[0][0] * kron[q + 1][q + 1]
        - kron[1][1] * kron[q][q]
    )
    require_ok(minor_2x2 != 0, "TT Kronecker-sum unfolding rank-2 minor vanished")
    contracted = tt2_contract(g1, g2, p, q, chi)
    require_ok(
        contracted == kron,
        f"TT rank-{chi} contraction != exact Kronecker sum (unfolding rank >= 2)",
    )
    tt_params = chi * (p * p + q * q)
    dense_params = (p * q) * (p * q)
    require_ok(tt_params < dense_params, "TT chi=2 param reduction failed")
    return tt_params, dense_params


def verify_monarch2_factorization(
    p: int,
    q: int,
    n: int,
    monarch_params: int,
    dense_params: int,
    y_dense_override: list[int] | None = None,
) -> None:
    """Verify exact Monarch-2 / dense 256x256 matrix-vector contraction equality."""
    verify_monarch_dims(p, q, n, monarch_params, dense_params)
    l_blocks = [[[(i + 2 * k + 3 * j + 1) % 7 - 3 for j in range(p)] for k in range(p)] for i in range(q)]
    r_blocks = [[[(2 * r + s + c + 1) % 5 - 2 for c in range(p)] for s in range(q)] for r in range(p)]
    x_vec = [(idx * 3 + 1) % 11 - 5 for idx in range(n)]
    y_monarch = [0] * n
    z_inter = [[sum(r_blocks[b][j][k] * x_vec[k * p + b] for k in range(q)) for b in range(p)] for j in range(q)]
    for j in range(q):
        for a in range(p):
            y_monarch[j * p + a] = sum(l_blocks[j][a][b] * z_inter[j][b] for b in range(p))
    y_dense = (
        y_dense_override
        if y_dense_override is not None
        else [
            sum(l_blocks[j][a][b] * r_blocks[b][j][k] * x_vec[k * p + b] for k in range(q) for b in range(p))
            for j in range(q)
            for a in range(p)
        ]
    )
    require_ok(y_monarch == y_dense, "Monarch-2 contraction != dense contraction")


def verify_cl30_quat_euler(
    qp: tuple[int, int, int, int],
    qq: tuple[int, int, int, int],
    cl_mul_fn: Callable[[tuple[int, ...], tuple[int, ...]], tuple[int, ...]] = cl30_mul,
    quat_mul_fn: Callable[[tuple[int, int, int, int], tuple[int, int, int, int]], tuple[int, int, int, int]] = quat_mul,
) -> None:
    """Verify Cl^+(3,0) ~= H algebra isomorphism and Euler 4-square norm multiplicativity."""
    cl_from_quat = lambda qt: (qt[0], 0, 0, 0, -qt[3], qt[2], -qt[1], 0)
    cl_to_quat = lambda c: (c[0], -c[6], c[5], -c[4])
    cprod = cl_mul_fn(cl_from_quat(qp), cl_from_quat(qq))
    require_ok(cprod[1] == 0 and cprod[2] == 0 and cprod[3] == 0 and cprod[7] == 0, "Cl^+ not closed")
    qprod = quat_mul_fn(qp, qq)
    require_ok(cl_to_quat(cprod) == qprod, "Cl^+(3,0) != H isomorphism")
    require_ok(quat_norm(qprod) == quat_norm(qp) * quat_norm(qq), "Euler 4-square failed")


def verify_su2_so3_cover(
    qp: tuple[int, int, int, int],
    qq: tuple[int, int, int, int],
    v: tuple[int, int, int],
    so3_fn: Callable[[tuple[int, int, int, int]], list[list[int]]] = so3_mat,
    conj_fn: Callable[[tuple[int, int, int, int], tuple[int, int, int, int]], tuple[int, int, int, int]] | None = None,
) -> None:
    """Verify SU(2) -> SO(3) conjugation, homomorphism, parity kernel {-1,+1}, orthogonality, det=N^3."""
    pure_v = (0, v[0], v[1], v[2])
    lhs_rot = (
        conj_fn(qp, pure_v)
        if conj_fn is not None
        else quat_mul(quat_mul(qp, pure_v), quat_conj(qp))
    )
    mat_p = so3_fn(qp)
    rhs_v = tuple(sum(mat_p[i][j] * v[j] for j in range(3)) for i in range(3))
    require_ok(lhs_rot == (0, rhs_v[0], rhs_v[1], rhs_v[2]), "SU(2) conjugation != SO(3) action")
    require_ok(so3_fn(quat_mul(qp, qq)) == mat3_mul(mat_p, so3_fn(qq)), "SO(3) homomorphism failed")
    require_ok(so3_fn(tuple(-x for x in qp)) == mat_p, "SO(3) kernel {-1, +1} parity failed")  # type: ignore[arg-type]
    np_norm = quat_norm(qp)
    mt_m = mat3_mul([[mat_p[j][i] for j in range(3)] for i in range(3)], mat_p)
    require_ok(
        mt_m == [[np_norm * np_norm if i == j else 0 for j in range(3)] for i in range(3)],
        "SO(3) orthogonality failed",
    )
    require_ok(mat3_det(mat_p) == np_norm * np_norm * np_norm, "SO(3) determinant failed")


def verify_octonions_and_scan(
    p1: dict[str, Any],
    mul_fn: Callable[[tuple[int, ...], tuple[int, ...]], tuple[int, ...]] = oct_mul,
) -> None:
    """Verify Fano triples, Degen 8-square, alternativity, [e1,e2,e4]=2e7, and [1,2,4,7]/[1,2,4,6] scan trees."""
    for ti, tj, tk in [tuple(t) for t in p1["octonion_fano_triples"]]:
        require_ok(mul_fn(oct_basis(ti), oct_basis(tj)) == oct_basis(tk), f"Fano triple {(ti, tj, tk)} failed")
    ox = (1, -1, 2, 0, -2, 3, 1, -1)
    oy = (2, 1, -1, 3, 1, -2, 0, 2)
    require_ok(oct_norm(mul_fn(ox, oy)) == oct_norm(ox) * oct_norm(oy), "Degen 8-square failed")
    require_ok(mul_fn(mul_fn(ox, ox), oy) == mul_fn(ox, mul_fn(ox, oy)), "Left alternativity failed")
    require_ok(mul_fn(mul_fn(ox, oy), oy) == mul_fn(ox, mul_fn(oy, oy)), "Right alternativity failed")

    w1, w2, w4 = [require_strict_int(v, "nonassoc_witness") for v in p1["octonion_nonassoc_witness"]]
    s1, s2, s4, s7 = [require_strict_int(v, "scan_witness") for v in p1["octonion_scan_witness"]]
    e1, e2, e4, e6, e7 = oct_basis(w1), oct_basis(w2), oct_basis(w4), oct_basis(6), oct_basis(s7)
    assoc_124 = tuple(a - b for a, b in zip(mul_fn(mul_fn(e1, e2), e4), mul_fn(e1, mul_fn(e2, e4))))
    require_ok(assoc_124 == tuple(2 * c for c in e7), "[e1,e2,e4]!=2e7")
    se1, se2, se4 = oct_basis(s1), oct_basis(s2), oct_basis(s4)
    scan_lhs_7 = mul_fn(mul_fn(mul_fn(se1, se2), se4), e7)
    scan_rhs_7 = mul_fn(mul_fn(se1, mul_fn(se2, se4)), e7)
    scan_mid_7 = mul_fn(mul_fn(se1, se2), mul_fn(se4, e7))
    require_ok(
        scan_lhs_7 == (-1, 0, 0, 0, 0, 0, 0, 0)
        and scan_rhs_7 == (1, 0, 0, 0, 0, 0, 0, 0)
        and scan_mid_7 == (-1, 0, 0, 0, 0, 0, 0, 0),
        "Scan [1,2,4,7] parenthesization mismatch",
    )
    scan_tree_l = mul_fn(mul_fn(mul_fn(se1, se2), se4), e6)
    scan_tree_r = mul_fn(mul_fn(se1, se2), mul_fn(se4, e6))
    require_ok(scan_tree_l != scan_tree_r, "4-tree [1,2,4,6] scan must fail associativity")


def verify_a8_cubed_lattice(
    p1: dict[str, Any],
    roots_override: list[tuple[int, ...]] | None = None,
    glue_override: set[tuple[int, int, int]] | None = None,
) -> tuple[int, int, int]:
    """Verify Niemeier A_8^3 216 roots, 27-element glue code (min norm 4), and overlattice det=1."""
    require_ok(cartan_det_an(8) == require_strict_int(p1["a8_det"], "a8_det"), "A_8 Cartan det != 9")
    a8_roots = (
        roots_override
        if roots_override is not None
        else [
            tuple(1 if k == i else (-1 if k == j else 0) for k in range(9))
            for i in range(9)
            for j in range(9)
            if i != j
        ]
    )
    for vec in a8_roots:
        require_ok(sum(vec) == 0, "Invalid A_8 root sum")
        require_ok(sum(v * v for v in vec) == 2, "Invalid A_8 root norm")
    require_ok(len(a8_roots) == require_strict_int(p1["a8_roots"], "a8_roots"), "A_8 root count != 72")
    require_ok(3 * len(a8_roots) == require_strict_int(p1["a8_cubed_roots"], "a8_cubed_roots"), "A_8^3 root count != 216")

    if glue_override is not None:
        glue = glue_override
    else:
        g1, g2 = [tuple(g) for g in p1["a8_cubed_glue_gens"]]
        glue = {
            ((a * g1[0] + b * g2[0]) % 9, (a * g1[1] + b * g2[1]) % 9, (a * g1[2] + b * g2[2]) % 9)
            for a in range(9)
            for b in range(3)
        }
    require_ok(len(glue) == require_strict_int(p1["a8_cubed_glue_order"], "a8_cubed_glue_order"), "A_8^3 glue order != 27")
    require_ok((0, 0, 0) in glue, "A_8^3 glue must contain zero word")
    for u in glue:
        norm_sq = sum((Fraction(x * (9 - x), 9) for x in u), Fraction(0))
        require_ok(norm_sq.denominator == 1 and norm_sq.numerator % 2 == 0, f"Glue {u} not even integer")
        if u != (0, 0, 0):
            require_ok(norm_sq >= require_strict_int(p1["a8_cubed_glue_gen_norm_sq"], "glue_norm"), f"Nonzero glue {u} norm < 4")
    a8_det = require_strict_int(p1["a8_det"], "a8_det")
    det_cubed = Fraction(a8_det * a8_det * a8_det, len(glue) * len(glue))
    require_ok(det_cubed == Fraction(require_strict_int(p1["a8_cubed_det"], "a8_cubed_det")), "Overlattice det != 1")
    return 3 * len(a8_roots), len(glue), det_cubed.numerator


def verify_pillar1_beyond_2d_tensors(prereg: dict[str, Any]) -> dict[str, Any]:
    """Exact pure-Q verification of Pillar 1: Monarch-2/TT, Cl^+(3,0), SO(3), O, Niemeier A_8^3."""
    p1 = prereg["pillar1_beyond_2d_tensors"]
    verify_monarch2_factorization(
        require_strict_int(p1["monarch2_p"], "monarch2_p"),
        require_strict_int(p1["monarch2_q"], "monarch2_q"),
        require_strict_int(p1["monarch2_n"], "monarch2_n"),
        require_strict_int(p1["monarch2_params"], "monarch2_params"),
        require_strict_int(p1["dense_params"], "dense_params"),
    )
    verify_tt_rank2_kronecker_sum(p=3, q=2, chi=2)
    fns_bits = require_strict_int(p1["fns_seed_bits"], "fns_seed_bits")
    fns_bytes = require_strict_int(p1["fns_seed_bytes"], "fns_seed_bytes")
    require_ok(fns_bits == 192 and 8 * fns_bytes == fns_bits, "FNS capacity seed mismatch")

    qp, qq = (1, -2, 3, -4), (5, 1, -2, 3)
    verify_cl30_quat_euler(qp, qq)
    verify_su2_so3_cover(qp, qq, (7, -3, 5))
    verify_octonions_and_scan(p1)
    roots_tot, glue_ord, det_num = verify_a8_cubed_lattice(p1)
    a8_rank = require_strict_int(p1["a8_rank"], "a8_rank")
    a8_coxeter = require_strict_int(p1["a8_coxeter_h"], "a8_coxeter_h")
    require_ok(a8_rank == 8 and a8_coxeter == 9 and 3 * a8_rank == require_strict_int(p1["a8_cubed_rank"], "a8_cubed_rank"), "A_8 rank/Coxeter mismatch")
    leech_n2 = require_strict_int(p1["leech_norm2_roots"], "leech_norm2_roots")
    leech_kiss = require_strict_int(p1["leech_kissing"], "leech_kissing")
    require_ok(leech_n2 == 0 and leech_kiss == 196560, "Leech norm-2/kissing constant mismatch")
    return {
        "monarch2_compression_ratio_q": "1/8",
        "tt_rank2_kronecker_sum_verified": True,
        "cl30_quat_iso_verified": True,
        "su2_so3_double_cover_verified": True,
        "octonion_nonassoc_2e7_verified": True,
        "octonion_scan_1247_verified": True,
        "a8_cubed_roots": roots_tot,
        "a8_cubed_glue_order": glue_ord,
        "a8_cubed_det": det_num,
        "leech_norm2_roots": leech_n2,
        "leech_kissing": leech_kiss,
    }


def pow2_frac(exp: int) -> Fraction:
    """Compute exact 2**exp without ast.Pow."""
    if exp >= 0:
        return Fraction(1 << exp, 1)
    return Fraction(1, 1 << (-exp))


def fp32_quant_frac(val: Fraction) -> Fraction:
    """Deterministic integer-emulated IEEE-754 binary32 round-to-nearest-even (subnormals + overflow)."""
    if val == 0:
        return Fraction(0)
    neg = val < 0
    mag = -val if neg else val
    exp = mag.numerator.bit_length() - mag.denominator.bit_length()
    while mag < pow2_frac(exp):
        exp -= 1
    while mag >= pow2_frac(exp + 1):
        exp += 1
    require_ok(exp <= 127, f"IEEE-754 binary32 overflow: exp={exp}")
    eff_exp = -126 if exp < -126 else exp
    shift = 23 - eff_exp
    scaled = mag * pow2_frac(shift)
    quot, rem = divmod(scaled.numerator, scaled.denominator)
    if 2 * rem > scaled.denominator or (2 * rem == scaled.denominator and (quot & 1)):
        quot += 1
    if exp == 127 and quot >= (1 << 24):
        raise VerificationError("IEEE-754 binary32 overflow after rounding")
    res = Fraction(quot, 1 << shift) if shift >= 0 else Fraction(quot << (-shift), 1)
    return -res if neg else res


def fwht16(vec: list[Fraction]) -> list[Fraction]:
    """Unnormalized 16-point Walsh-Hadamard transform (H_16^T H_16 = 16 I_16)."""
    a = list(vec)
    h = 1
    while h < 16:
        for i in range(0, 16, h * 2):
            for j in range(i, i + h):
                x_val, y_val = a[j], a[j + h]
                a[j] = x_val + y_val
                a[j + h] = x_val - y_val
        h *= 2
    return a


def fwht2d16(grid: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact 2D 16x16 Walsh-Hadamard transform (H_{16x16}^T H_{16x16} = 256 I_256)."""
    rows = [fwht16(r) for r in grid]
    cols = [fwht16([rows[i][j] for i in range(16)]) for j in range(16)]
    return [[cols[j][i] for i in range(16)] for j in range(16)]


def verify_walsh_hypercube_eigenvalue(
    kx: int = 3,
    ky: int = 5,
    mode_override: list[list[Fraction]] | None = None,
) -> None:
    """Verify (Z/2)^8 Walsh-Hadamard mode (kx, ky) diagonalizes the 8-cube XOR Laplacian."""
    if mode_override is not None:
        mode = mode_override
    else:
        spec = [[Fraction(0) for _ in range(16)] for _ in range(16)]
        spec[kx][ky] = Fraction(1)
        mode = fwht2d16(spec)
    eig_expected = 2 * (kx.bit_count() + ky.bit_count())
    for x in range(16):
        for y in range(16):
            nbr_sum = sum(mode[x ^ (1 << b)][y] + mode[x][y ^ (1 << b)] for b in range(4))
            lap_xy = 8 * mode[x][y] - nbr_sum
            require_ok(
                lap_xy == eig_expected * mode[x][y],
                f"Walsh (Z/2)^8 hypercube Laplacian eigenvalue mismatch at ({x},{y})",
            )


def torus_lap5_grid(grid: list[list[Fraction]], periodic: bool = True) -> list[list[Fraction]]:
    """5-point discrete torus Laplacian (L u)[i,j] = 4 u[i,j] - neighbors."""
    n = len(grid)
    out: list[list[Fraction]] = []
    for i in range(n):
        row: list[Fraction] = []
        for j in range(n):
            up = grid[(i - 1) % n][j] if periodic else (grid[i - 1][j] if i > 0 else Fraction(0))
            dn = grid[(i + 1) % n][j] if periodic else (grid[i + 1][j] if i + 1 < n else Fraction(0))
            lf = grid[i][(j - 1) % n] if periodic else (grid[i][j - 1] if j > 0 else Fraction(0))
            rt = grid[i][(j + 1) % n] if periodic else (grid[i][j + 1] if j + 1 < n else Fraction(0))
            row.append(4 * grid[i][j] - up - dn - lf - rt)
        out.append(row)
    return out


def grid_dot(a: list[list[Fraction]], b: list[list[Fraction]]) -> Fraction:
    """Exact inner product of two 2D Fraction grids."""
    n = len(a)
    return sum((a[i][j] * b[i][j] for i in range(n) for j in range(n)), Fraction(0))


def verlet_wave_energy(
    u_prev: list[list[Fraction]],
    u_curr: list[list[Fraction]],
    alpha: Fraction,
    periodic: bool = True,
) -> Fraction:
    """Exact discrete symplectic Verlet wave energy ||u_curr - u_prev||^2 + alpha <u_curr, L u_prev>."""
    n = len(u_curr)
    diff = [[u_curr[i][j] - u_prev[i][j] for j in range(n)] for i in range(n)]
    return grid_dot(diff, diff) + alpha * grid_dot(u_curr, torus_lap5_grid(u_prev, periodic=periodic))


def check_conformal_tensor(g11: Fraction, g22: Fraction, g12: Fraction) -> Fraction:
    """Verify exact metric isotropy, orthogonality g12 == 0, and directional stretch positivity."""
    require_ok(g11 == g22, "Conformal metric isotropy violated")
    require_ok(g12 == 0, "Conformal metric orthogonality violated")
    dirs = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(3, 5), Fraction(-4, 5)),
    )
    stretches = [g11 * dx * dx + 2 * g12 * dx * dy + g22 * dy * dy for dx, dy in dirs]
    min_s = min(stretches)
    require_ok(min_s > 0, "Conformal metric positivity / directional stretch <= 0")
    return qdiv(max(stretches), min_s)


def run_wavegrid_cpu_benchmark(
    prereg: dict[str, Any],
    periodic: bool = True,
    spatial_alpha_override: Fraction | None = None,
    rotators_override: list[list[tuple[Fraction, Fraction]]] | None = None,
    metric_override: Callable[[Fraction, Fraction], tuple[Fraction, Fraction, Fraction]] | None = None,
    inv_den_override: int = 65536,
    g0_amp: Fraction = Fraction(1, 2),
) -> dict[str, Any]:
    """Deterministic pure-Q cyclic (Z/16)^2 Verlet vs (Z/2)^8 H_16 spectral Cayley active-pixel wave-grid."""
    p2 = prereg["pillar2_silicon_hypersphere"]
    n = require_strict_int(p2["wavegrid_grid_n"], "wavegrid_grid_n")
    steps = require_strict_int(p2["wavegrid_steps"], "wavegrid_steps")
    require_ok(steps >= 2, "wavegrid_steps must be >= 2 to measure t=2 stencil wavefront distortion")
    alpha = parse_q(p2["wavegrid_couplings_num_q"])
    step_alpha = spatial_alpha_override if spatial_alpha_override is not None else alpha
    thr = parse_q(p2["wavegrid_threshold_q"])
    duty_cap = parse_q(p2["wavegrid_duty_cycle_cap_q"])
    min_iso_gain = parse_q(p2["wavegrid_min_isotropy_gain_q"])

    # 1. Spatial 16x16 symplectic leapfrog wave-grid on cyclic (Z/16)^2 with active-pixel clock-gating
    u_prev = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    u_curr = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    c_mid = n // 2
    u_curr[c_mid][c_mid] = g0_amp
    energy0 = verlet_wave_energy(u_prev, u_curr, alpha, periodic=periodic)
    max_energy_drift = Fraction(0)
    max_lap_sum = Fraction(0)
    active_count_tot = 0
    flat_stencil_distortion = Fraction(0)
    for step_idx in range(steps):
        lap = torus_lap5_grid(u_curr, periodic=periodic)
        lap_sum = sum((sum(r, Fraction(0)) for r in lap), Fraction(0))
        if abs(lap_sum) > max_lap_sum:
            max_lap_sum = abs(lap_sum)
        u_next = [[2 * u_curr[i][j] - u_prev[i][j] - step_alpha * lap[i][j] for j in range(n)] for i in range(n)]
        if step_idx == 1:
            diag2 = u_next[c_mid + 1][c_mid + 1]
            axis2 = u_next[c_mid + 2][c_mid]
            flat_stencil_distortion = qdiv(diag2, axis2)
        for i in range(n):
            for j in range(n):
                du = u_next[i][j] - u_curr[i][j]
                if du * du >= thr or u_next[i][j] * u_next[i][j] >= thr:
                    active_count_tot += 1
        u_prev, u_curr = u_curr, u_next
        drift = abs(verlet_wave_energy(u_prev, u_curr, alpha, periodic=periodic) - energy0)
        if drift > max_energy_drift:
            max_energy_drift = drift

    duty_cycle = Fraction(active_count_tot, steps * n * n)
    require_ok(max_lap_sum == 0, f"Torus Laplacian zero-sum violated: {max_lap_sum}")
    require_ok(max_energy_drift == 0, f"Spatial wavegrid energy drift != 0: {max_energy_drift}")
    require_ok(duty_cycle < duty_cap, f"Active-pixel duty cycle {duty_cycle} >= {duty_cap}")

    # 2. Stereographic conformal metric isotropy across all 16x16 grid coordinates vs measured t=2 wavefront
    conformal_anisotropies: list[Fraction] = []
    for i in range(n):
        u = Fraction(i - c_mid, c_mid)
        for j in range(n):
            v = Fraction(j - c_mid, c_mid)
            if metric_override is not None:
                g11, g22, g12 = metric_override(u, v)
            else:
                r2 = u * u + v * v
                den_sq = (1 + r2) * (1 + r2)
                ju = (1 + v * v - u * u, -2 * u * v, 2 * u)
                jv = (-2 * u * v, 1 + u * u - v * v, 2 * v)
                den4 = den_sq * den_sq
                g11 = qdiv(4 * sum(x * x for x in ju), den4)
                g22 = qdiv(4 * sum(x * x for x in jv), den4)
                g12 = qdiv(4 * sum(ju[k] * jv[k] for k in range(3)), den4)
            conformal_anisotropies.append(check_conformal_tensor(g11, g22, g12))
    max_conformal_aniso = max(conformal_anisotropies)
    isotropy_gain = qdiv(flat_stencil_distortion, max_conformal_aniso)
    require_ok(isotropy_gain >= min_iso_gain, f"Isotropy gain {isotropy_gain} < {min_iso_gain}")

    # 3. Holographic Spectral (Z/2)^8 H_16 + Cayley 2x2 harmonic mode grid
    verify_walsh_hypercube_eigenvalue(3, 5)
    g0 = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    g0[c_mid][c_mid] = g0_amp
    spec_re = fwht2d16(g0)
    spec_im = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    parseval0 = grid_dot(spec_re, spec_re)
    require_ok(parseval0 == 256 * Fraction(1, 4), f"Initial H_16 Parseval energy != 64: {parseval0}")
    if rotators_override is not None:
        rotators = rotators_override
    else:
        t_cayley = parse_q(p2["cayley_step_t_q"])
        c0 = qdiv(1 - t_cayley * t_cayley, 1 + t_cayley * t_cayley)
        s0 = qdiv(2 * t_cayley, 1 + t_cayley * t_cayley)
        pows = [(c0, s0)]
        for _ in range(3):
            cr, ci = pows[-1]
            pows.append((c0 * cr - s0 * ci, c0 * ci + s0 * cr))
        rotators = [[pows[(kx + ky) % 4] for ky in range(n)] for kx in range(n)]
    require_ok(len({rotators[0][k] for k in range(4)}) == 4, "Row spectral dispersion must span 4 speeds")
    require_ok(len({rotators[k][0] for k in range(4)}) == 4, "Col spectral dispersion must span 4 speeds")
    for _ in range(steps):
        for kx in range(n):
            for ky in range(n):
                ck, sk = rotators[kx][ky]
                xr, xi = spec_re[kx][ky], spec_im[kx][ky]
                spec_re[kx][ky] = ck * xr - sk * xi
                spec_im[kx][ky] = ck * xi + sk * xr
    parseval_end = grid_dot(spec_re, spec_re) + grid_dot(spec_im, spec_im)
    require_ok(parseval_end == parseval0, "Spectral Parseval conservation violated")
    inv_re = fwht2d16(spec_re)
    inv_im = fwht2d16(spec_im)
    inv_energy = grid_dot(inv_re, inv_re) + grid_dot(inv_im, inv_im)
    spatial_energy_end = Fraction(inv_energy.numerator, inv_energy.denominator * inv_den_override)
    require_ok(spatial_energy_end == Fraction(1, 4), "Inverse H_16 Parseval reconstruction mismatch")

    return {
        "grid_n": n,
        "steps": steps,
        "spatial_energy0_q": str(energy0),
        "spatial_max_energy_drift_q": str(max_energy_drift),
        "spatial_max_lap_sum_q": str(max_lap_sum),
        "active_pixel_count_total": active_count_tot,
        "duty_cycle_q": str(duty_cycle),
        "isotropy_gain_q": str(isotropy_gain),
        "spectral_parseval0_q": str(parseval0),
        "spectral_parseval_drift_q": str(parseval_end - parseval0),
    }


def verify_clifford_hopf_point(
    q_pt: tuple[int, int, int, int],
    den_s: int,
    hopf_override: tuple[int, int, int] | None = None,
) -> None:
    """Verify Clifford torus norm, Hopf equator z=0, and S^3 -> S^2 invariant."""
    q_n2 = quat_norm(q_pt)
    require_ok(q_n2 == 2 * den_s * den_s, "Clifford torus norm != 2 D^2")
    hx, hy, hz = (
        hopf_override
        if hopf_override is not None
        else (
            2 * (q_pt[0] * q_pt[2] + q_pt[1] * q_pt[3]),
            2 * (q_pt[1] * q_pt[2] - q_pt[0] * q_pt[3]),
            q_pt[0] * q_pt[0] + q_pt[1] * q_pt[1] - q_pt[2] * q_pt[2] - q_pt[3] * q_pt[3],
        )
    )
    require_ok(hz == 0, "Clifford torus Hopf image not on equator z=0")
    require_ok(hx * hx + hy * hy + hz * hz == q_n2 * q_n2, "Hopf S^2 invariant failed")


def verify_cayley_obtuse_flip(t_val: int) -> None:
    """Verify obtuse Cayley |t| > 1 flips cosine numerator 1 - t^2 < 0."""
    require_ok(1 - t_val * t_val < 0, "Cayley obtuse flip requires 1 - t^2 < 0")


def require_cayley_acute(c_step: int) -> None:
    """Verify acute Cayley |t| < 1 gives positive cosine numerator q^2 - p^2 > 0."""
    require_ok(c_step > 0, "Acute Cayley |t| < 1 must have cosine > 0")


def verify_cayley_euler_fp32(
    t_q: Fraction,
    n_steps: int,
    step_override: tuple[int, int, int] | None = None,
    expected_eu: Fraction = Fraction(5, 4),
) -> tuple[Fraction, Fraction]:
    """Verify acute Cayley 2x2 zero norm drift vs Euler blowup and binary32 drift."""
    p_step, q_step = t_q.numerator, t_q.denominator
    c_step, s_step, d_step = (
        step_override
        if step_override is not None
        else (q_step * q_step - p_step * p_step, 2 * q_step * p_step, q_step * q_step + p_step * p_step)
    )
    require_cayley_acute(c_step)
    x_ex, y_ex, d_ex = 1, 0, 1
    for _ in range(n_steps):
        x_ex, y_ex, d_ex = c_step * x_ex - s_step * y_ex, c_step * y_ex + s_step * x_ex, d_step * d_ex
    require_ok(x_ex * x_ex + y_ex * y_ex == d_ex * d_ex, "Cayley exact norm drift != 0")

    eu_factor = Fraction(q_step * q_step + p_step * p_step, q_step * q_step)
    require_ok(eu_factor == expected_eu, f"Euler factor {eu_factor} != {expected_eu}")

    c32 = fp32_quant_frac(Fraction(c_step, d_step))
    s32 = fp32_quant_frac(Fraction(s_step, d_step))
    x32, y32 = Fraction(1), Fraction(0)
    for _ in range(n_steps):
        nx = fp32_quant_frac(fp32_quant_frac(c32 * x32) - fp32_quant_frac(s32 * y32))
        ny = fp32_quant_frac(fp32_quant_frac(s32 * x32) + fp32_quant_frac(c32 * y32))
        x32, y32 = nx, ny
    fp32_drift = x32 * x32 + y32 * y32 - 1
    require_ok(fp32_drift != 0, "Expected non-zero emulated binary32 rot2 drift")
    return eu_factor, fp32_drift


def verify_pillar2_silicon_hypersphere_and_wavegrid(prereg: dict[str, Any]) -> dict[str, Any]:
    """Exact verification of Pillar 2: T^2 -> S^3 -> S^2, Cayley 10k vs Euler/FP32, wavegrid."""
    p2 = prereg["pillar2_silicon_hypersphere"]
    t_q = parse_q(p2["cayley_step_t_q"])
    n_steps = require_strict_int(p2["cayley_drift_steps"], "cayley_drift_steps")

    for u1, v1, u2, v2 in ((1, 2, 2, 3), (3, 5, 1, 4)):
        a1, b1, d1 = u1 * u1 - v1 * v1, 2 * u1 * v1, u1 * u1 + v1 * v1
        a2, b2, d2 = u2 * u2 - v2 * v2, 2 * u2 * v2, u2 * u2 + v2 * v2
        verify_clifford_hopf_point((a1 * d2, b1 * d2, a2 * d1, b2 * d1), d1 * d2)

    verify_cayley_obtuse_flip(2)
    eu_factor, fp32_drift = verify_cayley_euler_fp32(t_q, n_steps)
    wavegrid = run_wavegrid_cpu_benchmark(prereg)
    return {
        "cayley_10k_drift_q": "0",
        "euler_1step_factor_q": str(eu_factor),
        "fp32_10k_norm2_drift_q": str(fp32_drift),
        "wavegrid": wavegrid,
    }


def mir_codon(idx: int) -> int:
    """Reverse complement involution on 64 codons."""
    b0, b1, b2 = idx // 16, (idx // 4) % 4, idx % 4
    return 16 * (3 - b2) + 4 * (3 - b1) + (3 - b0)


def wobble_k1024(a: int, b: int, c: int, d: int) -> int:
    """Exact integer inner product 1024 * <E_{a,b}, P_{-+}(I - Pi_env) E_{c,d}>."""
    ra, rb, rc, rd = mir_codon(a), mir_codon(b), mir_codon(c), mir_codon(d)
    b1 = 1 if (a == c and b == d) else 0
    b2 = 1 if (a == d and b == c) else 0
    b3 = 1 if (a == rd and b == rc) else 0
    b4 = 1 if (a == rc and b == rd) else 0
    t1 = 256 * (b1 - b2 + b3 - b4)

    def env_term(u: int, v: int) -> int:
        so1 = 16 if ((u % 16) == (c % 16) and (v // 4) == (d // 4)) else 0
        so2 = 16 if ((u // 4) == (c // 4) and (v % 16) == (d % 16)) else 0
        cc = 1 if (((u // 4) % 4) == ((c // 4) % 4) and ((v // 4) % 4) == ((d // 4) % 4)) else 0
        return so1 + so2 - cc

    return t1 - (env_term(a, b) - env_term(b, a) + env_term(rb, ra) - env_term(ra, rb))


def verify_mir_involution(mirs: list[int], nc: int) -> None:
    """Verify fixed-point-free involution property of codon MIR permutation."""
    for i in range(nc):
        require_ok(0 <= mirs[i] < nc and mirs[mirs[i]] == i and mirs[i] != i, "MIR involution/0-fixed violated")


def verify_wobble_u_debias(
    sample_uvs: list[tuple[int, int]],
    k_fn: Callable[[int, int, int, int], int] = wobble_k1024,
) -> int:
    """Verify self-collision diagonal bias > 0 while T-symmetric all-pairs V-sum == 0."""
    all_sum = sum(k_fn(a, b, c, d) for a, b in sample_uvs for c, d in sample_uvs)
    diag_sum = sum(k_fn(a, b, a, b) for a, b in sample_uvs)
    require_ok(diag_sum > 0, "U-debiasing self-collision bias must be > 0")
    require_ok(all_sum == 0, "U-debiasing T-symmetric null V-sum != 0")
    return diag_sum


def verify_statistical_quarantined(p_q: Fraction, alpha_q: Fraction) -> None:
    """Positive statistical quarantine check: uncorrected vertebrate null p >= alpha threshold."""
    require_ok(p_q >= alpha_q, "Vertebrate null unexpectedly below statistical quarantine threshold")


def require_statistical_rejected(p_q: Fraction, alpha_q: Fraction) -> None:
    """Negative statistical significance claim guard: fail loudly when p >= alpha."""
    require_ok(p_q < alpha_q, "Vertebrate null fails significance")


def _int_gcd(x: int, y: int) -> int:
    """Exact Euclidean GCD for positive integers without importing math."""
    while y:
        x, y = y, x % y
    return x


def _mat64_scale_to_ints(mat: list[list[Fraction]]) -> tuple[list[list[int]], int]:
    """Scale 64x64 Fraction matrix by common denominator LCM into exact integer matrix."""
    den = 1
    for row in mat:
        for val in row:
            vd = val.denominator
            if den % vd != 0:
                den = den * (vd // _int_gcd(den, vd))
    if den == 1:
        return [[val.numerator for val in row] for row in mat], 1
    return [[val.numerator * (den // val.denominator) for val in row] for row in mat], den


def mat64_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact 64x64 Fraction matrix multiplication via common-denominator integer contraction."""
    a_int, den_a = _mat64_scale_to_ints(a)
    b_int, den_b = _mat64_scale_to_ints(b)
    b_nz = [[(j, val) for j, val in enumerate(row) if val] for row in b_int]
    out_int = [[0] * 64 for _ in range(64)]
    for i in range(64):
        row_a = a_int[i]
        row_out = out_int[i]
        for k, aik in enumerate(row_a):
            if aik:
                for j, bkj in b_nz[k]:
                    row_out[j] += aik * bkj
    den_tot = den_a * den_b
    return [[Fraction(val, den_tot) for val in row] for row in out_int]


def mat64_trace(m: list[list[Fraction]]) -> int:
    """Exact integer trace of 64x64 Fraction matrix."""
    tr = sum((m[i][i] for i in range(64)), Fraction(0))
    require_ok(tr.denominator == 1, f"Non-integer trace: {tr}")
    return tr.numerator


def build_klein_64x64_operators(
    mirs: list[int],
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Construct exact 64x64 matrices D_S, D_O, D_C2, and R permutation."""
    d_s = [[Fraction(1 if (i % 16) == (j % 16) else 0) for j in range(64)] for i in range(64)]
    d_o = [[Fraction(1 if (i // 4) == (j // 4) else 0) for j in range(64)] for i in range(64)]
    d_c2 = [[Fraction(1 if ((i // 4) % 4) == ((j // 4) % 4) else 0) for j in range(64)] for i in range(64)]
    r_mat = [[Fraction(1 if mirs[i] == j else 0) for j in range(64)] for i in range(64)]
    return d_s, d_o, d_c2, r_mat


def apply_pi_env_64x64(
    mat: list[list[Fraction]],
    d_s: list[list[Fraction]],
    d_o: list[list[Fraction]],
    d_c2: list[list[Fraction]],
) -> list[list[Fraction]]:
    """Apply exact 64x64 dinucleotide envelope projector Pi_env(M)."""
    so = mat64_mul(mat64_mul(d_s, mat), d_o)
    os_m = mat64_mul(mat64_mul(d_o, mat), d_s)
    cc = mat64_mul(mat64_mul(d_c2, mat), d_c2)
    scale = Fraction(1, 256)
    return [
        [(16 * so[i][j] + 16 * os_m[i][j] - cc[i][j]) * scale for j in range(64)]
        for i in range(64)
    ]


def verify_pillar3_klein_v4_codon_torus(
    prereg: dict[str, Any],
    mir_fn: Callable[[int], int] = mir_codon,
    k_fn: Callable[[int, int, int, int], int] = wobble_k1024,
    trace_override: tuple[int, int, int, int] | None = None,
    env_trace_override: tuple[int, int, int] | None = None,
    ops_override: tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]] | None = None,
) -> dict[str, Any]:
    """Exact verification of Pillar 3: Klein V_4, 64x64 Pi_env^2=Pi_env, 447/512, 1/32, 705/256, statistical quarantine."""
    p3 = prereg["pillar3_klein_v4_codon_torus"]
    nc = require_strict_int(p3["codons_n"], "codons_n")
    m_dim = require_strict_int(p3["matrix_dim"], "matrix_dim")
    require_ok(nc == 64 and nc * nc == m_dim, "codons_n^2 != matrix_dim")

    mirs = [mir_fn(i) for i in range(nc)]
    verify_mir_involution(mirs, nc)

    # Klein V_4 traces (I=4096, T=64, R=0, TR=64)
    traces = (
        trace_override
        if trace_override is not None
        else (
            m_dim,
            sum(1 for i in range(nc) for j in range(nc) if i == j),
            sum(1 for i in range(nc) for j in range(nc) if mirs[i] == i and mirs[j] == j),
            sum(1 for i in range(nc) for j in range(nc) if mirs[i] == j),
        )
    )
    require_ok(traces == (4096, 64, 0, 64), "Klein V_4 matrix traces mismatch")
    tr_i, tr_t, tr_r, tr_tr = traces

    irr = p3["irrep_dims"]
    exp_irr = {
        "W_pp": (tr_i + tr_t + tr_r + tr_tr) // 4,
        "W_pm": (tr_i + tr_t - tr_r - tr_tr) // 4,
        "W_mp": (tr_i - tr_t - tr_r + tr_tr) // 4,
        "W_mm": (tr_i - tr_t + tr_r - tr_tr) // 4,
    }
    require_ok(
        {sec: require_strict_int(irr[sec], sec) for sec in ("W_pp", "W_pm", "W_mp", "W_mm")} == exp_irr,
        "Klein V_4 irrep dims mismatch",
    )

    # Explicit 64x64 Pi_env operator matrices: traces (496, 4, 0, 28) & Pi_env^2 = Pi_env idempotence
    d_s, d_o, d_c2, r_mat = (
        ops_override if ops_override is not None else build_klein_64x64_operators(mirs)
    )
    tr_ds = mat64_trace(d_s)
    tr_do = mat64_trace(d_o)
    tr_dc = mat64_trace(d_c2)
    tr_rds = mat64_trace(mat64_mul(r_mat, d_s))
    tr_rdo = mat64_trace(mat64_mul(r_mat, d_o))
    tr_rdc = mat64_trace(mat64_mul(r_mat, d_c2))
    require_ok(
        (tr_ds, tr_do, tr_dc, tr_rds, tr_rdo, tr_rdc) == (64, 64, 64, 0, 0, 0),
        "64x64 dinucleotide operator diagonal/R traces mismatch",
    )
    tr_dsdo = mat64_trace(mat64_mul(d_s, d_o))
    tr_dc2 = mat64_trace(mat64_mul(d_c2, d_c2))
    tr_rdsrdo = mat64_trace(mat64_mul(mat64_mul(r_mat, d_s), mat64_mul(r_mat, d_o)))
    tr_rdc2 = mat64_trace(mat64_mul(mat64_mul(r_mat, d_c2), mat64_mul(r_mat, d_c2)))

    m_test = [[Fraction(((i * 3 + j * 7 + 1) % 13) - 6) for j in range(64)] for i in range(64)]
    p_m = apply_pi_env_64x64(m_test, d_s, d_o, d_c2)
    p_p_m = apply_pi_env_64x64(p_m, d_s, d_o, d_c2)
    m_t = [[m_test[j][i] for j in range(64)] for i in range(64)]
    p_m_t = [[p_m[j][i] for j in range(64)] for i in range(64)]
    m_r = mat64_mul(mat64_mul(r_mat, m_test), r_mat)
    p_m_r = mat64_mul(mat64_mul(r_mat, p_m), r_mat)
    require_ok(
        p_p_m == p_m
        and apply_pi_env_64x64(m_t, d_s, d_o, d_c2) == p_m_t
        and apply_pi_env_64x64(m_r, d_s, d_o, d_c2) == p_m_r,
        "64x64 Pi_env^2 = Pi_env idempotence or V_4 commutation violated",
    )

    env_traces = (
        env_trace_override
        if env_trace_override is not None
        else (
            (16 * tr_ds * tr_do + 16 * tr_do * tr_ds - tr_dc * tr_dc) // 256,
            (16 * tr_dsdo + 16 * tr_dsdo - tr_dc2) // 256,
            (16 * tr_rdsrdo + 16 * tr_rdsrdo - tr_rdc2) // 256,
        )
    )
    require_ok(env_traces == (496, 4, 28), "Pi_env quadrant traces != (496,4,28)")
    eti, ett, ettr = env_traces

    q_env = p3["quadrant_env_dims"]
    q_non = p3["quadrant_nonenv_dims"]
    exp_q_env = {
        "W_pp": (eti + ett + ettr) // 4,
        "W_pm": (eti + ett - ettr) // 4,
        "W_mp": (eti - ett + ettr) // 4,
        "W_mm": (eti - ett - ettr) // 4,
    }
    require_ok(
        {sec: require_strict_int(q_env[sec], sec) for sec in ("W_pp", "W_pm", "W_mp", "W_mm")} == exp_q_env,
        "Pi_env quadrant dims mismatch",
    )
    for sec in ("W_pp", "W_pm", "W_mp", "W_mm"):
        require_ok(
            require_strict_int(q_env[sec], sec) + require_strict_int(q_non[sec], sec)
            == require_strict_int(irr[sec], sec),
            f"Sector {sec} sum mismatch",
        )
    require_ok(
        sum(require_strict_int(v, "q_env") for v in q_env.values())
        == require_strict_int(p3["envelope_split"]["env"], "env"),
        "Env sum != 496",
    )
    require_ok(
        sum(require_strict_int(v, "q_non") for v in q_non.values())
        == require_strict_int(p3["envelope_split"]["nonenv"], "nonenv"),
        "Nonenv sum != 3600",
    )

    # 447/512 isotropy & 1/32 palindromic share
    iso_q = Fraction(require_strict_int(q_non["W_mp"], "W_mp"), require_strict_int(irr["W_mp"], "W_mp"))
    require_ok(iso_q == parse_q(p3["isotropy_ceiling_q"]), "Isotropy != 447/512")
    pal_energy = Fraction(sum(1 - (1 if i == mirs[i] else 0) for i in range(nc)), 2)
    pal_share = Fraction(pal_energy, require_strict_int(irr["W_mp"], "W_mp"))
    require_ok(pal_share == parse_q(p3["palindromic_quantum_q"]), "Palindromic share != 1/32")

    # 705/256 synonymous 11-mer wobble norm quantum
    seq_old = [require_strict_int(b, "wobble_seq_base") for b in p3["wobble_seq_base"]]
    seq_new = list(seq_old)
    seq_new[require_strict_int(p3["wobble_mut_idx"], "wobble_mut_idx")] = require_strict_int(
        p3["wobble_mut_base"], "wobble_mut_base"
    )
    pairs_fn = lambda s: [
        (s[k] * 16 + s[k + 1] * 4 + s[k + 2], s[k + 3] * 16 + s[k + 4] * 4 + s[k + 5])
        for k in range(len(s) - 5)
    ]
    sparse_db = [(u, v, 1) for u, v in pairs_fn(seq_new)] + [(u, v, -1) for u, v in pairs_fn(seq_old)]
    gram_1024 = sum(
        s1 * s2 * k_fn(a, b, c, d) for a, b, s1 in sparse_db for c, d, s2 in sparse_db
    )
    wobble_q = Fraction(gram_1024, 1024)
    require_ok(wobble_q == parse_q(p3["wobble_norm_q"]), f"Wobble norm {wobble_q} != 705/256")

    diag_sum = verify_wobble_u_debias([(0, 1), (0, 2), (1, 0), (2, 0)], k_fn=k_fn)

    # statistical quarantine invariants (verified positively and exact rejected token set)
    l5 = p3["statistical_quarantine"]
    require_ok(
        require_strict_int(l5["sauropsid_testudines"], "sauropsid_testudines")
        + require_strict_int(l5["sauropsid_alligator"], "sauropsid_alligator")
        + require_strict_int(l5["sauropsid_lizards"], "sauropsid_lizards")
        == require_strict_int(l5["sauropsid_n"], "sauropsid_n"),
        "Sauropsid count imbalance",
    )
    v_p = parse_q(l5["vertebrate_null_p_q"])
    require_ok(v_p == Fraction(492, 1000), "Vertebrate null p != 492/1000")
    verify_statistical_quarantined(v_p, Fraction(1, 20))
    strict_eq(
        sorted(l5["rejected_numerology_tokens"]),
        ["1.618", "IT3", "golden_ratio", "round-square"],
        "Quarantine rejected_numerology_tokens exact set mismatch",
    )

    return {
        "pi_env_idempotent_verified": True,
        "pi_env_v4_commutation_verified": True,
        "isotropy_ceiling_q": str(iso_q),
        "palindromic_quantum_q": str(pal_share),
        "wobble_norm_q": str(wobble_q),
        "u_debias_diag_removed": diag_sum,
        "statistical_quarantined": True,
    }


def verify_biruni_s2_point(
    u: int,
    v: int,
    d: int,
    xyz_override: tuple[int, int, int] | None = None,
    z_override: Fraction | None = None,
    z_north_override: Fraction | None = None,
) -> None:
    """Verify south-pole asturlab S^2 invariant r^2 = (1-z)/(1+z) AND north-pole dual r^2 = (1+z_N)/(1-z_N)."""
    u = require_strict_int(u, "biruni_u")
    v = require_strict_int(v, "biruni_v")
    d = require_strict_int(d, "biruni_d")
    require_ok(d != 0, "Stereographic scale d must be non-zero")
    x_num, y_num, z_num = (
        xyz_override if xyz_override is not None else (2 * u * d, 2 * v * d, d * d - u * u - v * v)
    )
    den = u * u + v * v + d * d
    require_ok(x_num * x_num + y_num * y_num + z_num * z_num == den * den, "Biruni S^2 identity failed")
    r2_q = Fraction(u * u + v * v, d * d)
    z_south = z_override if z_override is not None else Fraction(z_num, den)
    require_ok(r2_q == Fraction(1 - z_south, 1 + z_south), "South-pole u^2+v^2 != (1-z)/(1+z)")
    z_north = z_north_override if z_north_override is not None else Fraction(u * u + v * v - d * d, den)
    require_ok(z_north == -Fraction(z_num, den) and r2_q == Fraction(1 + z_north, 1 - z_north), "North-pole dual r^2 != (1+z)/(1-z)")


def verify_biruni_circle_pullback(
    a_p: int, b_p: int, c_p: int, d_p: int, u_p: int, v_p: int, rhs_override: int | None = None
) -> None:
    """Verify exact planar circle/line pullback under inverse stereographic projection."""
    lhs_c = (c_p + d_p) * (u_p * u_p + v_p * v_p) - 2 * a_p * u_p - 2 * b_p * v_p + (d_p - c_p)
    rhs_c = (
        rhs_override
        if rhs_override is not None
        else d_p * (1 + u_p * u_p + v_p * v_p) - (a_p * 2 * u_p + b_p * 2 * v_p + c_p * (1 - u_p * u_p - v_p * v_p))
    )
    require_ok(lhs_c == rhs_c, "Biruni circle pullback identity failed")


def verify_biruni_corpus_manifest(track_dir: Path, p4: dict[str, Any]) -> str:
    """Validate pinned biruni_corpus_manifest.json SHA-256 prefix, id, and token count."""
    manifest_path = track_dir.joinpath("biruni_corpus_manifest.json")
    require_ok(manifest_path.is_file(), "Missing biruni_corpus_manifest.json")
    raw = manifest_path.read_bytes()
    require_ok(b"\r" not in raw, "CRLF in biruni_corpus_manifest.json")
    text = raw.decode("utf-8")
    require_ok(RAW_HOME_RE.search(text) is None, "Raw home leak in biruni_corpus_manifest.json")
    manifest = parse_strict_json(text)
    require_ok(type(manifest) is dict, "biruni_corpus_manifest.json must be an object")
    strict_eq(manifest.get("schema"), "math0.corpus_anchor.biruni.v1", "Biruni manifest schema mismatch")
    strict_eq(manifest.get("id"), p4["biruni_text_id"], "Biruni manifest text_id mismatch")
    require_ok(
        require_strict_int(manifest.get("token_count"), "token_count")
        == require_strict_int(p4["biruni_tokens"], "biruni_tokens"),
        "Biruni manifest token_count mismatch",
    )
    corp_sha = manifest.get("sha256")
    require_ok(
        type(corp_sha) is str
        and len(corp_sha) == 64
        and corp_sha.startswith(str(p4["biruni_sha256_prefix"])),
        "Biruni manifest sha256 prefix mismatch",
    )
    return sha256_bytes(raw)


def verify_pillar4_biruni_stereographic(
    prereg: dict[str, Any],
    track_dir: Path | None = None,
) -> dict[str, Any]:
    """Exact verification of Pillar 4: Al-Biruni south/north pole duality, corpus manifest, & 2/1 Pell."""
    p4 = prereg["pillar4_heritage_biruni"]
    root = track_dir if track_dir is not None else Path(__file__).resolve().parent
    manifest_sha = verify_biruni_corpus_manifest(root, p4)
    for u, v, d in p4["sample_uvs"]:
        verify_biruni_s2_point(u, v, d)
    verify_biruni_circle_pullback(3, -2, 5, 4, 2, -1)

    for c_val, a_val in p4["diagonal_obstruction_pairs"]:
        c_i = require_strict_int(c_val, "pell_c")
        a_i = require_strict_int(a_val, "pell_a")
        diff = c_i * c_i - 2 * a_i * a_i
        require_ok(abs(diff) == 1, f"Pell convergent {(c_i, a_i)} must fail c^2 = 2 a^2 by +-1")

    return {
        "biruni_text_id": p4["biruni_text_id"],
        "biruni_tokens": require_strict_int(p4["biruni_tokens"], "biruni_tokens"),
        "biruni_manifest_sha256": manifest_sha,
        "pole_duality_verified": True,
        "pell_pairs_checked": len(p4["diagonal_obstruction_pairs"]),
    }


def _r5_expect_fail(name: str, fn: Callable[[], None], expected_substr: str = "") -> str:
    """Execute one R5 negative control and fail loudly if fn does not raise matching VerificationError."""
    try:
        fn()
    except VerificationError as exc:
        if expected_substr:
            require_ok(
                expected_substr in str(exc),
                f"R5 {name!r} failed with unexpected reason: {exc}",
            )
        return name
    raise VerificationError(f"R5 negative control {name!r} failed to trigger rejection")


def run_r5_must_fail_controls(prereg: dict[str, Any], track_dir: Path | None = None) -> list[str]:
    """Execute all 20 deterministic R5 must-fail adversarial controls calling real verifier functions."""
    killed: list[str] = []
    root = track_dir if track_dir is not None else Path(__file__).resolve().parent

    def r01() -> None:
        verify_monarch2_factorization(16, 16, 256, 8192, 65536, y_dense_override=[0] * 256)

    def r02() -> None:
        verify_tt_rank2_kronecker_sum(p=3, q=2, chi=1)

    def r03() -> None:
        verify_cl30_quat_euler((0, 1, 0, 0), (0, 0, 1, 0), quat_mul_fn=lambda a, b: quat_mul(b, a))

    def r04() -> None:
        verify_su2_so3_cover(
            (1, 2, 3, 4),
            (5, 1, -2, 3),
            (7, -3, 5),
            so3_fn=lambda q: [[so3_mat(q)[i][j] if (i, j) != (0, 1) else -so3_mat(q)[i][j] for j in range(3)] for i in range(3)],
        )

    def r05() -> None:
        p1 = prereg["pillar1_beyond_2d_tensors"]
        bad_p1 = dict(p1, octonion_fano_triples=[[2, 1, 3]] + p1["octonion_fano_triples"][1:])
        verify_octonions_and_scan(bad_p1)

    def r06() -> None:
        e1, e2, e4, e6 = oct_basis(1), oct_basis(2), oct_basis(4), oct_basis(6)
        e12 = oct_mul(e1, e2)
        e124 = oct_mul(e12, e4)
        e46 = oct_mul(e4, e6)
        verify_octonions_and_scan(
            prereg["pillar1_beyond_2d_tensors"],
            mul_fn=lambda a, b: oct_mul(e12, e46) if (a == e124 and b == e6) else oct_mul(a, b),
        )

    def r07() -> None:
        p1 = prereg["pillar1_beyond_2d_tensors"]
        verify_a8_cubed_lattice(dict(p1, a8_det=cartan_det_an(7)))

    def r08() -> None:
        verify_clifford_hopf_point((3, 0, 1, 0), 5)

    def r09() -> None:
        verify_clifford_hopf_point((1, 0, 0, 1), 1, hopf_override=(0, 1, 0))

    def r10() -> None:
        verify_cayley_euler_fp32(Fraction(2, 1), 1)

    def r11() -> None:
        verify_cayley_euler_fp32(Fraction(1, 2), 10, expected_eu=Fraction(1, 1))

    def r12() -> None:
        c32, s32 = fp32_quant_frac(Fraction(3, 5)), fp32_quant_frac(Fraction(4, 5))
        x32, y32 = Fraction(1), Fraction(0)
        for _ in range(100):
            x32, y32 = fp32_quant_frac(fp32_quant_frac(c32 * x32) - fp32_quant_frac(s32 * y32)), fp32_quant_frac(fp32_quant_frac(s32 * x32) + fp32_quant_frac(c32 * y32))
        require_ok(x32 * x32 + y32 * y32 == 1, "Emulated binary32 drift must not equal 1")

    def r13() -> None:
        run_wavegrid_cpu_benchmark(prereg, periodic=False)

    def r14() -> None:
        _r5_expect_fail(
            "r5_14_euler_drift",
            lambda: run_wavegrid_cpu_benchmark(prereg, spatial_alpha_override=Fraction(1, 4)),
            expected_substr="energy drift",
        )
        run_wavegrid_cpu_benchmark(prereg, metric_override=lambda u, v: (Fraction(4), Fraction(1), Fraction(0)))

    def r15() -> None:
        verify_mir_involution(list(range(64)), 64)

    def r16() -> None:
        p3 = prereg["pillar3_klein_v4_codon_torus"]
        bad_cfg = dict(prereg, pillar3_klein_v4_codon_torus=dict(p3, isotropy_ceiling_q="448/512"))
        verify_pillar3_klein_v4_codon_torus(bad_cfg)

    def r17() -> None:
        p3 = prereg["pillar3_klein_v4_codon_torus"]
        bad_cfg = dict(prereg, pillar3_klein_v4_codon_torus=dict(p3, wobble_mut_idx=4, wobble_mut_base=1))
        verify_pillar3_klein_v4_codon_torus(bad_cfg)

    def r18() -> None:
        require_statistical_rejected(
            parse_q(prereg["pillar3_klein_v4_codon_torus"]["statistical_quarantine"]["vertebrate_null_p_q"]),
            Fraction(1, 20),
        )

    def r19() -> None:
        p4 = prereg["pillar4_heritage_biruni"]
        bad_cfg = dict(prereg, pillar4_heritage_biruni=dict(p4, diagonal_obstruction_pairs=[[2, 1]]))
        verify_pillar4_biruni_stereographic(bad_cfg, track_dir=root)

    def r20() -> None:
        parse_axiom_audit_log(
            "'HypersphereTensorsTorus.monarch2_factorization_eq_dense' depends on axioms: [propext]\n",
            "HypersphereTensorsTorus",
            ["monarch2_factorization_eq_dense"],
            ["propext"],
        )

    controls = [
        ("r5_01_broken_monarch_dense_permutation", r01, "Monarch-2 contraction"),
        ("r5_02_tt_rank1_overcompression", r02, "TT rank-1 contraction"),
        ("r5_03_quaternion_commutative_flip", r03, "Cl^+(3,0) != H"),
        ("r5_04_so3_sign_flip", r04, "SU(2) conjugation"),
        ("r5_05_octonion_fano_orientation_flip", r05, "Fano triple"),
        ("r5_06_octonion_associative_assumption", r06, "scan must fail associativity"),
        ("r5_07_niemeier_cartan_det_mismatch", r07, "A_8 Cartan det"),
        ("r5_08_clifford_torus_imbalanced_radii", r08, "Clifford torus norm"),
        ("r5_09_hopf_broken_phase_sign", r09, "Hopf S^2 invariant"),
        ("r5_10_cayley_antipodal_and_obtuse", r10, "Acute Cayley"),
        ("r5_11_euler_non_isometric_step", r11, "Euler factor"),
        ("r5_12_fp32_rot2_norm_drift", r12, "binary32 drift"),
        ("r5_13_wavegrid_open_boundary_leak", r13, "Torus Laplacian zero-sum"),
        ("r5_14_wavegrid_euler_blowup_and_inverted_metric", r14, "Conformal metric isotropy"),
        ("r5_15_klein_v4_missing_sector_or_broken_mir", r15, "MIR involution"),
        ("r5_16_klein_isotropy_overclaim_and_pal_leak", r16, "Isotropy != 447/512"),
        ("r5_17_klein_wobble_unbalanced_or_biased_u", r17, "Wobble norm"),
        ("r5_18_klein_statistical_quarantine_breach", r18, "Vertebrate null fails significance"),
        ("r5_19_biruni_flat_diagonal_2_to_1", r19, "Pell convergent"),
        ("r5_20_lean_forbidden_axiom_and_sorry_rejection", r20, "Forbidden axiom"),
    ]
    for cname, fn, substr in controls:
        killed.append(_r5_expect_fail(cname, fn, expected_substr=substr))
    require_ok(
        len(killed) == require_strict_int(prereg["expected_r5_controls"], "expected_r5_controls"),
        "R5 control count mismatch",
    )
    return killed


def build_report(verdict: dict[str, Any]) -> str:
    """Render deterministic markdown REPORT.md matching mode-conditional contract."""
    payload = verdict["payload"]
    gates = payload["verification_gates"]
    p1 = payload["pillar1"]
    p2 = payload["pillar2"]
    wg = p2["wavegrid"]
    p3 = payload["pillar3"]
    p4 = payload["pillar4"]
    lean = payload["lean_audit"]
    mode_tag = payload["lean_verification_mode"]
    errata = payload["spec_notes_reconciled"]
    scope = payload["gate_verification_scope"]
    lines = [
        "# Exact Verification Report: Beyond-2D Tensors, Silicon-Hypersphere, Klein $V_4$ Codon Torus, & Al-Biruni Stereographic Invariants",
        "",
        f"- **Study:** `{payload['study']}` (`HypersphereTensorsTorus` pure-`Init` Lean `4.36.0` + pure-Q oracle)",
        f"- **Verdict:** `{'PASS' if payload['overall_pass'] else 'FAIL'}` (`overall_pass={payload['overall_pass']}`)",
        f"- **Lean Verification Mode:** `{mode_tag}` (`{lean['theorem_count']}` zero-axiom theorems, `packages=[]`, `live_lean_executed={scope['live_lean_executed']}`)",
        f"- **Spec SHA-256:** `{payload['spec_md_sha256']}`",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        "",
        "## Verification Gates",
        "",
        "| Gate | Status | Description |",
        "| :--- | :--- | :--- |",
        f"| `G1` | `{'PASS' if gates['G1'] else 'FAIL'}` | Beyond-2D tensors (`Monarch-2`/`TT`, `Cl^+(3,0) ~= H`, `SU(2)->SO(3)`, `O`, `A_8^3` `216` roots, `|G_glue|=27`, `det=1`, Leech `196,560`) |",
        f"| `G2` | `{'PASS' if gates['G2'] else 'FAIL'}` | Silicon hypersphere (`T^2->S^3->S^2`, `Cayley 2x2` `0`-drift `10^4` steps vs Euler `{p2['euler_1step_factor_q']}` & binary32 `{p2['fp32_10k_norm2_drift_q']}`) + `16x16` wave-grid (`duty_cycle={wg['duty_cycle_q']}`, `isotropy_gain={wg['isotropy_gain_q']}`) |",
        f"| `G3` | `{'PASS' if gates['G3'] else 'FAIL'}` | Klein `V_4` (`1056+1024+1024+992=4096`, `Pi_env` `496+3600`, `{p3['isotropy_ceiling_q']}`, `{p3['palindromic_quantum_q']}`, `{p3['wobble_norm_q']}`) & Al-Biruni stereographic / `2/1` obstruction |",
        f"| `G4` | `{'PASS' if gates['G4'] else 'FAIL'}` | Pure-`Init` Lean `4.36.0` (`{lean['theorem_count']}/{lean['theorem_count']}` zero-axiom, live kernel `{scope['live_lean_executed']}`) + `{payload['r5_killed_count']}/20` R5 must-fail controls + AST hygiene |",
        "",
        "## Exact Pure-Q & Wave-Grid Summary",
        "",
        f"- **Pillar 1 (Beyond-2D Tensors):** `Monarch-2` compression `{p1['monarch2_compression_ratio_q']}`, `TT chi=2` Kronecker-sum verified (`{p1['tt_rank2_kronecker_sum_verified']}`), `A_8^3` `{p1['a8_cubed_roots']}` roots, `{p1['a8_cubed_glue_order']}` glue vectors, overlattice `det={p1['a8_cubed_det']}`, Leech kissing `{p1['leech_kissing']}`.",
        f"- **Pillar 2 (Silicon-Hypersphere & Wave-Grid):** `Cayley 2x2` 10k drift `{p2['cayley_10k_drift_q']}` vs binary32 `{p2['fp32_10k_norm2_drift_q']}`; spatial `(Z/16)^2` Verlet wave-grid `{wg['grid_n']}x{wg['grid_n']}` over `{wg['steps']}` steps with `max_energy_drift={wg['spatial_max_energy_drift_q']}`, `duty_cycle={wg['duty_cycle_q']}`, `isotropy_gain={wg['isotropy_gain_q']}`, and spectral `(Z/2)^8` `H_16` Parseval drift `{wg['spectral_parseval_drift_q']}`.",
        f"- **Pillar 3 (Klein V_4 Codon Torus):** `64x64` `Pi_env^2 = Pi_env` idempotent (`{p3['pi_env_idempotent_verified']}`), `W_-+` non-envelope ceiling `{p3['isotropy_ceiling_q']}`, palindromic share `{p3['palindromic_quantum_q']}`, synonymous wobble quantum `{p3['wobble_norm_q']}`, statistical quarantine `{p3['statistical_quarantined']}`.",
        f"- **Pillar 4 (Al-Biruni Anchor):** `{p4['biruni_text_id']}` (`{p4['biruni_tokens']}` tokens, manifest `{p4['biruni_manifest_sha256']}`, north/south pole dual `{p4['pole_duality_verified']}`), `{p4['pell_pairs_checked']}` Pell `2/1` obstruction pairs verified.",
        "",
        "## Gate Verification Scope & Technical Notes",
        "",
        f"- **In-Script Checks Active:** `{', '.join(scope['in_script_checks'])}`",
        f"- **External CLI Gates Required (Run Externally):** `{', '.join(scope['external_cli_gates_required'])}`",
        f"- **Octonion Scan Erratum Reconciled:** {errata['octonion_scan_parenthesization']}",
        f"- **Stereographic Pole Convention Reconciled:** {errata['biruni_pole_convention']}",
        f"- **Spatial vs Spectral Wave-Grid Topology:** {errata['wavegrid_spatial_vs_spectral']}",
        "",
    ]
    return "\n".join(lines)


def evaluate_study(
    track_dir: Path,
    live_lean: bool = True,
    cmd_runner: CmdRunner = default_cmd_runner,
) -> tuple[dict[str, Any], str]:
    """Run all study verifications end-to-end and return deterministic certificate + report."""
    script_path = track_dir.joinpath("verify_hypersphere_tensors_torus.py")
    check_workspace_hygiene(track_dir)
    py_hygiene = check_python_hygiene(script_path)
    prereg, prereg_sha = load_spec_from_markdown(track_dir.joinpath("hypersphere_tensors_torus_spec.md"))
    lean_static = check_lean_static(track_dir, prereg)
    lean_live: dict[str, Any] | None = None
    if live_lean:
        lean_live = run_live_lean_verification(track_dir, prereg, cmd_runner=cmd_runner)

    pillar1 = verify_pillar1_beyond_2d_tensors(prereg)
    pillar2 = verify_pillar2_silicon_hypersphere_and_wavegrid(prereg)
    pillar3 = verify_pillar3_klein_v4_codon_torus(prereg)
    pillar4 = verify_pillar4_biruni_stereographic(prereg, track_dir=track_dir)
    r5_killed = run_r5_must_fail_controls(prereg, track_dir=track_dir)

    p2_cfg = prereg["pillar2_silicon_hypersphere"]
    wg = pillar2["wavegrid"]
    kg1 = bool(
        pillar1["monarch2_compression_ratio_q"] == "1/8"
        and pillar1["tt_rank2_kronecker_sum_verified"] is True
        and pillar1["cl30_quat_iso_verified"] is True
        and pillar1["su2_so3_double_cover_verified"] is True
        and pillar1["octonion_nonassoc_2e7_verified"] is True
        and pillar1["octonion_scan_1247_verified"] is True
        and pillar1["a8_cubed_roots"] == 216
        and pillar1["a8_cubed_glue_order"] == 27
        and pillar1["a8_cubed_det"] == 1
        and pillar1["leech_norm2_roots"] == 0
        and pillar1["leech_kissing"] == 196560
    )
    kg2 = bool(
        pillar2["cayley_10k_drift_q"] == "0"
        and pillar2["euler_1step_factor_q"] == "5/4"
        and parse_q(pillar2["fp32_10k_norm2_drift_q"]) != 0
        and wg["spatial_max_energy_drift_q"] == "0"
        and wg["spatial_max_lap_sum_q"] == "0"
        and wg["spectral_parseval_drift_q"] == "0"
        and parse_q(wg["duty_cycle_q"]) < parse_q(p2_cfg["wavegrid_duty_cycle_cap_q"])
        and parse_q(wg["isotropy_gain_q"]) >= parse_q(p2_cfg["wavegrid_min_isotropy_gain_q"])
    )
    kg3 = bool(
        pillar3["pi_env_idempotent_verified"] is True
        and pillar3["pi_env_v4_commutation_verified"] is True
        and pillar3["isotropy_ceiling_q"] == "447/512"
        and pillar3["palindromic_quantum_q"] == "1/32"
        and pillar3["wobble_norm_q"] == "705/256"
        and pillar3["u_debias_diag_removed"] > 0
        and pillar3["statistical_quarantined"] is True
        and pillar4["pole_duality_verified"] is True
        and pillar4["pell_pairs_checked"] == 5
        and len(pillar4["biruni_manifest_sha256"]) == 64
    )
    kg4 = bool(
        py_hygiene["float_nodes"] == 0
        and py_hygiene["complex_nodes"] == 0
        and py_hygiene["div_nodes"] == 0
        and py_hygiene["pow_nodes"] == 0
        and py_hygiene["assert_nodes"] == 0
        and lean_static["theorem_count"] == 22
        and lean_static["constants_bound"] == 32
        and len(r5_killed) == 20
        and live_lean
        and lean_live is not None
        and lean_live["lake_build_rc"] == 0
        and lean_live["leanchecker_rc"] == 0
        and lean_live["verify_axioms_rc"] == 0
        and lean_live["verified_theorems"] == 22
    )
    overall_pass = bool(kg1 and kg2 and kg3 and kg4)

    gvs = prereg["gate_verification_scope"]
    payload = {
        "schema": "math0.hypersphere_tensors_torus.v1",
        "study": "hypersphere-tensors-torus",
        "execution_mode": prereg["execution_mode"],
        "lean_verification_mode": "live_lean_verified" if live_lean else "static_log_verified",
        "gate_verification_scope": {
            "in_script_checks": list(gvs["in_script_checks"]),
            "live_lean_executed": bool(live_lean and lean_live is not None),
            "external_cli_gates_required": list(gvs["external_cli_gates"]),
        },
        "spec_notes_reconciled": {
            "octonion_scan_parenthesization": (
                "Theorem 6 and verify_octonions_and_scan prove both ((e_1 e_2) e_4) e_7 = -1 != +1 = (e_1(e_2 e_4))e_7 "
                "and (e_1 e_2)(e_4 e_7) = -1, plus non-associative [1,2,4,6] scan obstruction."
            ),
            "biruni_pole_convention": (
                "North-pole r^2=(1+z)/(1-z) (stereoInvProj, Lean Thm 14) and Al-Biruni south-pole r^2=(1-z)/(1+z) "
                "(asturlabSpherePt, Lean Thm 20) satisfy z_S = -z_N; both poles are verified exact duals."
            ),
            "wavegrid_spatial_vs_spectral": (
                "Spatial wave-grid uses cyclic (Z/16)^2 5-point Verlet leapfrog (0 energy drift), "
                "whereas spectral comparator uses (Z/2)^8 Walsh-Hadamard H_16 diagonalizing the "
                "8-cube XOR Laplacian with Cayley 2x2 mode phases (0 Parseval drift)."
            ),
        },
        "spec_md_sha256": prereg_sha,
        "python_hygiene": py_hygiene,
        "lean_audit": lean_static,
        "lean_live": lean_live,
        "pillar1": pillar1,
        "pillar2": pillar2,
        "pillar3": pillar3,
        "pillar4": pillar4,
        "r5_killed_count": len(r5_killed),
        "r5_killed_names": r5_killed,
        "verification_gates": {"G1": kg1, "G2": kg2, "G3": kg3, "G4": kg4},
        "overall_pass": overall_pass,
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    verdict = {"payload": payload, "payload_sha256": payload_sha}
    report = build_report(verdict)
    return verdict, report


def run_cli(
    argv: list[str] | None = None,
    track_dir: Path | None = None,
    cmd_runner: CmdRunner = default_cmd_runner,
) -> int:
    """CLI entry point supporting --write, --check, --json, --live-lean / --static-lean, and --test."""
    parser = argparse.ArgumentParser(description="Verify Hypersphere Tensors & Torus exact invariants")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="Write hypersphere_tensors_torus_certificate.json and REPORT.md")
    mode.add_argument("--check", action="store_true", help="Verify hypersphere_tensors_torus_certificate.json and REPORT.md match")
    mode.add_argument("--test", action="store_true", help="Run unittest suite (incl. test_wavegrid_cpu)")
    lean_grp = parser.add_mutually_exclusive_group()
    lean_grp.add_argument("--live-lean", dest="live_lean", action="store_true", default=True)
    lean_grp.add_argument("--static-lean", dest="live_lean", action="store_false")
    parser.add_argument("--json", action="store_true", dest="json_out", help="Emit canonical JSON certificate payload")
    args = parser.parse_args(argv)

    if args.test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestHypersphereTensorsTorus)
        res = unittest.TextTestRunner(stream=sys.stdout, verbosity=1, failfast=True).run(suite)
        return 0 if res.wasSuccessful() else 1

    root = track_dir if track_dir is not None else Path(__file__).resolve().parent
    verdict_path = root.joinpath("hypersphere_tensors_torus_certificate.json")
    report_path = root.joinpath("REPORT.md")

    if args.check:
        require_ok(verdict_path.is_file(), "Missing hypersphere_tensors_torus_certificate.json for --check")
        require_ok(report_path.is_file(), "Missing REPORT.md for --check")
        disk_v_bytes = verdict_path.read_bytes()
        disk_r_bytes = report_path.read_bytes()
        disk_verdict = parse_strict_json(disk_v_bytes.decode("utf-8"))
        verdict, report = evaluate_study(root, live_lean=args.live_lean, cmd_runner=cmd_runner)
        expected_v_bytes = canonical_json_bytes(verdict)
        expected_r_bytes = report.encode("utf-8")
        strict_eq(disk_verdict, verdict, "hypersphere_tensors_torus_certificate.json mismatch in --check")
        require_ok(disk_v_bytes == expected_v_bytes, "hypersphere_tensors_torus_certificate.json canonical byte mismatch in --check")
        require_ok(disk_r_bytes == expected_r_bytes, "REPORT.md mismatch in --check")
        sys.stdout.write(expected_v_bytes.decode("utf-8"))
        return 0

    verdict, report = evaluate_study(root, live_lean=args.live_lean, cmd_runner=cmd_runner)
    expected_v_bytes = canonical_json_bytes(verdict)
    expected_r_bytes = report.encode("utf-8")

    if args.write:
        verdict_path.write_bytes(expected_v_bytes)
        report_path.write_bytes(expected_r_bytes)
        sys.stdout.write(expected_v_bytes.decode("utf-8"))
        return 0

    sys.stdout.write(expected_v_bytes.decode("utf-8"))
    return 0


class TestHypersphereTensorsTorus(unittest.TestCase):
    """Comprehensive pure-Q & fail-closed guard test suite (0 bare asserts)."""

    def setUp(self) -> None:
        self.track_dir = Path(__file__).resolve().parent
        self.prereg, self.prereg_sha = load_spec_from_markdown(
            self.track_dir.joinpath("hypersphere_tensors_torus_spec.md")
        )

    def test_wavegrid_cpu(self) -> None:
        wg = run_wavegrid_cpu_benchmark(self.prereg)
        self.assertEqual(wg["grid_n"], 16)
        self.assertEqual(wg["steps"], 32)
        self.assertEqual(wg["spatial_max_energy_drift_q"], "0")
        self.assertEqual(wg["spatial_max_lap_sum_q"], "0")
        self.assertEqual(wg["spectral_parseval_drift_q"], "0")
        self.assertLess(parse_q(wg["duty_cycle_q"]), parse_q(self.prereg["pillar2_silicon_hypersphere"]["wavegrid_duty_cycle_cap_q"]))
        self.assertGreaterEqual(parse_q(wg["isotropy_gain_q"]), parse_q(self.prereg["pillar2_silicon_hypersphere"]["wavegrid_min_isotropy_gain_q"]))

        fast = dict(self.prereg)
        fast_p2 = dict(self.prereg["pillar2_silicon_hypersphere"])
        fast_p2["wavegrid_steps"] = 2
        fast["pillar2_silicon_hypersphere"] = fast_p2

        wg_fast = run_wavegrid_cpu_benchmark(fast)
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(
                dict(self.prereg, pillar2_silicon_hypersphere=dict(fast_p2, wavegrid_steps=1, wavegrid_min_isotropy_gain_q="0"))
            )
        for cap_val in ("1/1000", wg_fast["duty_cycle_q"]):
            bad = dict(fast)
            bad_p2 = dict(fast_p2)
            bad_p2["wavegrid_duty_cycle_cap_q"] = cap_val
            bad["pillar2_silicon_hypersphere"] = bad_p2
            with self.assertRaises(VerificationError):
                run_wavegrid_cpu_benchmark(bad)

        bad_iso = dict(fast)
        bad_iso_p2 = dict(fast_p2)
        bad_iso_p2["wavegrid_min_isotropy_gain_q"] = "3/1"
        bad_iso["pillar2_silicon_hypersphere"] = bad_iso_p2
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(bad_iso)

        fast9 = dict(self.prereg, pillar2_silicon_hypersphere=dict(fast_p2, wavegrid_steps=9))
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast9, periodic=False)
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, spatial_alpha_override=Fraction(1, 4))
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, spatial_alpha_override=Fraction(0))
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(
                fast, metric_override=lambda u, v: (Fraction(4), Fraction(1), Fraction(0))
            )
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, g0_amp=Fraction(1, 1), inv_den_override=262144)
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, inv_den_override=256)

        row_const = [[(Fraction(1), Fraction(0)) if kx == 0 else (Fraction(3, 5), Fraction(4, 5)) for ky in range(16)] for kx in range(16)]
        row_const[1][0] = (Fraction(-7, 25), Fraction(24, 25))
        row_const[2][0] = (Fraction(-117, 125), Fraction(44, 125))
        row_const[3][0] = (Fraction(-527, 625), Fraction(-336, 625))
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, rotators_override=row_const)

        col_const = [[(Fraction(1), Fraction(0)) for ky in range(16)] for kx in range(16)]
        col_const[0][1] = (Fraction(3, 5), Fraction(4, 5))
        col_const[0][2] = (Fraction(-7, 25), Fraction(24, 25))
        col_const[0][3] = (Fraction(-117, 125), Fraction(44, 125))
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, rotators_override=col_const)

        c0, s0 = Fraction(3, 5), Fraction(4, 5)
        pows2 = [(c0, s0)]
        for _ in range(3):
            cr, ci = pows2[-1]
            pows2.append((c0 * cr - s0 * ci, c0 * ci + s0 * cr))
        scaled_pows = [(2 * pr, 2 * pi) for pr, pi in pows2]
        bad_norm_rots = [[scaled_pows[(kx + ky) % 4] for ky in range(16)] for kx in range(16)]
        with self.assertRaises(VerificationError):
            run_wavegrid_cpu_benchmark(fast, rotators_override=bad_norm_rots, inv_den_override=1048576)

        bad_mode = [[Fraction(0) for _ in range(16)] for _ in range(16)]
        bad_mode[0][0] = Fraction(9)
        with self.assertRaises(VerificationError):
            verify_walsh_hypercube_eigenvalue(3, 5, mode_override=bad_mode)

    def test_pillars_and_r5_20_controls(self) -> None:
        p1 = verify_pillar1_beyond_2d_tensors(self.prereg)
        self.assertEqual(p1["a8_cubed_roots"], 216)
        self.assertEqual(p1["a8_cubed_glue_order"], 27)
        self.assertEqual(p1["leech_kissing"], 196560)
        self.assertTrue(p1["tt_rank2_kronecker_sum_verified"])
        self.assertTrue(p1["octonion_scan_1247_verified"])
        p2 = verify_pillar2_silicon_hypersphere_and_wavegrid(self.prereg)
        self.assertEqual(p2["cayley_10k_drift_q"], "0")
        self.assertEqual(p2["euler_1step_factor_q"], "5/4")
        p3 = verify_pillar3_klein_v4_codon_torus(self.prereg)
        self.assertEqual(p3["isotropy_ceiling_q"], "447/512")
        self.assertEqual(p3["palindromic_quantum_q"], "1/32")
        self.assertEqual(p3["wobble_norm_q"], "705/256")
        self.assertTrue(p3["pi_env_idempotent_verified"])
        p4 = verify_pillar4_biruni_stereographic(self.prereg, track_dir=self.track_dir)
        self.assertEqual(p4["biruni_tokens"], 15907)
        self.assertTrue(p4["pole_duality_verified"])
        killed = run_r5_must_fail_controls(self.prereg, track_dir=self.track_dir)
        self.assertEqual(len(killed), 20)

    def test_pillar_negative_and_boundary_guards(self) -> None:
        with self.assertRaises(VerificationError):
            exact_int_det([[Fraction(0)]])
        with self.assertRaises(VerificationError):
            exact_int_det([[Fraction(1, 2)]])
        with self.assertRaises(VerificationError):
            verify_monarch_dims(16, 16, 512, 8192, 262144)
        verify_monarch_dims(8, 32, 256, 10240, 65536)
        with self.assertRaises(VerificationError):
            verify_monarch_dims(8, 32, 256, 4096, 65536)
        self.assertEqual(verify_tt_rank2_kronecker_sum(p=3, q=2, chi=2), (26, 36))
        with self.assertRaises(VerificationError):
            verify_tt_rank2_kronecker_sum(p=3, q=2, chi=1)
        with self.assertRaises(VerificationError):
            verify_tt_rank2_kronecker_sum(p=3, q=2, chi=2, b_scale=0)
        with self.assertRaises(VerificationError):
            verify_tt_rank2_kronecker_sum(p=2, q=2, chi=2)
        with self.assertRaises(VerificationError):
            verify_tt_rank2_kronecker_sum(p=1, q=2, chi=2)
        p1_orig = self.prereg["pillar1_beyond_2d_tensors"]
        for p1_mut in (
            {"fns_seed_bits": 191},
            {"fns_seed_bytes": 23},
            {"a8_rank": 7},
            {"a8_coxeter_h": 8},
            {"a8_cubed_rank": 25},
            {"leech_norm2_roots": 1},
            {"leech_kissing": 1},
        ):
            bad_p1_cfg = dict(self.prereg, pillar1_beyond_2d_tensors=dict(p1_orig, **p1_mut))
            with self.assertRaises(VerificationError):
                verify_pillar1_beyond_2d_tensors(bad_p1_cfg)
        verify_statistical_quarantined(Fraction(1, 20), Fraction(1, 20))

        def _raise_actual() -> None:
            raise VerificationError("actual")

        with self.assertRaises(VerificationError):
            _r5_expect_fail("x", _raise_actual, expected_substr="WRONG")
        for args in (
            (16, 16, 256, 8191, 65536, None),
            (16, 16, 256, 8192, 65535, None),
            (16, 16, 256, 8192, 65536, [0] * 256),
        ):
            with self.assertRaises(VerificationError):
                verify_monarch2_factorization(*args)

        # IEEE-754 binary32 subnormal, rounding tie-to-even, and overflow bounds
        self.assertEqual(fp32_quant_frac(Fraction(0)), Fraction(0))
        self.assertEqual(fp32_quant_frac(-pow2_frac(-149)), -pow2_frac(-149))
        self.assertEqual(fp32_quant_frac(pow2_frac(-150)), Fraction(0))
        self.assertEqual(fp32_quant_frac(3 * pow2_frac(-150)), pow2_frac(-148))
        self.assertEqual(fp32_quant_frac(pow2_frac(-126) - pow2_frac(-150)), pow2_frac(-126))
        self.assertEqual(fp32_quant_frac((2 * pow2_frac(23) - 1) * pow2_frac(104)), (2 * pow2_frac(23) - 1) * pow2_frac(104))
        with self.assertRaises(VerificationError):
            fp32_quant_frac(pow2_frac(128))
        with self.assertRaises(VerificationError):
            fp32_quant_frac((pow2_frac(24) - Fraction(1, 2)) * pow2_frac(104))

        qp, qq = (1, -2, 3, -4), (5, 1, -2, 3)
        qprod_ref = quat_mul(qp, qq)
        with self.assertRaises(VerificationError):
            verify_cl30_quat_euler(
                qp,
                qq,
                cl_mul_fn=lambda a, b: (qprod_ref[0], 1, 0, 0, -qprod_ref[3], qprod_ref[2], -qprod_ref[1], 0),
            )
        with self.assertRaises(VerificationError):
            verify_cl30_quat_euler(qp, qq, cl_mul_fn=lambda a, b: tuple(-x for x in cl30_mul(a, b)))
        with self.assertRaises(VerificationError):
            verify_cl30_quat_euler(
                qp,
                qq,
                cl_mul_fn=lambda a, b: tuple(2 * x for x in cl30_mul(a, b)),
                quat_mul_fn=lambda a, b: tuple(2 * x for x in quat_mul(a, b)),  # type: ignore[arg-type]
            )

        with self.assertRaises(VerificationError):
            verify_su2_so3_cover(qp, qq, (7, -3, 5), conj_fn=lambda a, b: (0, 0, 0, 0))
        with self.assertRaises(VerificationError):
            verify_su2_so3_cover(
                qp,
                qq,
                (7, -3, 5),
                so3_fn=lambda q: so3_mat(q) if (q == qp or q == tuple(-x for x in qp)) else [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            )
        with self.assertRaises(VerificationError):
            verify_su2_so3_cover(
                qp,
                qq,
                (7, -3, 5),
                so3_fn=lambda q: [[-x for x in r] for r in so3_mat(q)] if q == tuple(-x for x in qp) else so3_mat(q),
            )
        q1111 = (1, 1, 1, 1)
        m_skew = [[8, 0, 0], [0, 2, 0], [0, 0, 4]]
        m_flip = [[4, 0, 0], [0, 4, 0], [0, 0, -4]]
        for bad_mat in (m_skew, m_flip):
            v_rot = tuple(sum(bad_mat[i][j] for j in range(3)) for i in range(3))
            with self.assertRaises(VerificationError):
                verify_su2_so3_cover(
                    q1111,
                    qq,
                    (1, 1, 1),
                    so3_fn=lambda q, m=bad_mat: m if (q == q1111 or q == (-1, -1, -1, -1)) else (mat3_mul(m, so3_mat(qq)) if q == quat_mul(q1111, qq) else so3_mat(q)),
                    conj_fn=lambda a, b, vr=v_rot: (0, vr[0], vr[1], vr[2]),
                )

        p1 = self.prereg["pillar1_beyond_2d_tensors"]
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(dict(p1, octonion_fano_triples=[[1, 2, 4]] + p1["octonion_fano_triples"][1:]))
        ox = (1, -1, 2, 0, -2, 3, 1, -1)
        oy = (2, 1, -1, 3, 1, -2, 0, 2)
        om = oct_mul(ox, oy)
        om2 = tuple(2 * x for x in om)
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(
                p1,
                mul_fn=lambda a, b: om2
                if (a == ox and b == oy)
                else (
                    oct_mul(oct_mul(ox, ox), oy)
                    if (a == ox and b == om2)
                    else (oct_mul(ox, oct_mul(oy, oy)) if (a == om2 and b == oy) else oct_mul(a, b))
                ),
            )
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(p1, mul_fn=lambda a, b: tuple(-x for x in oct_mul(a, b)) if a == oct_mul(ox, ox) and b == oy else oct_mul(a, b))
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(p1, mul_fn=lambda a, b: tuple(-x for x in oct_mul(a, b)) if a == oct_mul(ox, oy) and b == oy else oct_mul(a, b))
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(dict(p1, octonion_nonassoc_witness=[1, 1, 2]))
        with self.assertRaises(VerificationError):
            verify_octonions_and_scan(p1, mul_fn=lambda a, b: (0, 0, 0, 0, 0, 0, 0, 0) if a == oct_mul(oct_mul(oct_basis(1), oct_basis(2)), oct_basis(4)) and b == oct_basis(7) else oct_mul(a, b))
        with self.assertRaises(VerificationError):
            e12 = oct_mul(oct_basis(1), oct_basis(2))
            e124 = oct_mul(e12, oct_basis(4))
            e46 = oct_mul(oct_basis(4), oct_basis(6))
            verify_octonions_and_scan(p1, mul_fn=lambda a, b: oct_mul(e12, e46) if a == e124 and b == oct_basis(6) else oct_mul(a, b))

        with self.assertRaises(VerificationError):
            verify_a8_cubed_lattice(dict(p1, a8_det=1, a8_cubed_glue_order=1), glue_override={(0, 0, 0)})
        for mut in ({"a8_roots": 71}, {"a8_cubed_roots": 215}, {"a8_cubed_glue_order": 26}, {"a8_cubed_glue_gen_norm_sq": 5}, {"a8_cubed_det": 2}):
            with self.assertRaises(VerificationError):
                verify_a8_cubed_lattice(dict(p1, **mut))
        real_roots = [
            tuple(1 if k == i else (-1 if k == j else 0) for k in range(9))
            for i in range(9)
            for j in range(9)
            if i != j
        ]
        for bad_root in ((1, 1, 0, 0, 0, 0, 0, 0, 0), (1, 1, -2, 0, 0, 0, 0, 0, 0)):
            with self.assertRaises(VerificationError):
                verify_a8_cubed_lattice(p1, roots_override=real_roots[:-1] + [bad_root])
        g1, g2 = [tuple(g) for g in p1["a8_cubed_glue_gens"]]
        g27_base = {((a * g1[0] + b * g2[0]) % 9, (a * g1[1] + b * g2[1]) % 9, (a * g1[2] + b * g2[2]) % 9) for a in range(9) for b in range(3)}
        nz = next(u for u in sorted(g27_base) if u != (0, 0, 0))
        with self.assertRaises(VerificationError):
            verify_a8_cubed_lattice(p1, glue_override=(g27_base - {(0, 0, 0)}) | {(3, 0, 3)})
        with self.assertRaises(VerificationError):
            verify_a8_cubed_lattice(p1, glue_override=(g27_base - {nz}) | {(4, 4, 1)})

        with self.assertRaises(VerificationError):
            verify_clifford_hopf_point((2, 0, 2, 0), 1)
        with self.assertRaises(VerificationError):
            verify_clifford_hopf_point((1, 1, 0, 0), 1)
        with self.assertRaises(VerificationError):
            verify_clifford_hopf_point((1, 0, 0, 1), 1, hopf_override=(0, 0, 0))
        with self.assertRaises(VerificationError):
            verify_cayley_obtuse_flip(1)
        with self.assertRaises(VerificationError):
            require_cayley_acute(0)
        with self.assertRaises(VerificationError):
            verify_cayley_euler_fp32(Fraction(1, 2), 1, step_override=(1, 1, 1))
        with self.assertRaises(VerificationError):
            verify_cayley_euler_fp32(Fraction(1, 3), 1)
        with self.assertRaises(VerificationError):
            verify_cayley_euler_fp32(Fraction(0, 1), 1, expected_eu=Fraction(1, 1))
        with self.assertRaisesRegex(VerificationError, "directional stretch"):
            check_conformal_tensor(Fraction(0), Fraction(0), Fraction(0))
        for g_bad in (
            (Fraction(-4), Fraction(-4), Fraction(0)),
            (Fraction(1), Fraction(2), Fraction(0)),
            (Fraction(1), Fraction(1), Fraction(1)),
        ):
            with self.assertRaises(VerificationError):
                check_conformal_tensor(*g_bad)
        bad_tr_mat = [[Fraction(1, 2) if i == j == 0 else Fraction(0) for j in range(64)] for i in range(64)]
        with self.assertRaises(VerificationError):
            mat64_trace(bad_tr_mat)
        mirs_base = [mir_codon(i) for i in range(64)]
        ds_b, do_b, dc_b, rm_b = build_klein_64x64_operators(mirs_base)
        ds_bad_tr = [list(r) for r in ds_b]
        ds_bad_tr[0][0] = Fraction(0)
        with self.assertRaisesRegex(VerificationError, "diagonal/R traces mismatch"):
            verify_pillar3_klein_v4_codon_torus(self.prereg, ops_override=(ds_bad_tr, do_b, dc_b, rm_b))
        ds_bad_id = [list(r) for r in ds_b]
        ds_bad_id[0][1] = Fraction(1)
        with self.assertRaisesRegex(VerificationError, "idempotence"):
            verify_pillar3_klein_v4_codon_torus(self.prereg, ops_override=(ds_bad_id, do_b, dc_b, rm_b))

        for bad_mirs in ([0] * 64, [64] * 64, [1, 2, 0] + list(range(3, 64))):
            with self.assertRaises(VerificationError):
                verify_mir_involution(bad_mirs, 64)
        for bad_k in (lambda a, b, c, d: 0, lambda a, b, c, d: 1):
            with self.assertRaises(VerificationError):
                verify_wobble_u_debias([(0, 1), (1, 0)], k_fn=bad_k)
        with self.assertRaises(VerificationError):
            verify_statistical_quarantined(Fraction(1, 40), Fraction(1, 20))
        with self.assertRaises(VerificationError):
            require_statistical_rejected(Fraction(1, 20), Fraction(1, 20))

        p3_orig = self.prereg["pillar3_klein_v4_codon_torus"]
        with self.assertRaises(VerificationError):
            verify_pillar3_klein_v4_codon_torus(
                dict(self.prereg, pillar3_klein_v4_codon_torus=dict(p3_orig, matrix_dim=4095)),
                trace_override=(4096, 64, 0, 64),
            )
        p3_tr = dict(
            p3_orig,
            irrep_dims={"W_pp": 1055, "W_pm": 1023, "W_mp": 1023, "W_mm": 991},
            quadrant_nonenv_dims={"W_pp": 923, "W_pm": 905, "W_mp": 893, "W_mm": 875},
            envelope_split={"env": 496, "nonenv": 3596},
            isotropy_ceiling_q="893/1023",
            palindromic_quantum_q="32/1023",
        )
        with self.assertRaises(VerificationError):
            verify_pillar3_klein_v4_codon_torus(dict(self.prereg, pillar3_klein_v4_codon_torus=p3_tr), trace_override=(4092, 64, 0, 64))
        p3_etr = dict(
            p3_orig,
            quadrant_env_dims={"W_pp": 133, "W_pm": 119, "W_mp": 131, "W_mm": 117},
            quadrant_nonenv_dims={"W_pp": 923, "W_pm": 905, "W_mp": 893, "W_mm": 875},
            envelope_split={"env": 500, "nonenv": 3596},
            isotropy_ceiling_q="893/1024",
        )
        with self.assertRaises(VerificationError):
            verify_pillar3_klein_v4_codon_torus(dict(self.prereg, pillar3_klein_v4_codon_torus=p3_etr), env_trace_override=(500, 4, 28))

        p3_muts = [
            {
                "irrep_dims": {**p3_orig["irrep_dims"], "W_pp": 1057},
                "quadrant_nonenv_dims": {**p3_orig["quadrant_nonenv_dims"], "W_pp": 925},
                "envelope_split": {**p3_orig["envelope_split"], "nonenv": 3601},
            },
            {
                "quadrant_env_dims": {**p3_orig["quadrant_env_dims"], "W_pp": 133},
                "quadrant_nonenv_dims": {**p3_orig["quadrant_nonenv_dims"], "W_pp": 923},
                "envelope_split": {"env": 497, "nonenv": 3599},
            },
            {
                "quadrant_nonenv_dims": {**p3_orig["quadrant_nonenv_dims"], "W_pp": 925},
                "envelope_split": {**p3_orig["envelope_split"], "nonenv": 3601},
            },
            {"envelope_split": {**p3_orig["envelope_split"], "env": 495}},
            {"envelope_split": {**p3_orig["envelope_split"], "nonenv": 3601}},
            {"isotropy_ceiling_q": "1/2"},
            {"palindromic_quantum_q": "1/16"},
            {"wobble_norm_q": "1/1"},
            {"statistical_quarantine": {**p3_orig["statistical_quarantine"], "sauropsid_n": 9}},
            {"statistical_quarantine": {**p3_orig["statistical_quarantine"], "vertebrate_null_p_q": "1/2"}},
            {"statistical_quarantine": {**p3_orig["statistical_quarantine"], "rejected_numerology_tokens": ["1.618", "golden_ratio", "IT3", "wrong"]}},
        ]
        for mut in p3_muts:
            bad_cfg = dict(self.prereg)
            bad_cfg["pillar3_klein_v4_codon_torus"] = dict(p3_orig, **mut)
            with self.assertRaises(VerificationError):
                verify_pillar3_klein_v4_codon_torus(bad_cfg)

        with self.assertRaises(VerificationError):
            verify_biruni_s2_point(1, 1, 0)
        with self.assertRaises(VerificationError):
            verify_biruni_s2_point(1, 1, 2, xyz_override=(0, 0, 2))
        with self.assertRaises(VerificationError):
            verify_biruni_s2_point(1, 1, 2, z_override=Fraction(0))
        with self.assertRaises(VerificationError):
            verify_biruni_s2_point(1, 2, 3, z_north_override=Fraction(0))
        with self.assertRaises(VerificationError):
            verify_biruni_circle_pullback(3, -2, 5, 4, 2, -1, rhs_override=0)
        bad_p4_cfg = dict(self.prereg)
        bad_p4_cfg["pillar4_heritage_biruni"] = dict(self.prereg["pillar4_heritage_biruni"], diagonal_obstruction_pairs=[[2, 1]])
        with self.assertRaises(VerificationError):
            verify_pillar4_biruni_stereographic(bad_p4_cfg, track_dir=self.track_dir)
        bad_r5_cfg = dict(self.prereg, expected_r5_controls=19)
        with self.assertRaises(VerificationError):
            run_r5_must_fail_controls(bad_r5_cfg, track_dir=self.track_dir)

    def test_parse_q_and_strict_json_guards(self) -> None:
        self.assertEqual(parse_q("-7/4"), Fraction(-7, 4))
        self.assertEqual(parse_q("0"), Fraction(0, 1))
        self.assertEqual(parse_q("12"), Fraction(12, 1))
        self.assertEqual(qdiv(Fraction(3, 4), 2), Fraction(3, 8))
        with self.assertRaises(VerificationError):
            qdiv(1, 0)
        for bad in ("", "00", "-0", "+1", " 1", "1\n", "٢", "1/02", "1.5", "1e2", "1/2/3", "5/0", True, 5):
            with self.assertRaises(VerificationError):
                parse_q(bad)
        for bad_val in (True, False, "16", None):
            with self.assertRaises(VerificationError):
                require_strict_int(bad_val, "x")
        strict_eq({"a": [1, True]}, {"a": [1, True]}, "ok")
        with self.assertRaises(VerificationError):
            strict_eq({"a": True}, {"a": 1}, "bool_vs_int")
        with self.assertRaises(VerificationError):
            strict_eq({"a": 1}, {"b": 1}, "keys")
        with self.assertRaises(VerificationError):
            strict_eq([1], [1, 2], "len")
        for bad_json in ('{"x": 1.25}', '{"x": NaN}', '{"x": 1, "x": 2}'):
            with self.assertRaises(VerificationError):
                parse_strict_json(bad_json)
        self.assertEqual(parse_strict_json('{"a": 1}')["a"], 1)

    def test_python_and_workspace_hygiene_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_s:
            tmp = Path(tmp_s)
            clean_py = tmp.joinpath("clean.py")
            clean_py.write_bytes(b"x = 1 + 2\n")
            res = check_python_hygiene(clean_py)
            self.assertEqual(res["float_nodes"], 0)
            for label, content in (
                ("crlf.py", b"x = 1\r\n"),
                ("flt.py", b"x = 1.5\n"),
                ("cplx.py", b"x = 1j\n"),
                ("div.py", b"x = 4 / 2\n"),
                ("pow.py", b"x = 2 ** 3\n"),
                ("assrt.py", b"assert True\n"),
                ("imp.py", b"import numpy\n"),
                ("imp2.py", b"import importlib\n"),
                ("fromimp.py", b"from math import sin\n"),
                ("starimp.py", b"from fractions import *\n"),
                ("dunder.py", b"x = ().__class__\n"),
                ("getattr_.py", b"x = getattr(1, 'real')\n"),
                ("powfn.py", b"x = pow(2, 3)\n"),
                ("indirect.py", b"x = (lambda: 1)()\n"),
                ("fromflt.py", b"from fractions import Fraction\nx = Fraction.from_float(0)\n"),
                ("alias1.py", b'from fractions import Fraction as F\nx = F("0.5")\n'),
                ("alias2.py", b'from fractions import Fraction\nG = Fraction\nx = G("0.5")\n'),
                ("alias3.py", b'from fractions import Fraction\nx: object = Fraction\ny = x("1.5")\n'),
                ("alias4.py", b'from fractions import Fraction\ny = (w := Fraction)("1.5")\n'),
                ("alias5.py", b'from fractions import Fraction\nfor w in [Fraction]:\n    y = w("1.5")\n'),
                ("alias6.py", b'import fractions as fr\ny = fr.Fraction("1.5")\n'),
                ("frac_fstr.py", b'from fractions import Fraction\nx = Fraction(f"{1}")\n'),
                ("frac_star.py", b"from fractions import Fraction\nx = Fraction(*[1])\n"),
                ("dupdef.py", b"def foo():\n    return 1\ndef foo():\n    return 2\n"),
                ("homeleak.py", b'p = "' + bytes([47]) + b'ho' + b'me' + bytes([47]) + b'userfoo' + bytes([47]) + b'x"\n'),
                ("macleak.py", b'p = "/Us' + b'ers/userfoo/x"\n'),
            ):
                p = tmp.joinpath(label)
                p.write_bytes(content)
                with self.assertRaises(VerificationError, msg=label):
                    check_python_hygiene(p)

            sub_dir = tmp.joinpath("ws")
            sub_dir.mkdir()
            nested = sub_dir.joinpath(".hidden_sub")
            nested.mkdir()
            sub_dir.joinpath(".lake").mkdir()
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            sub_dir.joinpath(".lake").rmdir()
            nested.joinpath("__pycache__").mkdir()
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            nested.joinpath("__pycache__").rmdir()
            pyc_f = nested.joinpath("x.pyc")
            pyc_f.write_bytes(b"")
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            pyc_f.unlink()
            sym = nested.joinpath("sym")
            sym.symlink_to(clean_py)
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            sym.unlink()
            bad_tc = nested.joinpath("lean-toolchain")
            bad_tc.write_bytes(b"line\r\n")
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            bad_tc.write_bytes(b"/ho" + b"me/userfoo/x\n")
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)
            bad_tc.write_bytes("bad\u200b\n".encode("utf-8"))
            with self.assertRaises(VerificationError):
                check_workspace_hygiene(sub_dir)

    def test_prereg_and_lean_lexer_and_static_guards(self) -> None:
        # Stateful lexer nested comments, chars, primes, raw strings, interpolated strings
        stripped = strip_lean_comments_and_strings(
            '-- import Fake\n/- outer /- sorry -/ -/\ndef ok := "sorry"\ndef c := \'a\'\ndef c2 := \'\\\'\'\ndef ha\' := 1\ndef rs := r#"axiom x"#\ndef si := s!"hi {1 + 2}"\n'
        )
        self.assertNotIn("Fake", stripped)
        self.assertNotIn("sorry", stripped)
        self.assertNotIn("axiom", stripped)
        self.assertIn("ha'", stripped)
        interp_sorry = strip_lean_comments_and_strings('def s := s!"{sorry}"\n')
        self.assertIn("sorry", interp_sorry)
        for bad_lex in (
            "/- unclosed",
            'def s := "unclosed',
            "def c := 'a",
            "def r := r#\"unclosed",
            'def s := s!"{1',
            "def u := 1\u200b\n",
        ):
            with self.assertRaises(VerificationError):
                strip_lean_comments_and_strings(bad_lex)

        # Static Lean audit passes on real workspace
        static_res = check_lean_static(self.track_dir, self.prereg)
        self.assertEqual(static_res["theorem_count"], 22)
        self.assertEqual(static_res["constants_bound"], 32)

        # Negative mutation checks on copied workspace
        with tempfile.TemporaryDirectory() as tmp_s:
            tmp = Path(tmp_s)
            for fname in (
                "hypersphere_tensors_torus_spec.md",
                "lean-toolchain",
                "lakefile.toml",
                "lake-manifest.json",
                "HypersphereTensorsTorus.lean",
                "VerifyAxioms.lean",
                "axiom_audit.log",
                "biruni_corpus_manifest.json",
            ):
                shutil.copy2(self.track_dir.joinpath(fname), tmp.joinpath(fname))

            # Spec guards
            with self.assertRaises(VerificationError):
                load_spec_from_markdown(tmp.joinpath("MISSING.md"))
            full_prereg_bytes = self.track_dir.joinpath("hypersphere_tensors_torus_spec.md").read_bytes()
            crlf_prereg = full_prereg_bytes.replace(b"\n", b"\r\n")
            tmp.joinpath("TESTSPEC.md").write_bytes(crlf_prereg)
            with self.assertRaises(VerificationError):
                load_spec_from_markdown(tmp.joinpath("TESTSPEC.md"), sha256_bytes(crlf_prereg))
            leak_prereg = (b"# Leak " + bytes([47]) + b"ho" + b"me" + bytes([47]) + b"userfoo" + bytes([47]) + b"x\n") + full_prereg_bytes
            tmp.joinpath("TESTSPEC.md").write_bytes(leak_prereg)
            with self.assertRaises(VerificationError):
                load_spec_from_markdown(tmp.joinpath("TESTSPEC.md"), sha256_bytes(leak_prereg))

            full_cfg_copy = json.loads(json.dumps(self.prereg))
            gvs_orig = full_cfg_copy["gate_verification_scope"]
            ls_orig = full_cfg_copy["lean_spec"]
            p4_orig = full_cfg_copy["pillar4_heritage_biruni"]
            for md_obj in (
                dict(full_cfg_copy, schema="wrong"),
                dict(full_cfg_copy, study="BAD"),
                dict(full_cfg_copy, oracle_class="approx"),
                dict(full_cfg_copy, execution_mode="gpu"),
                dict(full_cfg_copy, expected_r5_controls=19),
                dict(full_cfg_copy, verification_gates={"G1": "x"}),
                dict(full_cfg_copy, gate_verification_scope={**gvs_orig, "extra": []}),
                dict(full_cfg_copy, gate_verification_scope={**gvs_orig, "in_script_checks": ["x"]}),
                dict(full_cfg_copy, gate_verification_scope={**gvs_orig, "external_cli_gates": ["x"]}),
                dict(full_cfg_copy, pillar1_beyond_2d_tensors=[]),
                dict(full_cfg_copy, lean_spec={**ls_orig, "forbidden_axioms": ["Prop"]}),
                dict(full_cfg_copy, pillar4_heritage_biruni={**p4_orig, "biruni_sha256_prefix": "short"}),
            ):
                md_b = f"# T\n```json\n{json.dumps(md_obj)}\n```\n".encode("utf-8")
                md_p = tmp.joinpath("TESTSPEC.md")
                md_p.write_bytes(md_b)
                with self.assertRaises(VerificationError):
                    load_spec_from_markdown(md_p, sha256_bytes(md_b))
            for raw_md in (
                b"```json\n[]\n```\n",
                b"# No block\n",
            ):
                md_p = tmp.joinpath("TESTSPEC.md")
                md_p.write_bytes(raw_md)
                with self.assertRaises(VerificationError):
                    load_spec_from_markdown(md_p, sha256_bytes(raw_md))
            with self.assertRaises(VerificationError):
                load_spec_from_markdown(self.track_dir.joinpath("hypersphere_tensors_torus_spec.md"), "0" * 64)
            with self.assertRaises(VerificationError):
                extract_lean_nat_constants("def dupNat : Nat := 1\ndef dupNat : Nat := 2\n")

            # Biruni manifest guards
            orig_man = self.track_dir.joinpath("biruni_corpus_manifest.json").read_bytes()
            tmp.joinpath("biruni_corpus_manifest.json").unlink()
            with self.assertRaises(VerificationError):
                verify_pillar4_biruni_stereographic(self.prereg, track_dir=tmp)
            for mut_man in (
                orig_man.replace(b"\n", b"\r\n"),
                orig_man.replace(b"Istiab", bytes([47]) + b"ho" + b"me" + bytes([47]) + b"userfoo" + bytes([47]) + b"Istiab"),
                b"[]\n",
                orig_man.replace(b'"token_count": 15907', b'"token_count": 99'),
                orig_man.replace(b'"sha256": "be393fecf6d0394a', b'"sha256": "0000000000000000'),
                orig_man.replace(b'"id": "biruni_asturlab"', b'"id": "wrong"'),
            ):
                tmp.joinpath("biruni_corpus_manifest.json").write_bytes(mut_man)
                with self.assertRaises(VerificationError):
                    verify_pillar4_biruni_stereographic(self.prereg, track_dir=tmp)
            tmp.joinpath("biruni_corpus_manifest.json").write_bytes(orig_man)

            bad_lean_spec = dict(self.prereg, lean_spec=dict(self.prereg["lean_spec"], expected_theorem_count=21))
            with self.assertRaises(VerificationError):
                check_lean_static(tmp, bad_lean_spec)
            for req in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "HypersphereTensorsTorus.lean", "VerifyAxioms.lean", "axiom_audit.log"):
                tmp.joinpath(req).unlink()
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)
                shutil.copy2(self.track_dir.joinpath(req), tmp.joinpath(req))

            # Toolchain / lakefile / manifest / lean guards
            tmp.joinpath("lean-toolchain").write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                check_lean_static(tmp, self.prereg)
            shutil.copy2(self.track_dir.joinpath("lean-toolchain"), tmp.joinpath("lean-toolchain"))

            full_toml = (
                'name = "HypersphereTensorsTorus"\nversion = "0.1.0"\n'
                'defaultTargets = ["HypersphereTensorsTorus"]\npackages = []\nrequire = []\n'
                '[[lean_lib]]\nname = "HypersphereTensorsTorus"\n'
            )
            tmp.joinpath("lakefile.toml").write_text(full_toml, encoding="utf-8")
            self.assertEqual(check_lean_static(tmp, self.prereg)["theorem_count"], 22)
            for bad_toml in (
                full_toml + "# \u200b\n",
                'name = "Wrong"\ndefaultTargets = ["HypersphereTensorsTorus"]\n[[lean_lib]]\nname = "HypersphereTensorsTorus"\n',
                'name = "HypersphereTensorsTorus"\ndefaultTargets = ["Wrong"]\n[[lean_lib]]\nname = "HypersphereTensorsTorus"\n',
                'name = "HypersphereTensorsTorus"\ndefaultTargets = ["HypersphereTensorsTorus"]\n[[lean_lib]]\nname = "Wrong"\n',
                'name = "HypersphereTensorsTorus"\ndefaultTargets = ["HypersphereTensorsTorus"]\n[[require]]\nname = "mathlib"\n[[lean_lib]]\nname = "HypersphereTensorsTorus"\n',
                'name = "HypersphereTensorsTorus"\ndefaultTargets = ["HypersphereTensorsTorus"]\npackages = ["mathlib"]\n[[lean_lib]]\nname = "HypersphereTensorsTorus"\n',
                'name = "HypersphereTensorsTorus"\ndefaultTargets = ["HypersphereTensorsTorus"]\nmoreLeanArgs = ["--bad"]\n[[lean_lib]]\nname = "HypersphereTensorsTorus"\n',
            ):
                tmp.joinpath("lakefile.toml").write_text(bad_toml, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)
            shutil.copy2(self.track_dir.joinpath("lakefile.toml"), tmp.joinpath("lakefile.toml"))

            for bad_manifest in (
                '{"packages": ["x"]}\n',
                '{"packages": [], "name": "Wrong"}\n',
                '{"packages": [], "name": "HypersphereTensorsTorus", "extra": 1}\n',
                '{"packages": [], "name": "HypersphereTensorsTorus", "packagesDir": "x\u200b"}\n',
            ):
                tmp.joinpath("lake-manifest.json").write_text(bad_manifest, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)
            shutil.copy2(self.track_dir.joinpath("lake-manifest.json"), tmp.joinpath("lake-manifest.json"))

            orig_lean = self.track_dir.joinpath("HypersphereTensorsTorus.lean").read_text(encoding="utf-8")
            for bad_src in (
                orig_lean + "\nimport Init\n",
                orig_lean + "\nprivate def bad : Nat := sorry\n",
                orig_lean + "\nprivate def bad : Nat := by dsimp\n",
                orig_lean + "\nnoncomputable def bad : Nat := 1\n",
                orig_lean + "\ndef x : Bool := decide + native\n",
                orig_lean + "\n; theorem extraThm : True := trivial\n",
                orig_lean + "\ndef extraNat : Nat := 7\n",
                orig_lean + "\nprivate def dupPriv : Nat := 1\nprivate def dupPriv : Nat := 1\n",
                orig_lean.replace("theorem monarch2_factorization_eq_dense", "theorem wrong_thm_name"),
                orig_lean.replace("def monarchP : Nat := 16", "def monarchP : Nat := 32"),
                orig_lean.replace("def leechKissing : Nat := 196560", "-- removed"),
            ):
                tmp.joinpath("HypersphereTensorsTorus.lean").write_text(bad_src, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)
            shutil.copy2(self.track_dir.joinpath("HypersphereTensorsTorus.lean"), tmp.joinpath("HypersphereTensorsTorus.lean"))

            orig_ver = self.track_dir.joinpath("VerifyAxioms.lean").read_text(encoding="utf-8")
            for bad_ver in (
                orig_ver + "\nprivate def badv : Nat := sorry\n",
                orig_ver + "\n#eval 1\n",
                "\n".join(orig_ver.splitlines()[1:]) + "\n",
                orig_ver.replace("import HypersphereTensorsTorus", "import Init"),
                "\n".join(orig_ver.splitlines()[:-1]) + "\n",
            ):
                tmp.joinpath("VerifyAxioms.lean").write_text(bad_ver, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)
            shutil.copy2(self.track_dir.joinpath("VerifyAxioms.lean"), tmp.joinpath("VerifyAxioms.lean"))

            orig_log = self.track_dir.joinpath("axiom_audit.log").read_text(encoding="utf-8")
            log_lines = orig_log.splitlines()
            swapped_log = "\n".join([log_lines[1], log_lines[0]] + log_lines[2:]) + "\n"
            for bad_log in (
                "'HypersphereTensorsTorus.monarch2_factorization_eq_dense' depends on axioms: [propext]\n",
                "garbage audit output\n",
                orig_log + "'HypersphereTensorsTorus.extra' does not depend on any axioms\n",
                swapped_log,
            ):
                tmp.joinpath("axiom_audit.log").write_text(bad_log, encoding="utf-8")
                with self.assertRaises(VerificationError):
                    check_lean_static(tmp, self.prereg)

    def test_live_lean_mock_and_cli_static_roundtrip(self) -> None:
        audit_text = self.track_dir.joinpath("axiom_audit.log").read_text(encoding="utf-8")

        def ok_runner(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if "--version" in cmd:
                return 0, "Lean (version 4.36.0, x86_64-unknown-linux-gnu, Release)\n", ""
            if cmd[:3] == ["lake", "env", "lean"]:
                return 0, audit_text, ""
            return 0, "ok", ""

        res = run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=ok_runner)
        self.assertEqual(res["verified_theorems"], 22)
        self.assertIn("4.36.0", res["lean_version"])

        def fail_ver(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if "--version" in cmd:
                return 0, "Lean (version 4.0.0)\n", ""
            return ok_runner(cmd, cwd, env)

        with self.assertRaises(VerificationError):
            run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=fail_ver)

        def fail_build(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if cmd[:2] == ["lake", "build"]:
                return 1, "", "build failed"
            return ok_runner(cmd, cwd, env)

        with self.assertRaises(VerificationError):
            run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=fail_build)

        def fail_chk(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if "leanchecker" in cmd:
                return 1, "", "chk fail"
            return ok_runner(cmd, cwd, env)

        with self.assertRaises(VerificationError):
            run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=fail_chk)

        def fail_ax(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if "--version" not in cmd and cmd[:3] == ["lake", "env", "lean"]:
                return 1, audit_text, "ax fail"
            return ok_runner(cmd, cwd, env)

        with self.assertRaises(VerificationError):
            run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=fail_ax)

        def drift_ax(cmd: list[str], cwd: Path, env: dict[str, str]) -> tuple[int, str, str]:
            if "--version" not in cmd and cmd[:3] == ["lake", "env", "lean"]:
                return 0, audit_text.replace("\n", "\n\n", 1), ""
            return ok_runner(cmd, cwd, env)

        with self.assertRaises(VerificationError):
            run_live_lean_verification(self.track_dir, self.prereg, cmd_runner=drift_ax)

        # CLI --write and --check roundtrip in isolated temp copy
        with tempfile.TemporaryDirectory() as tmp_s:
            tmp = Path(tmp_s)
            for fname in (
                "hypersphere_tensors_torus_spec.md",
                "lean-toolchain",
                "lakefile.toml",
                "lake-manifest.json",
                "HypersphereTensorsTorus.lean",
                "VerifyAxioms.lean",
                "axiom_audit.log",
                "biruni_corpus_manifest.json",
                "verify_hypersphere_tensors_torus.py",
            ):
                shutil.copy2(self.track_dir.joinpath(fname), tmp.joinpath(fname))
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run_cli(["--write", "--static-lean"], track_dir=tmp), 0)
                self.assertEqual(run_cli(["--check", "--static-lean"], track_dir=tmp), 0)
            static_v = parse_strict_json(tmp.joinpath("hypersphere_tensors_torus_certificate.json").read_text(encoding="utf-8"))
            self.assertFalse(static_v["payload"]["verification_gates"]["G4"])
            self.assertFalse(static_v["payload"]["overall_pass"])
            self.assertFalse(static_v["payload"]["gate_verification_scope"]["live_lean_executed"])
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)

            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run_cli(["--write", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner), 0)
                self.assertEqual(run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner), 0)
            self.assertIn("live_lean_verified", tmp.joinpath("REPORT.md").read_text(encoding="utf-8"))
            live_v = parse_strict_json(tmp.joinpath("hypersphere_tensors_torus_certificate.json").read_text(encoding="utf-8"))
            self.assertTrue(live_v["payload"]["overall_pass"])
            self.assertTrue(live_v["payload"]["gate_verification_scope"]["live_lean_executed"])

            orig_v_bytes = tmp.joinpath("hypersphere_tensors_torus_certificate.json").read_bytes()
            orig_r_bytes = tmp.joinpath("REPORT.md").read_bytes()

            tmp.joinpath("hypersphere_tensors_torus_certificate.json").unlink()
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)
            tmp.joinpath("hypersphere_tensors_torus_certificate.json").write_bytes(orig_v_bytes)

            tmp.joinpath("REPORT.md").unlink()
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)
            tmp.joinpath("REPORT.md").write_bytes(orig_r_bytes)

            tmp.joinpath("hypersphere_tensors_torus_certificate.json").write_bytes(orig_v_bytes.replace(b'"overall_pass": true', b'"overall_pass": 1'))
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)

            noncanonical_v = (json.dumps(live_v, sort_keys=True, indent=4) + "\n").encode("utf-8")
            tmp.joinpath("hypersphere_tensors_torus_certificate.json").write_bytes(noncanonical_v)
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)

            tmp.joinpath("hypersphere_tensors_torus_certificate.json").write_text('{"tampered": 1}\n', encoding="utf-8")
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)
            tmp.joinpath("hypersphere_tensors_torus_certificate.json").write_bytes(orig_v_bytes)

            tmp.joinpath("REPORT.md").write_text("tampered\n", encoding="utf-8")
            with self.assertRaises(VerificationError):
                with contextlib.redirect_stdout(io.StringIO()):
                    run_cli(["--check", "--live-lean"], track_dir=tmp, cmd_runner=ok_runner)
            tmp.joinpath("REPORT.md").write_bytes(orig_r_bytes)

            # Fractional LCM coverage on 64x64 matrix multiplication
            fa = [[Fraction(1, 6) if i == j == 0 else Fraction(0) for j in range(64)] for i in range(64)]
            fa[0][1] = Fraction(1, 10)
            fb = [[Fraction(1, 15) if i == j == 0 else (Fraction(1, 21) if i == 1 and j == 0 else Fraction(0)) for j in range(64)] for i in range(64)]
            fc = mat64_mul(fa, fb)
            self.assertEqual(fc[0][0], Fraction(1, 6) * Fraction(1, 15) + Fraction(1, 10) * Fraction(1, 21))


if __name__ == "__main__":
    raise SystemExit(run_cli())
