"""Exact Pure-Z/Q & Pure-Init Lean 4.36.0 Verifier for Echelon, Delsarte LP & Schur Certificates.

Strictly CPU-only, pure stdlib, zero floats, zero AST Div/Pow/Assert/AnnAssign/NamedExpr,
zero reflection/dunder escapes, zero unix_home_path leaks.
"""

import ast
from fractions import Fraction
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest


BASE_DIR = os.path.dirname(os.path.abspath(__file__))
SPEC_FILENAME = "echelon_delsarte_schur_spec.md"
SPEC_SHA256 = "b84b6f15f1e7c3573b2ab4076bc67782682bf78eff2328bdad47e793a1190099"
CERTIFICATE_FILENAME = "echelon_delsarte_schur_certificate.json"
REPORT_FILENAME = "REPORT.md"

LEAN_SOURCE_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "EchelonDelsarteSchur.lean",
    "VerifyAxioms.lean",
    "axiom_audit.log",
)

STATIC_INPUT_FILES = (
    SPEC_FILENAME,
    "verify_echelon_delsarte_schur.py",
    *LEAN_SOURCE_FILES,
)

EXTERNAL_CLI_GATES_REQUIRED = (
    "3x -I --check --json and --live-lean --check --json bit-identical parity",
    "3x -I --test full unit and negative-control suite",
    "clean git status, zero .lake, zero __pycache__, zero CRLF, zero host-path leaks",
)

BANNED_PYTHON_MODULES = frozenset({
    "math",
    "cmath",
    "decimal",
    "random",
    "numpy",
    "scipy",
    "torch",
    "sympy",
    "pandas",
    "jax",
    "ctypes",
    "pickle",
    "marshal",
    "statistics",
    "operator",
    "importlib",
    "builtins",
    "types",
    "inspect",
})

BANNED_PYTHON_CALL_NAMES = frozenset({
    "float",
    "round",
    "complex",
    "pow",
    "divmod",
    "__import__",
    "getattr",
    "setattr",
    "delattr",
    "globals",
    "locals",
    "vars",
    "eval",
    "exec",
    "compile",
    "breakpoint",
})

BANNED_PYTHON_REFLECTION_NAMES = frozenset({
    "__builtins__",
    "__globals__",
    "__loader__",
    "__spec__",
    "__code__",
    "__closure__",
    "__subclasses__",
    "__class__",
    "__base__",
    "__bases__",
    "__mro__",
    "__dict__",
    "__getattribute__",
    "__reduce__",
    "__new__",
    "__truediv__",
    "__rtruediv__",
    "__itruediv__",
    "__pow__",
    "__float__",
})

NON_EXACT_FRACTION_STR_RE = re.compile(r"(?:[.eE]|inf|nan)", re.IGNORECASE)

BANNED_LEAN_TOKENS = (
    "sorry",
    "admit",
    "axiom ",
    "opaque ",
    "classical",
    "Classical",
    "propext",
    "Quot.sound",
    "sorryAx",
    "native_decide",
    "bv_decide",
    "omega",
    "ac_rfl",
    "simp",
    "dsimp",
    "csimp",
    "set_option",
    "partial",
    "unsafe",
    "macro",
    "elab",
    "syntax",
    "dbg_trace",
    "mkSorry",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "noncomputable",
)

BANNED_LEAN_EXTRA_PATTERNS = (
    ("decide_native", re.compile(r"\bdecide\s*\+\s*native\b")),
    ("decide_config", re.compile(r"\bdecide\s*\(\s*config\b")),
    ("hash_eval", re.compile(r"(?m)^\s*#eval\b")),
    ("hash_print", re.compile(r"(?m)^\s*#print\b")),
    ("interp_string", re.compile(r'(?<![A-Za-z0-9_\'.])[A-Za-z_][A-Za-z0-9_\']*\s*!\s*"')),
    ("attr_bracket", re.compile(r"@\[")),
    ("meta_decl", re.compile(r"(?<![A-Za-z0-9_.'])\bmeta\b")),
)

HOME_LEAK_PATTERNS = (
    re.compile(chr(47) + "ho" + "me" + chr(47) + r"[A-Za-z0-9._-]+"),
    re.compile(chr(47) + "Us" + "ers" + chr(47) + r"[A-Za-z0-9._-]+"),
)

FORBIDDEN_ARTIFACT_EXTS = (".pyc", ".pyo", ".npy", ".npz", ".pkl")


# ---------------------------------------------------------------------------
# Section 0: Strict I/O, Pure-Z/Q Helpers, Strict JSON, & Specification Lock
# ---------------------------------------------------------------------------

def _read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def _read_text(path):
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def _write_bytes(path, data):
    with open(path, "wb") as f:
        f.write(data)


def _write_text(path, text):
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def require_ok(cond, msg):
    if not cond:
        raise ValueError(msg)


def assert_pillar_checks(pillar_name, checks):
    failed = [k for k, ok in sorted(checks.items()) if not ok]
    require_ok(len(failed) == 0, f"PILLAR_CHECKS_FAILED:{pillar_name}:{failed}")


def is_strict_int(val):
    return type(val) is int


def strict_eq(a, b):
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if a.keys() != b.keys():
            return False
        return all(strict_eq(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        if len(a) != len(b):
            return False
        return all(strict_eq(xa, xb) for xa, xb in zip(a, b))
    return a == b


def q_new(num, den=1):
    require_ok(is_strict_int(num) and is_strict_int(den) and den != 0, "q_new_invalid")
    return Fraction(num, den)


def ipow(base, exp):
    require_ok(is_strict_int(base) and is_strict_int(exp) and exp >= 0, "ipow_invalid")
    out = 1
    b = base
    e = exp
    while e > 0:
        if (e & 1) == 1:
            out = out * b
        b = b * b
        e = e >> 1
    return out


def isqrt_exact(n):
    require_ok(is_strict_int(n) and n >= 0, "isqrt_invalid")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + (n // x)) >> 1
        if y >= x:
            break
        x = y
    return x


def q_div(a, b):
    require_ok(isinstance(a, Fraction) or is_strict_int(a), "q_div_left_invalid")
    require_ok(isinstance(b, Fraction) or is_strict_int(b), "q_div_right_invalid")
    fa = a if isinstance(a, Fraction) else Fraction(a, 1)
    fb = b if isinstance(b, Fraction) else Fraction(b, 1)
    require_ok(fb.numerator != 0, "q_div_zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def q_str(q):
    require_ok(isinstance(q, Fraction), "q_str_invalid")
    if q.denominator == 1:
        return str(q.numerator)
    return str(q.numerator) + chr(47) + str(q.denominator)


def parse_q(val):
    if is_strict_int(val):
        return Fraction(val, 1)
    require_ok(isinstance(val, str), "parse_q_type")
    s = val.strip()
    require_ok(len(s) > 0, "parse_q_empty")
    slash = chr(47)
    if slash in s:
        parts = s.split(slash)
        require_ok(len(parts) == 2, "parse_q_slash")
        n_s, d_s = parts[0].strip(), parts[1].strip()
        require_ok(re.fullmatch(r"-?[0-9]+", n_s) is not None and len(n_s) <= 200, "parse_q_num")
        require_ok(re.fullmatch(r"-?[0-9]+", d_s) is not None and len(d_s) <= 200, "parse_q_den")
        den = int(d_s)
        require_ok(den != 0, "parse_q_zero")
        return Fraction(int(n_s), den)
    require_ok(re.fullmatch(r"-?[0-9]+", s) is not None and len(s) <= 200, "parse_q_int")
    return Fraction(int(s), 1)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")


def loads_strict_json(raw):
    def _reject_float(tok):
        raise ValueError(f"STRICT_JSON_FLOAT_FORBIDDEN: {tok}")

    def _reject_const(tok):
        raise ValueError(f"STRICT_JSON_CONST_FORBIDDEN: {tok}")

    def _no_dup_pairs(pairs):
        out = {}
        for k, v in pairs:
            require_ok(k not in out, f"STRICT_JSON_DUPLICATE_KEY: {k}")
            out[k] = v
        return out

    return json.loads(
        raw,
        parse_float=_reject_float,
        parse_constant=_reject_const,
        object_pairs_hook=_no_dup_pairs,
    )


def validate_strict_json_tree(obj, path="$"):
    if obj is None or isinstance(obj, (bool, str, int)):
        return
    if isinstance(obj, float):
        raise ValueError(f"STRICT_JSON_FLOAT_OBJECT at {path}")
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            validate_strict_json_tree(item, f"{path}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(isinstance(k, str), f"STRICT_JSON_NON_STR_KEY at {path}")
            validate_strict_json_tree(v, f"{path}.{k}")
        return
    raise ValueError(f"STRICT_JSON_UNSUPPORTED_TYPE at {path}: {str(type(obj))}")


def validate_spec_config(cfg):
    validate_strict_json_tree(cfg, "spec")
    required_top = (
        ("schema", "math0.echelon_delsarte_schur_spec.v1"),
        ("study", "echelon-delsarte-schur-lean4"),
        ("execution_mode", "cpu_only_pure_q_and_pure_init_lean436"),
    )
    for key, exp in required_top:
        require_ok(cfg.get(key) == exp, f"spec_mismatch:{key}")
    gate_cfg = cfg.get("gates")
    expected_gate_keys = (
        "lean_zero_axioms_24_of_24",
        "hexagon_rational_qsqrt3_delsarte_paley",
        "echelon_headtail_cost_bareiss_exact",
        "heritage_ast_r5_28_parity_audit",
    )
    require_ok(isinstance(gate_cfg, dict) and strict_eq(sorted(gate_cfg.keys()), sorted(expected_gate_keys)), "spec_gates_keys")
    for gate_k in expected_gate_keys:
        require_ok(isinstance(gate_cfg.get(gate_k), str) and len(gate_cfg.get(gate_k).strip()) > 0, f"spec_gate_desc:{gate_k}")
    expected_hex = {
        "app_g_row8_target_den": 1000,
        "app_g_row8_target_num": 3476,
        "app_g_row8_l2_den": 76545,
        "app_g_row8_l2_num": 53056,
        "app_g_row8_u3_den": 23063040,
        "app_g_row8_u3_num": 25337363,
        "cutoff_counterterm_den": 3,
        "cutoff_counterterm_num": -4,
        "delsarte_e8_bound": 240,
        "delsarte_e8_c0": 462,
        "delsarte_e8_f1": 110880,
        "delsarte_s3_v120_c0": 217,
        "delsarte_s3_v120_f1": 28800,
        "delsarte_s3_v120_floor": 132,
        "delsarte_s3_v120_s_den": 21,
        "delsarte_s3_v120_s_num": 17,
        "delsarte_s3_v720_card": 720,
        "hagedorn_x_a": 7,
        "hagedorn_x_b": -4,
        "hagedorn_y_a": 2,
        "hagedorn_y_b": -1,
        "paley_p11": 11,
        "paley_p7": 7,
        "paley_kronecker_width": 192,
    }
    hex_spec = cfg.get("hexagon_spec")
    require_ok(isinstance(hex_spec, dict) and strict_eq(hex_spec, expected_hex), "spec_hex_spec")
    expected_ech = {
        "cost_4096_16_factor": 1000,
        "cost_4096_16384_32_factor": 400,
        "cost_ht_const": 48,
        "cost_ns5_const": 20,
        "bareiss_op_const": 3,
        "singular_matrix_rows": [[2, 4, 6], [1, 3, 5], [3, 7, 11]],
        "singular_nullspace_vec": [1, -2, 1],
    }
    ech_spec = cfg.get("echelon_spec")
    require_ok(isinstance(ech_spec, dict) and strict_eq(ech_spec, expected_ech), "spec_echelon_spec")
    expected_her = {
        "kashi_polish_scale": 2,
        "samawal_pyramidal_n": 10,
        "samawal_pyramidal_sum_sq": 385,
    }
    her_spec = cfg.get("heritage_spec")
    require_ok(isinstance(her_spec, dict) and strict_eq(her_spec, expected_her), "spec_heritage_spec")
    exp_r5 = cfg.get("expected_r5_controls")
    r5_list = cfg.get("r5_control_names")
    require_ok(is_strict_int(exp_r5) and exp_r5 >= 20, "spec_r5_min")
    require_ok(isinstance(r5_list, list) and len(r5_list) == exp_r5 and len(set(r5_list)) == exp_r5, "spec_r5_list")
    lean_spec = cfg.get("lean_spec")
    require_ok(isinstance(lean_spec, dict), "spec_lean_spec_missing")
    require_ok(lean_spec.get("toolchain") == "leanprover/lean4:v4.36.0", "spec_toolchain")
    require_ok(strict_eq(lean_spec.get("allow_packages"), []), "spec_allow_packages")
    forb_ax = lean_spec.get("forbidden_axioms")
    require_ok(
        isinstance(forb_ax, list)
        and all(isinstance(ax, str) for ax in forb_ax)
        and all(req_ax in forb_ax for req_ax in ("Classical.choice", "propext", "Quot.sound", "sorryAx")),
        "spec_forbidden_axioms",
    )
    thms = lean_spec.get("theorem_names")
    exp_thm = lean_spec.get("expected_theorem_count")
    require_ok(is_strict_int(exp_thm) and exp_thm >= 20, "spec_thm_min")
    require_ok(isinstance(thms, list) and len(thms) == exp_thm and len(set(thms)) == exp_thm, "spec_thm_list")
    expected_cb = {
        "appGRow8TargetDen": hex_spec["app_g_row8_target_den"],
        "appGRow8TargetNum": hex_spec["app_g_row8_target_num"],
        "bareissOpConst": ech_spec["bareiss_op_const"],
        "costHtConst": ech_spec["cost_ht_const"],
        "costNs5Const": ech_spec["cost_ns5_const"],
        "cutoffCountertermDen": hex_spec["cutoff_counterterm_den"],
        "cutoffCountertermNum": hex_spec["cutoff_counterterm_num"],
        "delsarteE8Bound": hex_spec["delsarte_e8_bound"],
        "delsarteS3V120Floor": hex_spec["delsarte_s3_v120_floor"],
        "delsarteS3V120SDen": hex_spec["delsarte_s3_v120_s_den"],
        "delsarteS3V120SNum": hex_spec["delsarte_s3_v120_s_num"],
        "delsarteS3V720Card": hex_spec["delsarte_s3_v720_card"],
        "expectedTheoremCount": exp_thm,
        "hagedornXA": hex_spec["hagedorn_x_a"],
        "hagedornXB": hex_spec["hagedorn_x_b"],
        "hagedornYA": hex_spec["hagedorn_y_a"],
        "hagedornYB": hex_spec["hagedorn_y_b"],
        "paleyP11": hex_spec["paley_p11"],
        "paleyP7": hex_spec["paley_p7"],
    }
    cb = lean_spec.get("cross_bound_constants")
    require_ok(isinstance(cb, dict) and strict_eq(cb, expected_cb), "spec_cross_bound_missing")


def load_locked_spec(root=BASE_DIR, expected_sha=SPEC_SHA256):
    spec_path = os.path.join(root, SPEC_FILENAME)
    require_ok(os.path.isfile(spec_path), "SPEC_MISSING")
    raw_bytes = _read_bytes(spec_path)
    require_ok(b"\r" not in raw_bytes, "SPEC_CRLF")
    actual_sha = sha256_bytes(raw_bytes)
    require_ok(actual_sha == expected_sha, f"SPEC_SHA256_MISMATCH: {actual_sha}")
    text = raw_bytes.decode("utf-8")
    matches = re.findall(r"```json\s*(\{.*?\})\s*```", text, flags=re.S)
    require_ok(len(matches) == 1, "SPEC_JSON_BLOCK_COUNT")
    cfg = loads_strict_json(matches[0])
    validate_spec_config(cfg)
    return cfg, actual_sha


# ---------------------------------------------------------------------------
# Section 1: Pure-Q Python AST & Directory Hygiene Scanners
# ---------------------------------------------------------------------------

def _is_isinstance_type_arg(node, parent, grandparent):
    if isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name) and parent.func.id == "isinstance":
        if len(parent.args) >= 2 and parent.args[1] is node:
            return True
    if isinstance(parent, ast.Tuple) and isinstance(grandparent, ast.Call) and isinstance(grandparent.func, ast.Name) and grandparent.func.id == "isinstance":
        if len(grandparent.args) >= 2 and grandparent.args[1] is parent:
            return True
    return False


def _is_allowed_fraction_name_use(node, parent, grandparent):
    if isinstance(parent, ast.Call) and parent.func is node:
        return True
    if isinstance(parent, ast.Assign) and parent.value is node:
        return True
    return _is_isinstance_type_arg(node, parent, grandparent)


def _check_block_dup_defs(stmts):
    seen = set()
    for st in stmts:
        if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require_ok(st.name not in seen, f"AST_DUP_DEF:{st.name}")
            seen.add(st.name)
            _check_block_dup_defs(st.body)
        elif isinstance(st, ast.If):
            _check_block_dup_defs(st.body)
            _check_block_dup_defs(st.orelse)
        elif isinstance(st, (ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(st.body)
            _check_block_dup_defs(st.orelse)
        elif isinstance(st, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(st.body)
        elif isinstance(st, (ast.Try, ast.TryStar)):
            _check_block_dup_defs(st.body)
            for h in st.handlers:
                _check_block_dup_defs(h.body)
            _check_block_dup_defs(st.orelse)
            _check_block_dup_defs(st.finalbody)
        elif isinstance(st, ast.Match):
            for case in st.cases:
                _check_block_dup_defs(case.body)


def scan_python_ast_hygiene(py_path):
    require_ok(os.path.isfile(py_path), "AST_PY_MISSING")
    raw_bytes = _read_bytes(py_path)
    require_ok(b"\r" not in raw_bytes, "AST_PY_CRLF")
    tree = ast.parse(raw_bytes.decode("utf-8"), filename=py_path)
    _check_block_dup_defs(tree.body)
    counts = {
        "float_consts": 0,
        "complex_consts": 0,
        "divs": 0,
        "pows": 0,
        "asserts": 0,
        "ann_assigns": 0,
        "named_exprs": 0,
    }
    banned_imports = []
    banned_calls = []

    parent_map = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parent_map[id(child)] = parent

    fraction_aliases = {"Fraction"}
    fractions_mod_aliases = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod_top = alias.name.split(".")[0]
                if mod_top in BANNED_PYTHON_MODULES:
                    banned_imports.append(alias.name)
                elif alias.name == "fractions":
                    fractions_mod_aliases.add(alias.asname or alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                mod_top = node.module.split(".")[0]
                if mod_top in BANNED_PYTHON_MODULES:
                    banned_imports.append(node.module)
                elif node.module == "fractions" and node.level > 0:
                    banned_imports.append(f".{node.module}")
            for alias in node.names:
                if alias.name == "*":
                    banned_imports.append(f"{node.module or '.'}.*")
                elif node.module is None:
                    alias_top = alias.name.split(".")[0]
                    if alias_top in BANNED_PYTHON_MODULES:
                        banned_imports.append(alias.name)
                elif node.module == "fractions" and alias.name == "Fraction":
                    fraction_aliases.add(alias.asname or alias.name)

    changed = True
    while changed:
        changed = False
        for node in ast.walk(tree):
            if not isinstance(node, ast.Assign):
                continue
            rhs = node.value
            is_frac_rhs = (
                (isinstance(rhs, ast.Name) and rhs.id in fraction_aliases)
                or (
                    isinstance(rhs, ast.Attribute)
                    and rhs.attr == "Fraction"
                    and isinstance(rhs.value, ast.Name)
                    and rhs.value.id in fractions_mod_aliases
                )
            )
            is_mod_rhs = isinstance(rhs, ast.Name) and rhs.id in fractions_mod_aliases
            for tgt in node.targets:
                if isinstance(tgt, ast.Name):
                    if is_frac_rhs and tgt.id not in fraction_aliases:
                        fraction_aliases.add(tgt.id)
                        changed = True
                    if is_mod_rhs and tgt.id not in fractions_mod_aliases:
                        fractions_mod_aliases.add(tgt.id)
                        changed = True

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                counts["float_consts"] = counts["float_consts"] + 1
            elif isinstance(node.value, complex):
                counts["complex_consts"] = counts["complex_consts"] + 1
        elif isinstance(node, ast.Div):
            counts["divs"] = counts["divs"] + 1
        elif isinstance(node, ast.Pow):
            counts["pows"] = counts["pows"] + 1
        elif isinstance(node, ast.Assert):
            counts["asserts"] = counts["asserts"] + 1
        elif isinstance(node, ast.AnnAssign):
            counts["ann_assigns"] = counts["ann_assigns"] + 1
        elif isinstance(node, ast.NamedExpr):
            counts["named_exprs"] = counts["named_exprs"] + 1
        elif isinstance(node, ast.Name):
            parent = parent_map.get(id(node))
            grandparent = parent_map.get(id(parent)) if parent is not None else None
            if node.id in BANNED_PYTHON_CALL_NAMES or node.id in BANNED_PYTHON_REFLECTION_NAMES:
                if not (node.id in ("float", "complex") and _is_isinstance_type_arg(node, parent, grandparent)):
                    banned_calls.append(node.id)
            elif node.id in fraction_aliases and isinstance(node.ctx, ast.Load):
                if not _is_allowed_fraction_name_use(node, parent, grandparent):
                    banned_calls.append("Fraction_indirect")
        elif isinstance(node, ast.Attribute):
            is_re_compile = (
                node.attr == "compile"
                and isinstance(node.value, ast.Name)
                and node.value.id == "re"
            )
            if (
                (node.attr in BANNED_PYTHON_CALL_NAMES and not is_re_compile)
                or node.attr in ("from_float", "from_decimal")
                or (node.attr.startswith("__") and node.attr.endswith("__"))
            ):
                banned_calls.append(node.attr)
        elif isinstance(node, ast.Call):
            if not isinstance(node.func, (ast.Name, ast.Attribute)):
                banned_calls.append("non_direct_call")
            else:
                is_frac_call = (
                    (isinstance(node.func, ast.Name) and node.func.id in fraction_aliases)
                    or (
                        isinstance(node.func, ast.Attribute)
                        and node.func.attr == "Fraction"
                        and isinstance(node.func.value, ast.Name)
                        and node.func.value.id in fractions_mod_aliases
                    )
                )
                if is_frac_call:
                    for arg in list(node.args) + [kw.value for kw in node.keywords]:
                        if isinstance(arg, ast.Constant) and (
                            isinstance(arg.value, (float, complex))
                            or (isinstance(arg.value, str) and NON_EXACT_FRACTION_STR_RE.search(arg.value) is not None)
                        ):
                            banned_calls.append("Fraction_non_exact")
                elif isinstance(node.func, ast.Attribute) and node.func.attr == "Fraction":
                    banned_calls.append("Fraction_attr_call")

    require_ok(counts["float_consts"] == 0, "AST_FLOAT_FOUND")
    require_ok(counts["complex_consts"] == 0, "AST_COMPLEX_FOUND")
    require_ok(counts["divs"] == 0, "AST_DIV_FOUND")
    require_ok(counts["pows"] == 0, "AST_POW_FOUND")
    require_ok(counts["asserts"] == 0, "AST_ASSERT_FOUND")
    require_ok(counts["ann_assigns"] == 0, "AST_ANNASSIGN_FOUND")
    require_ok(counts["named_exprs"] == 0, "AST_NAMEDEXPR_FOUND")
    require_ok(len(banned_imports) == 0, "AST_BANNED_IMPORT")
    require_ok(len(banned_calls) == 0, "AST_BANNED_CALL")
    return {**counts, "banned_imports": banned_imports, "banned_calls": banned_calls}


def scan_text_for_leaks(text, label):
    for pat in HOME_LEAK_PATTERNS:
        require_ok(pat.search(text) is None, f"HOME_LEAK:{label}")


def scan_repo_hygiene(root=BASE_DIR):
    require_ok(not os.path.exists(os.path.join(root, ".lake")), "FORBIDDEN_DOT_LAKE")
    pycache_hits = []
    bad_ext_hits = []
    symlink_hits = []
    elf_hits = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        for d in dirnames:
            full_d = os.path.join(dirpath, d)
            if os.path.islink(full_d):
                symlink_hits.append(d)
            if d == "__pycache__":
                pycache_hits.append(full_d)
        for fn in sorted(filenames):
            full_f = os.path.join(dirpath, fn)
            if os.path.islink(full_f):
                symlink_hits.append(fn)
            if fn.lower().endswith(FORBIDDEN_ARTIFACT_EXTS):
                bad_ext_hits.append(fn)
            elif os.path.isfile(full_f):
                head = _read_bytes(full_f)[:4]
                if head == b"\x7fELF":
                    elf_hits.append(fn)
    require_ok(len(symlink_hits) == 0, "FORBIDDEN_SYMLINK")
    require_ok(len(pycache_hits) == 0, "FORBIDDEN_PYCACHE")
    require_ok(len(bad_ext_hits) == 0, "FORBIDDEN_ARTIFACT_EXT")
    require_ok(len(elf_hits) == 0, "FORBIDDEN_ELF_BINARY")

    crlf_files = []
    for rel in STATIC_INPUT_FILES:
        full = os.path.join(root, rel)
        require_ok(os.path.isfile(full), f"INPUT_MISSING:{rel}")
        raw = _read_bytes(full)
        if b"\r" in raw:
            crlf_files.append(rel)
        scan_text_for_leaks(raw.decode("utf-8"), rel)
    require_ok(len(crlf_files) == 0, f"INPUT_CRLF:{crlf_files}")
    return {"scanned_inputs": list(STATIC_INPUT_FILES), "pycache_count": 0, "crlf_count": 0, "leak_count": 0}


# ---------------------------------------------------------------------------
# Section 2: Stateful Lean 4.36.0 Static + Live Verification
# ---------------------------------------------------------------------------

def strip_lean_comments(src):
    out = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line = False
    in_string = False
    raw_hashes = None
    escaped = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i = i + 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth = block_depth + 1
                i = i + 2
            elif ch == "-" and nxt == "/":
                block_depth = block_depth - 1
                if block_depth == 0:
                    out.append(" ")
                i = i + 2
            else:
                if ch == "\n":
                    out.append("\n")
                i = i + 1
        elif raw_hashes is not None:
            out.append(ch)
            if ch == '"' and src[i + 1 : i + 1 + raw_hashes] == "#" * raw_hashes:
                out.append("#" * raw_hashes)
                i = i + 1 + raw_hashes
                raw_hashes = None
            else:
                i = i + 1
        elif in_string:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            i = i + 1
        else:
            prev = out[-1] if out else ""
            prev_ident = prev != "" and (prev.isalnum() or prev in ("_", "'"))
            if ch == "-" and nxt == "-":
                in_line = True
                i = i + 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i = i + 2
            elif ch == "r" and not prev_ident:
                j = i + 1
                while j < n and src[j] == "#":
                    j = j + 1
                hashes = j - (i + 1)
                if hashes >= 0 and j < n and src[j] == '"':
                    raw_hashes = hashes
                    out.append(src[i : j + 1])
                    i = j + 1
                    continue
                out.append(ch)
                i = i + 1
            elif ch == "'" and not prev_ident:
                require_ok(i + 1 < n and src[i + 1] != "\n", "LEAN_UNCLOSED_CHAR")
                if src[i + 1] == "\\":
                    k = i + 2
                    require_ok(k < n and src[k] != "\n", "LEAN_UNCLOSED_CHAR")
                    k = k + 1
                    while k < n and src[k] not in ("'", "\n"):
                        k = k + 1
                    require_ok(k < n and src[k] == "'", "LEAN_UNCLOSED_CHAR")
                    out.append(src[i : k + 1])
                    i = k + 1
                else:
                    require_ok(i + 2 < n and src[i + 1] != "'" and src[i + 2] == "'", "LEAN_UNCLOSED_CHAR")
                    out.append(src[i : i + 3])
                    i = i + 3
            elif ch == '"':
                in_string = True
                out.append(ch)
                i = i + 1
            else:
                out.append(ch)
                i = i + 1

    require_ok(block_depth == 0, "LEAN_UNCLOSED_COMMENT")
    require_ok(not in_string, "LEAN_UNCLOSED_STRING")
    require_ok(raw_hashes is None, "LEAN_UNCLOSED_RAW_STRING")
    return "".join(out)


def validate_lean_toolchain(root, cfg):
    tc_path = os.path.join(root, "lean-toolchain")
    require_ok(os.path.isfile(tc_path), "LEAN_TOOLCHAIN_MISSING")
    tc_raw = _read_bytes(tc_path)
    require_ok(b"\r" not in tc_raw, "LEAN_TOOLCHAIN_CRLF")
    require_ok(tc_raw.decode("utf-8").strip() == cfg["lean_spec"]["toolchain"], "LEAN_TOOLCHAIN_MISMATCH")


def validate_lakefile_toml(root, cfg):
    lf_path = os.path.join(root, "lakefile.toml")
    require_ok(os.path.isfile(lf_path), "LAKEFILE_MISSING")
    lf_raw = _read_bytes(lf_path)
    require_ok(b"\r" not in lf_raw, "LAKEFILE_CRLF")
    data = tomllib.loads(lf_raw.decode("utf-8"))
    mod = cfg["lean_spec"]["module"]
    require_ok(data.get("name") == mod, "LAKEFILE_NAME")
    require_ok(strict_eq(data.get("defaultTargets"), [mod]), "LAKEFILE_TARGETS")
    require_ok("require" not in data, "LAKEFILE_REQUIRE_FORBIDDEN")
    lean_lib = data.get("lean_lib")
    require_ok(isinstance(lean_lib, list) and len(lean_lib) == 1 and isinstance(lean_lib[0], dict), "LAKEFILE_LIB")
    require_ok(lean_lib[0].get("name") == mod, "LAKEFILE_LIB")
    require_ok(strict_eq(sorted(lean_lib[0].keys()), ["name"]), "LAKEFILE_LIB_KEYS")
    for k in data.keys():
        require_ok(k in ("name", "version", "defaultTargets", "lean_lib"), f"LAKEFILE_EXTRA_KEY:{k}")


def validate_lake_manifest(root, cfg):
    lm_path = os.path.join(root, "lake-manifest.json")
    require_ok(os.path.isfile(lm_path), "MANIFEST_MISSING")
    lm_raw = _read_bytes(lm_path)
    require_ok(b"\r" not in lm_raw, "MANIFEST_CRLF")
    lm = loads_strict_json(lm_raw.decode("utf-8"))
    require_ok(isinstance(lm, dict), "MANIFEST_NOT_DICT")
    require_ok(strict_eq(lm.get("packages"), cfg["lean_spec"]["allow_packages"]), "MANIFEST_PACKAGES_NONEMPTY")
    for k in lm.keys():
        require_ok(k in ("version", "packagesDir", "packages", "name", "lakeDir"), f"MANIFEST_EXTRA_KEY:{k}")


def parse_lean_consts(stripped):
    defs = {}
    for m in re.finditer(r"(?m)^def\s+([A-Za-z0-9_]+)\s*:\s*(Nat|Int)\s*:=\s*(-?[0-9]+)\s*$", stripped):
        defs[m.group(1)] = int(m.group(3))
    return defs


def validate_lean_module(root, cfg):
    mod = cfg["lean_spec"]["module"]
    lean_path = os.path.join(root, f"{mod}.lean")
    require_ok(os.path.isfile(lean_path), "LEAN_MODULE_MISSING")
    raw_bytes = _read_bytes(lean_path)
    require_ok(b"\r" not in raw_bytes, "LEAN_MODULE_CRLF")
    stripped = strip_lean_comments(raw_bytes.decode("utf-8"))

    require_ok(re.search(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\b", stripped) is None, "LEAN_IMPORT_FORBIDDEN")
    for tok in BANNED_LEAN_TOKENS:
        pat = (r"(?m)\b" if tok.endswith(" ") else r"\b") + re.escape(tok.strip()) + r"\b"
        require_ok(re.search(pat, stripped) is None, f"LEAN_BANNED_TOKEN:{tok.strip()}")
    for label, pat in BANNED_LEAN_EXTRA_PATTERNS:
        require_ok(pat.search(stripped) is None, f"LEAN_BANNED_TOKEN:{label}")

    decl_pat = re.compile(
        r"(?m)^\s*((?:(?:private|protected|local|scoped|noncomputable|unsafe|partial)\s+)*)"
        r"(?:theorem|lemma)\s+([A-Za-z0-9_']+)\b"
    )
    decl_matches = list(decl_pat.finditer(stripped))
    all_thm_tokens = re.findall(r"\b(?:theorem|lemma)\b", stripped)
    require_ok(len(decl_matches) == len(all_thm_tokens), "LEAN_NON_LINE_INITIAL_THEOREM")
    pub_thms = [
        m.group(2)
        for m in decl_matches
        if "private" not in m.group(1).split()
    ]
    expected_thms = cfg["lean_spec"]["theorem_names"]
    require_ok(len(pub_thms) == len(set(pub_thms)), "LEAN_DUPLICATE_THEOREM")
    require_ok(len(pub_thms) == cfg["lean_spec"]["expected_theorem_count"], "LEAN_UNEXPECTED_THEOREM_COUNT")
    require_ok(strict_eq(sorted(pub_thms), sorted(expected_thms)), "LEAN_THEOREM_SET_MISMATCH")

    defs = parse_lean_consts(stripped)
    expected_consts = cfg["lean_spec"]["cross_bound_constants"]
    for cname, exp_val in expected_consts.items():
        require_ok(strict_eq(defs.get(cname), exp_val), f"LEAN_CONST_MISMATCH:{cname}")
    return {"module": mod, "public_theorem_count": len(pub_thms), "verified_theorem_names": expected_thms, "cross_bound_constants": expected_consts}


def validate_verify_axioms_and_log(root, cfg):
    mod = cfg["lean_spec"]["module"]
    vmod = cfg["lean_spec"]["verify_module"]
    vpath = os.path.join(root, f"{vmod}.lean")
    lpath = os.path.join(root, "axiom_audit.log")
    require_ok(os.path.isfile(vpath), "VERIFY_AXIOMS_MISSING")
    require_ok(os.path.isfile(lpath), "AXIOM_LOG_MISSING")

    vraw = _read_bytes(vpath)
    lraw = _read_bytes(lpath)
    require_ok(b"\r" not in vraw, "VERIFY_AXIOMS_CRLF")
    require_ok(b"\r" not in lraw, "AXIOM_LOG_CRLF")

    vlines = [ln.strip() for ln in strip_lean_comments(vraw.decode("utf-8")).splitlines() if ln.strip()]
    expected_thms = cfg["lean_spec"]["theorem_names"]
    expected_vlines = [f"import {mod}"] + [f"#print axioms {mod}.{t}" for t in expected_thms]
    require_ok(strict_eq(vlines, expected_vlines), "VERIFY_AXIOMS_LINES")

    log_lines = [ln.strip() for ln in lraw.decode("utf-8").splitlines() if ln.strip()]
    expected_log_lines = [f"'{mod}.{t}' does not depend on any axioms" for t in expected_thms]
    for bad_ax in cfg["lean_spec"]["forbidden_axioms"]:
        for ln in log_lines:
            require_ok(bad_ax not in ln, f"AXIOM_LOG_FORBIDDEN:{bad_ax}")
    require_ok(strict_eq(log_lines, expected_log_lines), "AXIOM_LOG_MISMATCH")
    return {"axiom_lines": log_lines, "expected_count": len(expected_thms)}


def validate_lean_static(root, cfg):
    validate_lean_toolchain(root, cfg)
    validate_lakefile_toml(root, cfg)
    validate_lake_manifest(root, cfg)
    mod_info = validate_lean_module(root, cfg)
    ax_info = validate_verify_axioms_and_log(root, cfg)
    return {
        "module": mod_info["module"],
        "theorem_count": len(ax_info["axiom_lines"]),
        "expected_theorem_count": cfg["lean_spec"]["expected_theorem_count"],
        "public_theorem_count": mod_info["public_theorem_count"],
        "zero_axioms_confirmed": True,
        "axiom_audit_sha256": sha256_bytes(_read_bytes(os.path.join(root, "axiom_audit.log"))),
    }


def check_live_lean_runs(root, cfg, runner=subprocess.run):
    mod = cfg["lean_spec"]["module"]
    vmod = cfg["lean_spec"]["verify_module"]
    expected_log = _read_text(os.path.join(root, "axiom_audit.log"))
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    env = dict(os.environ)
    env["PATH"] = elan_bin + ":" + env.get("PATH", "")

    with tempfile.TemporaryDirectory() as td:
        work = os.path.join(td, "lean_work")
        os.makedirs(work, exist_ok=True)
        for fn in LEAN_SOURCE_FILES:
            src_f = os.path.join(root, fn)
            require_ok(os.path.isfile(src_f), f"LIVE_LEAN_MISSING:{fn}")
            shutil.copy2(src_f, os.path.join(work, fn))

        rcs = {}
        verify_stdout = ""
        for key, cmd in (
            ("lake_build", ["lake", "build"]),
            ("leanchecker_fresh", ["lake", "env", "leanchecker", "--fresh", mod]),
            ("verify_axioms", ["lake", "env", "lean", f"{vmod}.lean"]),
        ):
            proc = runner(cmd, cwd=work, env=env, text=True, capture_output=True)
            rcs[key] = proc.returncode
            require_ok(proc.returncode == 0, f"LIVE_LEAN_RC:{key}")
            if key == "verify_axioms":
                verify_stdout = proc.stdout

        actual_lines = [ln.strip() for ln in verify_stdout.splitlines() if ln.strip()]
        expected_lines = [ln.strip() for ln in expected_log.splitlines() if ln.strip()]
        require_ok(strict_eq(actual_lines, expected_lines), "LIVE_LEAN_LOG_DIFF")

    require_ok(not os.path.exists(os.path.join(root, ".lake")), "LIVE_LEAN_POLLUTED_DOT_LAKE")
    return {
        "lake_build_rc": rcs["lake_build"],
        "leanchecker_fresh_rc": rcs["leanchecker_fresh"],
        "verify_axioms_rc": rcs["verify_axioms"],
        "verified_theorems": len(actual_lines),
    }


# ---------------------------------------------------------------------------
# Section 3: Family 1 — hexagonmath 2611.00174v1 & 2611.00175v1 Exact Oracle
# ---------------------------------------------------------------------------

def mat_mul_int(a, b):
    rows_a = len(a)
    cols_a = len(a[0])
    cols_b = len(b[0])
    require_ok(len(b) == cols_a, "MAT_MUL_DIM")
    out = []
    for i in range(rows_a):
        row = []
        for j in range(cols_b):
            acc = 0
            for k in range(cols_a):
                acc = acc + a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_transpose(a):
    rows = len(a)
    cols = len(a[0])
    return [[a[i][j] for i in range(rows)] for j in range(cols)]


def mat_vec_int(a, v):
    return [sum(row[j] * v[j] for j in range(len(v))) for row in a]


def vec_dot_int(u, v):
    require_ok(len(u) == len(v), "VEC_DOT_DIM")
    return sum(u[i] * v[i] for i in range(len(u)))


def mat_pow_int(a, k):
    n = len(a)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for _ in range(k):
        res = mat_mul_int(a, res)
    return res


def zsqrt_mul(u, v, d):
    return (u[0] * v[0] + d * u[1] * v[1], u[0] * v[1] + u[1] * v[0])


def zsqrt_add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def zsqrt_sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def zsqrt_scale(c, u):
    return (c * u[0], c * u[1])


def zsqrt_norm(u, d):
    return u[0] * u[0] - d * u[1] * u[1]


def verify_eighth_turn(r8_mat=None, r4_expected_sign=-1):
    mat = (
        [
            [0, 0, 0, -1],
            [1, 0, 0, 0],
            [0, 1, 0, 0],
            [0, 0, 1, 0],
        ]
        if r8_mat is None
        else r8_mat
    )
    id4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    exp_r4 = [[r4_expected_sign if i == j else 0 for j in range(4)] for i in range(4)]
    r4 = mat_pow_int(mat, 4)
    r8 = mat_pow_int(mat, 8)
    gram = mat_mul_int(mat_transpose(mat), mat)
    vecs = [
        [1, -2, 3, -4],
        [5, 0, -1, 2],
        [-3, 7, 2, -6],
        [4, 4, -5, 1],
    ]
    dots_ok = all(
        vec_dot_int(mat_vec_int(mat, u), mat_vec_int(mat, v)) == vec_dot_int(u, v)
        for u in vecs
        for v in vecs
    )
    s0 = (0, 1)
    sm = (0, -1)
    r2_mat = [[s0, sm], [s0, s0]]

    def _m2_mul(x, y):
        return [
            [zsqrt_add(zsqrt_mul(x[0][0], y[0][0], 2), zsqrt_mul(x[0][1], y[1][0], 2)),
             zsqrt_add(zsqrt_mul(x[0][0], y[0][1], 2), zsqrt_mul(x[0][1], y[1][1], 2))],
            [zsqrt_add(zsqrt_mul(x[1][0], y[0][0], 2), zsqrt_mul(x[1][1], y[1][0], 2)),
             zsqrt_add(zsqrt_mul(x[1][0], y[0][1], 2), zsqrt_mul(x[1][1], y[1][1], 2))],
        ]

    m2 = _m2_mul(r2_mat, r2_mat)
    m4 = _m2_mul(m2, m2)
    m8 = _m2_mul(m4, m4)
    assert_pillar_checks("eighth_turn", {
        "r4_eq": strict_eq(r4, exp_r4),
        "r8_eq": strict_eq(r8, id4),
        "gram_eq": strict_eq(gram, id4),
        "dots_ok": dots_ok,
        "z2_r4_ok": strict_eq(m4, [[(-16, 0), (0, 0)], [(0, 0), (-16, 0)]]),
        "z2_r8_ok": strict_eq(m8, [[(256, 0), (0, 0)], [(0, 0), (256, 0)]]),
    })
    return {"r4_neg_id": True, "r8_id": True, "z2_r4_scale": -16, "z2_r8_scale": 256}


def verify_zsqrt3_hawking_page(y_h=(2, -1), expected_x_h=(7, -4)):
    x_h = zsqrt_mul(y_h, y_h, 3)
    norm_y = zsqrt_norm(y_h, 3)
    samples = [(2, -1), (7, -4), (1, 1), (-3, 2), (5, -2)]
    mult_ok = all(
        zsqrt_norm(zsqrt_mul(u, v, 3), 3) == zsqrt_norm(u, 3) * zsqrt_norm(v, 3)
        for u in samples
        for v in samples
    )
    one = (1, 0)
    three = (3, 0)
    lhs1 = zsqrt_mul(zsqrt_scale(2, x_h), zsqrt_sub(three, y_h), 3)
    om_y = zsqrt_sub(one, y_h)
    rhs1 = zsqrt_mul(om_y, zsqrt_mul(om_y, om_y, 3), 3)
    x2 = zsqrt_mul(x_h, x_h, 3)
    x3 = zsqrt_mul(x_h, x2, 3)
    zb_num = zsqrt_sub(zsqrt_add(zsqrt_scale(6, x_h), zsqrt_scale(12, x2)), zsqrt_scale(2, x3))
    zf_num = zsqrt_scale(16, zsqrt_mul(x_h, y_h, 3))
    om_x = zsqrt_sub(one, x_h)
    rhs2 = zsqrt_mul(om_x, zsqrt_mul(om_x, om_x, 3), 3)
    s3_lo = isqrt_exact(3 * ipow(10, 12))
    scale = ipow(10, 6)
    ya, yb = y_h
    if yb >= 0:
        y_lo = q_new(ya * scale + yb * s3_lo, scale)
        y_hi = q_new(ya * scale + yb * (s3_lo + 1), scale)
    else:
        y_lo = q_new(ya * scale + yb * (s3_lo + 1), scale)
        y_hi = q_new(ya * scale + yb * s3_lo, scale)
    a_terms = (
        (6, q_new(-450)),
        (7, q_new(-2184)),
        (8, q_new(-6246)),
        (9, q_new(-13632)),
        (10, q_new(-231931, 9)),
        (11, q_new(-132776, 3)),
        (12, q_new(-5104045, 72)),
    )
    qa_lo = sum(c * Fraction(ipow(y_hi.numerator, k), ipow(y_hi.denominator, k)) for k, c in a_terms)
    qa_hi = sum(c * Fraction(ipow(y_lo.numerator, k), ipow(y_lo.denominator, k)) for k, c in a_terms)
    assert_pillar_checks("zsqrt3_hawking_page", {
        "x_h_match": strict_eq(list(x_h), list(expected_x_h)),
        "norm_unit": norm_y == 1,
        "norm_mult": mult_ok,
        "single_letter": strict_eq(lhs1, rhs1),
        "zb_plus_zf": strict_eq(zsqrt_add(zb_num, zf_num), rhs2),
        "sqrt3_lo": s3_lo == 1732050,
        "physical_root_range": q_new(0) < y_lo and y_hi < q_new(1),
        "q4a_bracket": q_new(-74, 100) < qa_lo and qa_hi < q_new(-72, 100),
    })
    return {
        "y_h": list(y_h),
        "x_h": list(x_h),
        "norm_y": norm_y,
        "z_single_letter_exact": True,
        "sqrt3_scaled_1e6": s3_lo,
    }


def verify_pt13_schur(m2sq=5, kappa=3, b_tilde=-7, u1=2, u2=-1, a2=11, q4=23, c3=4, delta_c3=-5, q4_shift_num=None):
    u1_2 = u1 * u1
    u1_4 = u1_2 * u1_2
    lhs = m2sq * (m2sq * u2 * u2 + 2 * kappa * u1_2 * u2 + b_tilde * u1_4)
    rhs = (m2sq * u2 + kappa * u1_2) * (m2sq * u2 + kappa * u1_2) + (m2sq * b_tilde - kappa * kappa) * u1_4
    shift_val = (4 * delta_c3 * (2 * c3 + delta_c3)) if q4_shift_num is None else q4_shift_num
    inv_before = a2 * q4 + 4 * c3 * c3
    inv_after = (a2 * q4 - shift_val) + 4 * (c3 + delta_c3) * (c3 + delta_c3)
    assert_pillar_checks("pt13_schur", {
        "schur_identity": lhs == rhs,
        "scheme_invariance": inv_before == inv_after,
    })
    return {"schur_lhs": lhs, "scheme_invariant_scaled": inv_before}


def verify_app_g_row8(target_num=3476, target_den=1000, expected_l2=(53056, 76545), expected_u3=(25337363, 23063040)):
    l2 = q_new(0)
    for k in range(4):
        l2 = l2 + q_new(2, (2 * k + 1) * ipow(3, 2 * k + 1))
    u3 = q_new(0)
    for k in range(6):
        u3 = u3 + q_new(2, (2 * k + 1) * ipow(2, 2 * k + 1))
    u3 = u3 + q_new(2, 13 * ipow(2, 13)) * q_new(4, 3)
    i0_lb = q_new(4) + 4 * l2 - 3 * u3
    target = q_new(target_num, target_den)
    require_ok(i0_lb > target, "APP_G_ROW8_BOUND_FAIL")
    assert_pillar_checks("app_g_row8", {
        "l2_exact": l2 == q_new(expected_l2[0], expected_l2[1]),
        "u3_exact": u3 == q_new(expected_u3[0], expected_u3[1]),
    })
    return {"l2_q": q_str(l2), "u3_q": q_str(u3), "i0_lb_q": q_str(i0_lb), "target_q": q_str(target)}


def verify_hex_lattice(sign_mn=1):
    def _hnorm(m, n):
        return m * m + sign_mn * m * n + n * n

    id_ok = all(
        4 * _hnorm(m, n) == (2 * m + n) * (2 * m + n) + 3 * n * n and _hnorm(m, n) >= 0
        for m in range(-4, 5)
        for n in range(-4, 5)
    )
    pts = [(1, 0), (1, 1), (2, -1), (-2, 3), (3, 1)]
    mult_ok = all(
        _hnorm(u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] + u[1] * v[1])
        == _hnorm(u[0], u[1]) * _hnorm(v[0], v[1])
        for u in pts
        for v in pts
    )
    shells = {"1": 0, "3": 0, "4": 0, "7": 0}
    for m in range(-5, 6):
        for n in range(-5, 6):
            r2_key = str(_hnorm(m, n))
            if r2_key in shells:
                shells[r2_key] = shells[r2_key] + 1
    assert_pillar_checks("hex_lattice", {
        "norm_identity": id_ok,
        "eisenstein_mult": mult_ok,
        "shell_counts": strict_eq(shells, {"1": 6, "3": 6, "4": 6, "7": 12}),
    })
    return {"shells": shells}


def verify_cutoff_counterterm(counterterm_q=None, max_j=16):
    ct = q_new(-4, 3) if counterterm_q is None else counterterm_q
    h2 = q_new(30)
    h4 = q_new(-107, 10)
    g2 = q_new(1, 5)
    bare_o4 = h4 + q_new(4, 3) * h2
    renorm_o4 = bare_o4 + ct * h2
    kern_prod = (q_new(1) + q_new(4, 3) * g2) * (q_new(1) + ct * g2)
    s = q_new(0)
    tele_ok = True
    res_ok = True
    omit_floor_ok = True
    for j in range(1, max_j + 1):
        s = s + q_new(4, 3 * j * (j + 1))
        tele_ok = tele_ok and (s == q_new(4 * j, 3 * (j + 1)))
        res_ok = res_ok and ((s + ct) == q_new(-4, 3 * (j + 1)))
        omit_floor_ok = omit_floor_ok and (s >= q_new(2, 3))
    assert_pillar_checks("cutoff_counterterm", {
        "additive_cancel": renorm_o4 == h4,
        "mult_kernel_cancel": kern_prod == q_new(1) - q_new(16, 9) * g2 * g2,
        "telescoping": tele_ok,
        "uv_residual_o1j": res_ok,
        "omission_floor": omit_floor_ok,
    })
    return {"max_j": max_j, "counterterm_q": q_str(ct), "final_sum_q": q_str(s), "final_residual_q": q_str(s + ct)}


def verify_scope_boundary_guard(claim_tag):
    forbidden_tags = (
        "al_farisi_rainbow_4_3_isomorphic_to_coulomb",
        "virasoro_strip_direct_transfer_d8",
        "optifab_thermal_hawking_page_transfer",
    )
    require_ok(claim_tag not in forbidden_tags, f"SCOPE_FORBIDDEN_SMUGGLE:{claim_tag}")
    return {"claim_tag": claim_tag, "scope_clean": True}


def poly_add_q(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else q_new(0)) + (b[i] if i < len(b) else q_new(0)) for i in range(n)]


def poly_mul_q(a, b):
    res = [q_new(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = res[i + j] + x * y
    return res


def poly_eval_q(a, t):
    acc = q_new(0)
    for c in reversed(a):
        acc = acc * t + c
    return acc


def gegenbauer_norm_q(d, max_k):
    polys = [[q_new(1)], [q_new(0), q_new(1)]]
    for k in range(1, max_k):
        denom = q_new(k + d - 2)
        t_pk = poly_mul_q([q_new(0), q_new(1)], polys[k])
        term1 = [q_div(c * (2 * k + d - 2), denom) for c in t_pk]
        term2 = [q_div(c * (-k), denom) for c in polys[k - 1]]
        polys.append(poly_add_q(term1, term2))
    return polys


def verify_delsarte_certificates(
    e8_weights=None,
    s3_weights=None,
    claimed_e8_n=240,
    claimed_s3_n=132,
    e8_c0=462,
    e8_f1=110880,
    s3_c0=217,
    s3_f1=28800,
    s3_s_num=17,
    s3_s_den=21,
    v720_card=720,
):
    cross_ok = True
    for d in (4, 8):
        code = []
        for idx in range(d):
            code.append([1 if k == idx else 0 for k in range(d)])
            code.append([-1 if k == idx else 0 for k in range(d)])
        n_code = len(code)
        p1_sum = 0
        p2_sum = 0
        for i in range(n_code):
            cross_ok = cross_ok and (vec_dot_int(code[i], code[i]) == 1)
            for j in range(n_code):
                dot = vec_dot_int(code[i], code[j])
                if i != j:
                    cross_ok = cross_ok and (-1 <= dot and dot <= 0)
                p1_sum = p1_sum + dot
                p2_sum = p2_sum + (d * dot * dot - 1)
        cross_ok = cross_ok and (n_code == 2 * d and p1_sum >= 0 and p2_sum >= 0)

    p8 = gegenbauer_norm_q(8, 6)
    e8_w = [q_new(3, 320), q_new(3, 40), q_new(15, 64), q_new(39, 80), q_new(399, 640), q_new(9, 16), q_new(33, 128)] if e8_weights is None else e8_weights
    require_ok(len(e8_w) == 7 and e8_w[0] > 0 and all(w >= 0 for w in e8_w), "DELSARTE_E8_NEG_COEFF")
    f_e8_exp = [q_new(0)]
    for k, w in enumerate(e8_w):
        f_e8_exp = poly_add_q(f_e8_exp, [w * c for c in p8[k]])
    f_e8_fac = [q_new(1)]
    for fac in ([q_new(1), q_new(1)], [q_new(1, 2), q_new(1)], [q_new(1, 2), q_new(1)], [q_new(0), q_new(1)], [q_new(0), q_new(1)], [q_new(-1, 2), q_new(1)]):
        f_e8_fac = poly_mul_q(f_e8_fac, fac)
    e8_sign_ok = all(poly_eval_q(f_e8_exp, q_new(num, 20)) <= 0 for num in range(-20, 11))
    e8_bound_q = q_div(poly_eval_q(f_e8_exp, q_new(1)), e8_w[0])
    require_ok(q_new(claimed_e8_n) <= e8_bound_q, "DELSARTE_E8_EXCEEDS_240")

    s_v120 = q_new(s3_s_num, s3_s_den)
    s5_hi = isqrt_exact(5 * ipow(10, 12)) + 1
    p4 = gegenbauer_norm_q(4, 12)
    s3_int_c = [s3_c0, 860, 1749, 2776, 3620, 4200, 4214, 3824, 3051, 2140, 1276, 600, 273]
    s3_w = [q_new(c, 86016) for c in s3_int_c] if s3_weights is None else s3_weights
    f_s3_exp = [q_new(0)]
    for k, w in enumerate(s3_w):
        f_s3_exp = poly_add_q(f_s3_exp, [w * c for c in p4[k]])
    f_s3_fac = [q_new(1)]
    for fac in (
        [q_new(1), q_new(1)],
        [q_new(-1, 4), q_new(1, 2), q_new(1)],
        [q_new(-1, 4), q_new(1, 2), q_new(1)],
        [q_new(1, 2), q_new(1)],
        [q_new(1, 2), q_new(1)],
        [q_new(0), q_new(1)],
        [q_new(0), q_new(1)],
        [q_new(-1, 2), q_new(1)],
        [q_new(-1, 2), q_new(1)],
        [-s_v120, q_new(1)],
    ):
        f_s3_fac = poly_mul_q(f_s3_fac, fac)
    s3_sign_ok = all(poly_eval_q(f_s3_exp, q_new(num, s3_s_den)) <= 0 for num in range(-s3_s_den, s3_s_num + 1))
    s3_bound_q = q_div(poly_eval_q(f_s3_exp, q_new(1)), s3_w[0])
    s3_floor = s3_bound_q.numerator // s3_bound_q.denominator
    require_ok(claimed_s3_n <= s3_floor, "DELSARTE_S3_EXCEEDS_CEILING")
    assert_pillar_checks("delsarte_lp", {
        "cross_polytope_psd": cross_ok,
        "e8_poly_eq": strict_eq(f_e8_exp, f_e8_fac),
        "e8_sign": e8_sign_ok,
        "e8_bound_240": e8_bound_q == q_new(e8_f1, e8_c0),
        "phi_cover": q_new(1 * ipow(10, 6) + s5_hi, 4 * ipow(10, 6)) < s_v120 and (4 * s3_s_num - s3_s_den) * (4 * s3_s_num - s3_s_den) > 5 * s3_s_den * s3_s_den,
        "s3_weights_pos": len(s3_w) == 13 and s3_w[0] > 0 and all(w >= 0 for w in s3_w),
        "s3_poly_eq": strict_eq(f_s3_exp, f_s3_fac),
        "s3_sign": s3_sign_ok,
        "s3_bound_exact": s3_bound_q == q_new(s3_f1, s3_c0) and s3_floor == claimed_s3_n and s3_floor < v720_card,
    })
    return {
        "e8_bound": int(e8_bound_q.numerator // e8_bound_q.denominator),
        "s3_v120_s_q": q_str(s_v120),
        "s3_v120_bound_q": q_str(s3_bound_q),
        "s3_v120_floor": s3_floor,
        "v720_card": v720_card,
        "v720_excluded_at_17_21": s3_floor < v720_card,
    }


def legendre_prime(p):
    qr = set((x * x) % p for x in range(1, p))
    return [0 if a == 0 else (1 if a in qr else -1) for a in range(p)]


def paley_conference(p, leg):
    n = p + 1
    mat = []
    for i in range(n):
        row = []
        for j in range(n):
            if i == 0:
                row.append(0 if j == 0 else 1)
            elif j == 0:
                row.append(-1)
            else:
                row.append(leg[(i - j) % p])
        mat.append(row)
    return mat


def sylvester_hadamard(k):
    h = [[1]]
    for _ in range(k):
        n = len(h)
        nxt = [[0] * (2 * n) for _ in range(2 * n)]
        for i in range(n):
            for j in range(n):
                v = h[i][j]
                nxt[i][j] = v
                nxt[i][j + n] = v
                nxt[i + n][j] = v
                nxt[i + n][j + n] = -v
        h = nxt
    return h


def kronecker_int(a, b):
    ma, na = len(a), len(a[0])
    mb, nb = len(b), len(b[0])
    out = []
    for i in range(ma):
        for r in range(mb):
            row = []
            for j in range(na):
                aij = a[i][j]
                for c in range(nb):
                    row.append(aij * b[r][c])
            out.append(row)
    return out


def verify_gauss_paley(p7_leg_override=None, c11_flip=None, h16_flip=None, primes=(7, 11), expected_kron_width=192):
    gp_checks = {}
    p_first, p_second = primes
    for p in primes:
        leg = list(p7_leg_override) if (p == p_first and p7_leg_override is not None) else legendre_prime(p)
        bal_ok = sum(leg) == 0
        skew_ok = all(leg[(p - a) % p] == -leg[a] for a in range(p))
        mult_ok = all(leg[(a * b) % p] == leg[a] * leg[b] for a in range(p) for b in range(p))
        jac_ok = all(
            sum(leg[x] * leg[(x + h) % p] for x in range(p)) == ((p - 1) if h == 0 else -1)
            for h in range(p)
        )
        c_mat = paley_conference(p, leg)
        if p == p_second and c11_flip is not None:
            ri, cj = c11_flip
            c_mat[ri][cj] = -c_mat[ri][cj]
        n = p + 1
        ct = mat_transpose(c_mat)
        c_skew_ok = all(ct[i][j] == -c_mat[i][j] for i in range(n) for j in range(n))
        gram_c = mat_mul_int(ct, c_mat)
        exp_c = [[p if i == j else 0 for j in range(n)] for i in range(n)]
        h_mat = [[(1 if i == j else 0) + c_mat[i][j] for j in range(n)] for i in range(n)]
        gram_h = mat_mul_int(mat_transpose(h_mat), h_mat)
        exp_h = [[n if i == j else 0 for j in range(n)] for i in range(n)]
        gp_checks[f"p{p}_legendre"] = bal_ok and skew_ok and mult_ok and jac_ok
        gp_checks[f"p{p}_paley_ortho"] = c_skew_ok and strict_eq(gram_c, exp_c) and strict_eq(gram_h, exp_h)

    leg_hi = legendre_prime(p_second)
    c_hi = paley_conference(p_second, leg_hi)
    n_hi = p_second + 1
    h12 = [[(1 if i == j else 0) + c_hi[i][j] for j in range(n_hi)] for i in range(n_hi)]
    h16 = sylvester_hadamard(4)
    if h16_flip is not None:
        ri, cj = h16_flip
        h16[ri][cj] = -h16[ri][cj]
    gram_h16 = mat_mul_int(mat_transpose(h16), h16)
    exp_h16 = [[16 if i == j else 0 for j in range(16)] for i in range(16)]
    gp_checks["h16_ortho"] = strict_eq(gram_h16, exp_h16)

    k192 = kronecker_int(h12, h16)
    k192_t = mat_transpose(k192)
    kron192_ok = len(k192) == expected_kron_width and len(k192[0]) == expected_kron_width
    if kron192_ok:
        for i in range(expected_kron_width):
            ri = k192_t[i]
            for j in range(i, expected_kron_width):
                dot = sum(a * b for a, b in zip(ri, k192_t[j]))
                if dot != (expected_kron_width if i == j else 0):
                    kron192_ok = False
                    break
            if not kron192_ok:
                break
    leg_lo = legendre_prime(p_first)
    c_lo = paley_conference(p_first, leg_lo)
    n_lo = p_first + 1
    h8 = [[(1 if i == j else 0) + c_lo[i][j] for j in range(n_lo)] for i in range(n_lo)]
    h2 = sylvester_hadamard(1)
    k16 = kronecker_int(h8, h2)
    gram16 = mat_mul_int(mat_transpose(k16), k16)
    exp16 = [[16 if i == j else 0 for j in range(16)] for i in range(16)]
    gp_checks["kron_192_and_16_ortho"] = kron192_ok and strict_eq(gram16, exp16)
    assert_pillar_checks("gauss_paley", gp_checks)
    return {"p7_ortho": True, "p11_ortho": True, "h16_ortho": True, "kronecker_192_verified": True, "primes": list(primes), "kron_width": expected_kron_width}


# ---------------------------------------------------------------------------
# Section 4: Family 2 — evolving-machines-lab/echelon-lean Pure-Init Oracle
# ---------------------------------------------------------------------------

def frob_int(a, b):
    require_ok(len(a) == len(b) and len(a[0]) == len(b[0]), "FROB_DIM")
    return sum(a[i][j] * b[i][j] for i in range(len(a)) for j in range(len(a[0])))


def verify_echelon_headtail(u_mat=None, x_mat=None, p_mat=None, tau=3):
    u = [[1, 0], [0, 0], [0, 1], [0, 0]] if u_mat is None else u_mat
    x = [[2, -1, 3], [4, 5, -2], [-3, 1, 6], [1, -4, 2]] if x_mat is None else x_mat
    p = [[1, -2, 1], [0, 3, -1]] if p_mat is None else p_mat
    s, r = len(u), len(u[0])
    l = len(x[0])
    ut = mat_transpose(u)
    utu = mat_mul_int(ut, u)
    id_r = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    utx = mat_mul_int(ut, x)
    uutx = mat_mul_int(u, utx)
    t_mat = [[x[i][j] - uutx[i][j] for j in range(l)] for i in range(s)]
    utt = mat_mul_int(ut, t_mat)
    zero_rl = [[0 for _ in range(l)] for _ in range(r)]
    up = mat_mul_int(u, p)
    o_mat = [[tau * up[i][j] + t_mat[i][j] for j in range(l)] for i in range(s)]
    oto = mat_mul_int(mat_transpose(o_mat), o_mat)
    ptp = mat_mul_int(mat_transpose(p), p)
    ttt = mat_mul_int(mat_transpose(t_mat), t_mat)
    exp_gram = [[tau * tau * ptp[i][j] + ttt[i][j] for j in range(l)] for i in range(l)]
    frob_xt = frob_int(x, t_mat)
    frob_tt = frob_int(t_mat, t_mat)
    frob_xo = frob_int(x, o_mat)
    exp_align = tau * frob_int(utx, p) + frob_tt
    assert_pillar_checks("echelon_headtail", {
        "u_orthonormal": strict_eq(utu, id_r),
        "tail_perp": strict_eq(utt, zero_rl),
        "gram_split": strict_eq(oto, exp_gram),
        "frob_tail": frob_xt == frob_tt and frob_tt >= 0,
        "align": frob_xo == exp_align,
    })
    return {"frob_tt": frob_tt, "align_scaled": frob_xo}


def ns_cost_exact(s, l, k):
    return k * (4 * s * s * l + 2 * s * s * s)


def ht_cost_exact(s, l, r):
    return 6 * s * l * r + 6 * (s + l) * r * r + 20 * r * r * r + 10 * s * l


def verify_echelon_cost(s=4096, l=4096, r=16, k_target=80, ht_const=48, ns5_const=20, bench_4096_16=1000, bench_4096_16384_32=400):
    require_ok(
        is_strict_int(s) and is_strict_int(l) and is_strict_int(r) and is_strict_int(k_target)
        and 1 <= r and r <= s and s <= l,
        "ECHELON_COST_DOMAIN",
    )
    ht = ht_cost_exact(s, l, r)
    ns5 = ns_cost_exact(s, l, 5)
    ht_4k = ht_cost_exact(4096, 4096, 16)
    ns_4k = ns_cost_exact(4096, 4096, 5)
    ht_mlp = ht_cost_exact(4096, 16384, 32)
    ns_mlp = ns_cost_exact(4096, 16384, 5)
    assert_pillar_checks("echelon_cost", {
        "ht_bound": ht <= ht_const * s * l * r,
        "ns5_bound": ns5_const * s * s * l <= ns5,
        "speedup_ineq": 5 * s * ht <= 12 * r * ns5,
        "unbounded_speedup": (3 * k_target * r > s) or (k_target * ht <= ns5),
        "bench_4096_16": bench_4096_16 * ht_4k <= ns_4k,
        "bench_4096_16384_32": bench_4096_16384_32 * ht_mlp <= ns_mlp,
    })
    return {
        "speedup_4096_16_floor": ns_4k // ht_4k,
        "speedup_4096_16384_32_floor": ns_mlp // ht_mlp,
        "bench_4096_16_factor": bench_4096_16,
        "bench_4096_16384_32_factor": bench_4096_16384_32,
    }


def det3_int(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def adj3_int(m):
    return [
        [m[1][1] * m[2][2] - m[1][2] * m[2][1], -(m[0][1] * m[2][2] - m[0][2] * m[2][1]), m[0][1] * m[1][2] - m[0][2] * m[1][1]],
        [-(m[1][0] * m[2][2] - m[1][2] * m[2][0]), m[0][0] * m[2][2] - m[0][2] * m[2][0], -(m[0][0] * m[1][2] - m[0][2] * m[1][0])],
        [m[1][0] * m[2][1] - m[1][1] * m[2][0], -(m[0][0] * m[2][1] - m[0][1] * m[2][0]), m[0][0] * m[1][1] - m[0][1] * m[1][0]],
    ]


def bareiss_ops_sum(m, n, r):
    return sum(3 * (m - k) * (n - k) for k in range(r))


def verify_echelon_elimination(scale_c=3, bareiss_div_override=None, bareiss_op_const=3):
    require_ok(is_strict_int(scale_c) and scale_c != 0, "ECHELON_ZERO_SCALE_FORBIDDEN")
    a = [[2, 1, -1], [4, 5, -3], [-2, 5, -2]]
    x_true = [3, -1, 2]
    b = mat_vec_int(a, x_true)
    d_orig = det3_int(a)
    a_sw = [a[1], a[0], a[2]]
    b_sw = [b[1], b[0], b[2]]
    a_sc = [[scale_c * v for v in a[0]], list(a[1]), list(a[2])]
    b_sc = [scale_c * b[0], b[1], b[2]]
    a_add = [list(a[0]), [a[1][j] + (-2) * a[0][j] for j in range(3)], list(a[2])]
    b_add = [b[0], b[1] + (-2) * b[0], b[2]]
    b11 = a[0][0] * a[1][1] - a[1][0] * a[0][1]
    b12 = a[0][0] * a[1][2] - a[1][0] * a[0][2]
    b21 = a[0][0] * a[2][1] - a[2][0] * a[0][1]
    b22 = a[0][0] * a[2][2] - a[2][0] * a[0][2]
    div_val = a[0][0] if bareiss_div_override is None else bareiss_div_override
    require_ok(is_strict_int(div_val) and div_val != 0, "ECHELON_BAREISS_DIV_ZERO")
    cond_num = b11 * b22 - b12 * b21
    require_ok((cond_num % div_val) == 0 and (cond_num // div_val) == d_orig, "ECHELON_BAREISS_COND_MISMATCH")
    ops_ok = all(
        bareiss_ops_sum(m, n, r) <= bareiss_op_const * m * n * r
        for m in (3, 8, 16)
        for n in (3, 12, 24)
        for r in (1, 3, min(m, n))
    )
    assert_pillar_checks("echelon_elimination", {
        "det3_orig": d_orig == -6,
        "swap_sol_det": strict_eq(mat_vec_int(a_sw, x_true), b_sw) and det3_int(a_sw) == -d_orig,
        "scale_sol_det": strict_eq(mat_vec_int(a_sc, x_true), b_sc) and det3_int(a_sc) == scale_c * d_orig,
        "add_sol_det": strict_eq(mat_vec_int(a_add, x_true), b_add) and det3_int(a_add) == d_orig,
        "ops_bound": ops_ok,
    })
    return {
        "det3_exact": d_orig,
        "bareiss_stage2_num": cond_num,
        "bareiss_ops_16_24_8": bareiss_ops_sum(16, 24, 8),
        "bareiss_op_const": bareiss_op_const,
    }


def minors2x2_mat3(m):
    require_ok(
        isinstance(m, list)
        and len(m) == 3
        and all(isinstance(row, list) and len(row) == 3 and all(is_strict_int(x) for x in row) for row in m),
        "MAT3_INVALID",
    )
    minors = []
    for r1, r2 in ((0, 1), (0, 2), (1, 2)):
        for c1, c2 in ((0, 1), (0, 2), (1, 2)):
            minors.append(m[r1][c1] * m[r2][c2] - m[r1][c2] * m[r2][c1])
    return minors


def exact_rank3_int(m):
    minors = minors2x2_mat3(m)
    if det3_int(m) != 0:
        return 3
    if any(mn != 0 for mn in minors):
        return 2
    if any(x != 0 for row in m for x in row):
        return 1
    return 0


def verify_echelon_rank_deficiency(mat3=None, null_vec=None, claim_invertible=False):
    m = [[2, 4, 6], [1, 3, 5], [3, 7, 11]] if mat3 is None else mat3
    v = [1, -2, 1] if null_vec is None else null_vec
    minors = minors2x2_mat3(m)
    nonzero_minors = [mn for mn in minors if mn != 0]
    rank_w = exact_rank3_int(m)
    d = det3_int(m)
    adj = adj3_int(m)
    prod = mat_mul_int(adj, m)
    exp_prod = [[d if i == j else 0 for j in range(3)] for i in range(3)]
    mv = mat_vec_int(m, v)
    v_nonzero = any(x != 0 for x in v)
    if claim_invertible:
        require_ok(d != 0, "ECHELON_SINGULAR_CLAIMED_INVERTIBLE")
    b11 = m[0][0] * m[1][1] - m[1][0] * m[0][1]
    b12 = m[0][0] * m[1][2] - m[1][0] * m[0][2]
    b21 = m[0][0] * m[2][1] - m[2][0] * m[0][1]
    b22 = m[0][0] * m[2][2] - m[2][0] * m[0][2]
    assert_pillar_checks("echelon_rank_deficiency", {
        "adjugate_identity": strict_eq(prod, exp_prod),
        "nullspace_witness": d == 0 and v_nonzero and strict_eq(mv, [0, 0, 0]),
        "bareiss_stage2_zero": (b11 * b22 - b12 * b21) == 0,
        "nonzero_2x2_minor": len(nonzero_minors) > 0 and rank_w == 2,
    })
    return {
        "det3": d,
        "null_vec": list(v),
        "rank_witness": rank_w,
        "nonzero_2x2_minor_count": len(nonzero_minors),
        "first_nonzero_2x2_minor": nonzero_minors[0],
    }


# ---------------------------------------------------------------------------
# Section 5: Family 3 — Historical-Corpus Interposition (Al-Samaw'al & Al-Kashi)
# ---------------------------------------------------------------------------

def poly_eval_int(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def poly_add_int(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_mul_int(p, q):
    if len(p) == 0 or len(q) == 0:
        return []
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = out[i + j] + a * b
    return out


def ruffini_quot_int(p, r):
    if len(p) <= 1:
        return []
    sub = p[1:]
    q_tail = ruffini_quot_int(sub, r)
    return [poly_eval_int(sub, r)] + q_tail


def horner_eval_msb(coeffs_msb, x):
    acc = 0
    for c in coeffs_msb:
        acc = acc * x + c
    return acc


def sum_sq_exact(n):
    return sum(k * k for k in range(1, n + 1))


def upper_tri3_vec(u00, u01, u02, u11, u12, u22, v):
    return [
        u00 * v[0] + u01 * v[1] + u02 * v[2],
        u11 * v[1] + u12 * v[2],
        u22 * v[2],
    ]


def verify_heritage_samawal_kashi(quot_override=None, polish_test_q=None, polish_scale=2, pyramidal_n=10):
    p_bahir = [-3, -3, -1, 3]
    q_bahir = ruffini_quot_int(p_bahir, 2) if quot_override is None else list(quot_override)
    rem_bahir = poly_eval_int(p_bahir, 2)
    ruffini_ok = all(
        poly_eval_int(p_bahir, x) == (x - 2) * poly_eval_int(q_bahir, x) + rem_bahir
        and horner_eval_msb(list(reversed(p_bahir)), x) == poly_eval_int(p_bahir, x)
        for x in (-3, -1, 0, 2, 5)
    )
    p1 = [2, -1, 4]
    p2 = [-5, 3, 1]
    p_add = poly_add_int(p1, p2)
    p_mul = poly_mul_int(p1, p2)
    hom_ok = all(
        poly_eval_int(p_add, x) == poly_eval_int(p1, x) + poly_eval_int(p2, x)
        and poly_eval_int(p_mul, x) == poly_eval_int(p1, x) * poly_eval_int(p2, x)
        for x in (-2, 0, 3)
    )
    polish_pts = [q_new(0), q_new(1, 2), q_new(1), q_new(7, 5), q_new(2)]
    if polish_test_q is not None:
        polish_pts.append(polish_test_q)
    polish_fac_ok = True
    for pt in polish_pts:
        u = pt.numerator
        d = pt.denominator
        require_ok(0 <= u and u <= polish_scale * d, "KASHI_POLISH_DOMAIN_OUT_OF_RANGE")
        lhs = 2 * d * d * d - (3 * d * d * u - u * u * u)
        rhs = (d - u) * (d - u) * (2 * d + u)
        polish_fac_ok = polish_fac_ok and (lhs == rhs and lhs >= 0)
    z2_wit_ok = True
    for d_scale in (1, 7):
        dz = (d_scale, 0)
        uz = (0, d_scale)
        d2 = zsqrt_mul(dz, dz, 2)
        d3 = zsqrt_mul(d2, dz, 2)
        u2 = zsqrt_mul(uz, uz, 2)
        u3 = zsqrt_mul(u2, uz, 2)
        p_num = zsqrt_sub(zsqrt_scale(3, zsqrt_mul(d2, uz, 2)), u3)
        p_den = zsqrt_scale(2, d3)
        p_num_sq = zsqrt_mul(p_num, p_num, 2)
        p_den_sq = zsqrt_mul(p_den, p_den, 2)
        z2_wit_ok = (
            z2_wit_ok
            and strict_eq(u2, zsqrt_scale(2, d2))
            and strict_eq(p_num, (0, d_scale * d_scale * d_scale))
            and strict_eq(p_den, (2 * d_scale * d_scale * d_scale, 0))
            and strict_eq(zsqrt_scale(2, p_num_sq), p_den_sq)
            and p_num[1] > 0
            and 2 * p_num[1] * p_num[1] < p_den[0] * p_den[0]
        )
    s2_lo = isqrt_exact(2 * ipow(10, 12))
    p_s2 = q_new(3, 2) * q_new(s2_lo, ipow(10, 6)) - q_new(1, 2) * Fraction(ipow(s2_lo, 3), ipow(10, 18))
    pyr_ok = all(6 * sum_sq_exact(n) == n * (n + 1) * (2 * n + 1) for n in range(0, pyramidal_n + 11))
    s_n = sum_sq_exact(pyramidal_n)
    ux = upper_tri3_vec(2, -3, 5, 4, -1, 7, [3, -2, 4])
    uy = upper_tri3_vec(2, -3, 5, 4, -1, 7, [3, -2, 5])
    assert_pillar_checks("heritage_samawal_kashi", {
        "bahir_witness": strict_eq(q_bahir, [7, 5, 3]) and rem_bahir == 11,
        "ruffini_horner": ruffini_ok,
        "poly_hom": hom_ok,
        "polish_factor": polish_fac_ok,
        "polish_zsqrt2_witness": z2_wit_ok,
        "polish_sqrt2": s2_lo == 1414213 and q_new(7, 10) < p_s2 and p_s2 < q_new(71, 100),
        "pyramidal_sum": pyr_ok,
        "backsub_injective": not strict_eq(ux, uy),
    })
    return {
        "bahir_quot": q_bahir,
        "bahir_rem": rem_bahir,
        "pyramidal_n": pyramidal_n,
        "sum_sq_n": s_n,
        "polish_zsqrt2_witness_verified": True,
        "polish_sqrt2_bracket_pass": True,
    }


# ---------------------------------------------------------------------------
# Section 6: 24 R5 Must-Fail Adversarial Controls
# ---------------------------------------------------------------------------

def _must_fail(name, fn):
    try:
        fn()
    except ValueError as exc:
        return {"killed": True, "reason": str(exc)}
    raise ValueError(f"R5_SURVIVED:{name}")


EXTRA_R5_CONTROLS = (
    "r5_echelon_rank1_matrix_rejected",
    "r5_gauss_paley_h16_corrupted",
    "r5_lean_protected_theorem_tamper",
    "r5_lean_custom_interp_string_tamper",
)


def run_r5_negative_controls(cfg, root=BASE_DIR):
    expected_names = cfg["r5_control_names"]
    controls = {}

    # 1. Eighth-turn wrong R^4 = +I sign
    controls["r5_eighth_turn_wrong_r4_sign"] = _must_fail(
        "r5_eighth_turn_wrong_r4_sign",
        lambda: verify_eighth_turn(r4_expected_sign=1),
    )

    # 2. Eighth-turn non-orthogonal perturbation
    bad_r8 = [[1, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]
    controls["r5_eighth_turn_non_orthogonal_perturbation"] = _must_fail(
        "r5_eighth_turn_non_orthogonal_perturbation",
        lambda: verify_eighth_turn(r8_mat=bad_r8),
    )

    # 3. Z[sqrt(3)] inverse root y = 2 + sqrt(3) in Hagedorn equation
    controls["r5_zsqrt3_wrong_hagedorn_root"] = _must_fail(
        "r5_zsqrt3_wrong_hagedorn_root",
        lambda: verify_zsqrt3_hawking_page(y_h=(2, 1)),
    )

    # 4. PT-13 Schur scheme invariance tamper (shift c3 without compensating Q4)
    controls["r5_pt13_schur_scheme_tamper"] = _must_fail(
        "r5_pt13_schur_scheme_tamper",
        lambda: verify_pt13_schur(q4_shift_num=0),
    )

    # 5. App. G Row 8 overclaimed lower bound (3500/1000 > 3.47675)
    controls["r5_app_g_row8_overclaimed_bound"] = _must_fail(
        "r5_app_g_row8_overclaimed_bound",
        lambda: verify_app_g_row8(target_num=3500, target_den=1000),
    )

    # 6. Hexagonal A2 lattice wrong cross-term sign (m^2 - mn + n^2)
    controls["r5_hex_lattice_wrong_norm_sign"] = _must_fail(
        "r5_hex_lattice_wrong_norm_sign",
        lambda: verify_hex_lattice(sign_mn=-1),
    )

    # 7. Cutoff counterterm omitted (0 instead of -4/3) — exact 175v1 Sec. 9 bug!
    controls["r5_cutoff_omit_four_thirds_counterterm"] = _must_fail(
        "r5_cutoff_omit_four_thirds_counterterm",
        lambda: verify_cutoff_counterterm(counterterm_q=q_new(0)),
    )

    # 8. Cutoff counterterm wrong rational coefficient (-1/3 instead of -4/3)
    controls["r5_cutoff_wrong_counterterm_coeff"] = _must_fail(
        "r5_cutoff_wrong_counterterm_coeff",
        lambda: verify_cutoff_counterterm(counterterm_q=q_new(-1, 3)),
    )

    # 9. Delsarte negative Gegenbauer coefficient
    bad_e8_w = [q_new(3, 320), q_new(3, 40), q_new(-1, 64), q_new(39, 80), q_new(399, 640), q_new(9, 16), q_new(33, 128)]
    controls["r5_delsarte_negative_gegenbauer_coeff"] = _must_fail(
        "r5_delsarte_negative_gegenbauer_coeff",
        lambda: verify_delsarte_certificates(e8_weights=bad_e8_w),
    )

    # 10. Delsarte E8 kissing cardinality 241 > 240
    controls["r5_delsarte_e8_exceed_240_claim"] = _must_fail(
        "r5_delsarte_e8_exceed_240_claim",
        lambda: verify_delsarte_certificates(claimed_e8_n=241),
    )

    # 11. Delsarte S^3 V720 claimed inside V120 angle cap s=17/21 (ceiling 132)
    controls["r5_delsarte_v720_claimed_at_v120_angle"] = _must_fail(
        "r5_delsarte_v720_claimed_at_v120_angle",
        lambda: verify_delsarte_certificates(claimed_s3_n=720),
    )

    # 12. Gauss-sum corrupted Legendre symbol chi_7(3) flipped -1 -> +1
    bad_leg7 = [0, 1, 1, 1, 1, -1, -1]
    controls["r5_gauss_sum_corrupted_legendre_symbol"] = _must_fail(
        "r5_gauss_sum_corrupted_legendre_symbol",
        lambda: verify_gauss_paley(p7_leg_override=bad_leg7),
    )

    # 13. Paley p=11 conference matrix broken orthogonality (flip entry (1,2))
    controls["r5_paley_p11_broken_orthogonality"] = _must_fail(
        "r5_paley_p11_broken_orthogonality",
        lambda: verify_gauss_paley(c11_flip=(1, 2)),
    )

    # 14. Echelon HeadTail non-orthonormal U frame
    bad_u = [[1, 1], [0, 0], [0, 1], [0, 0]]
    controls["r5_echelon_non_orthonormal_u_gram_split"] = _must_fail(
        "r5_echelon_non_orthonormal_u_gram_split",
        lambda: verify_echelon_headtail(u_mat=bad_u),
    )

    # 15. Echelon cost invalid rank r > s
    controls["r5_echelon_cost_invalid_rank_exceeds_s"] = _must_fail(
        "r5_echelon_cost_invalid_rank_exceeds_s",
        lambda: verify_echelon_cost(s=16, l=32, r=17),
    )

    # 16. Echelon row scale with zero multiplier (destroys solution-set equivalence)
    controls["r5_echelon_row_scale_zero_multiplier"] = _must_fail(
        "r5_echelon_row_scale_zero_multiplier",
        lambda: verify_echelon_elimination(scale_c=0),
    )

    # 17. Echelon Bareiss condensation wrong previous-pivot divisor
    controls["r5_echelon_bareiss_wrong_pivot_divisor"] = _must_fail(
        "r5_echelon_bareiss_wrong_pivot_divisor",
        lambda: verify_echelon_elimination(bareiss_div_override=1),
    )

    # 18. Echelon rank-2 singular witness claimed invertible
    controls["r5_echelon_singular_matrix_claimed_invertible"] = _must_fail(
        "r5_echelon_singular_matrix_claimed_invertible",
        lambda: verify_echelon_rank_deficiency(claim_invertible=True),
    )

    # 19. Al-Samaw'al corrupted Ruffini synthetic quotient
    controls["r5_samawal_bad_ruffini_quotient"] = _must_fail(
        "r5_samawal_bad_ruffini_quotient",
        lambda: verify_heritage_samawal_kashi(quot_override=[7, 4, 3]),
    )

    # 20. Al-Kashi cubic polish outside [0, 2] contraction domain (x = 5/2)
    controls["r5_kashi_cubic_polish_overshoot_domain"] = _must_fail(
        "r5_kashi_cubic_polish_overshoot_domain",
        lambda: verify_heritage_samawal_kashi(polish_test_q=q_new(5, 2)),
    )

    # 21..23 Lean static audit adversarial controls in isolated tempdir
    def _r5_lean_classical():
        with tempfile.TemporaryDirectory() as td:
            for fn in ("VerifyAxioms.lean", "axiom_audit.log"):
                shutil.copy2(os.path.join(root, fn), os.path.join(td, fn))
            _write_text(
                os.path.join(td, "axiom_audit.log"),
                "'EchelonDelsarteSchur.eighth_turn_r4_neg_id_and_r8_id' depends on axioms: [Classical.choice]\n",
            )
            validate_verify_axioms_and_log(td, cfg)

    controls["r5_lean_forbidden_axiom_classical_choice"] = _must_fail(
        "r5_lean_forbidden_axiom_classical_choice",
        _r5_lean_classical,
    )

    def _r5_lean_sorry():
        with tempfile.TemporaryDirectory() as td:
            mod = cfg["lean_spec"]["module"]
            src = _read_text(os.path.join(root, f"{mod}.lean"))
            _write_text(os.path.join(td, f"{mod}.lean"), src + "\n-- inject\ntheorem fake_bad : True := by sorry\n")
            validate_lean_module(td, cfg)

    controls["r5_lean_forbidden_sorry_token"] = _must_fail(
        "r5_lean_forbidden_sorry_token",
        _r5_lean_sorry,
    )

    def _r5_lean_count():
        with tempfile.TemporaryDirectory() as td:
            mod = cfg["lean_spec"]["module"]
            src = _read_text(os.path.join(root, f"{mod}.lean"))
            tampered = src.replace("theorem samawal_pyramidal_sum_and_triangular_backsub_unique", "private theorem samawal_pyramidal_sum_and_triangular_backsub_unique", 1)
            _write_text(os.path.join(td, f"{mod}.lean"), tampered)
            validate_lean_module(td, cfg)

    controls["r5_lean_theorem_count_tamper"] = _must_fail(
        "r5_lean_theorem_count_tamper",
        _r5_lean_count,
    )

    # 24. Scope anti-smuggling: Al-Farisi rainbow n=4/3 vs 175v1 -4/3 Coulomb counterterm
    controls["r5_scope_al_farisi_numerology_smuggle"] = _must_fail(
        "r5_scope_al_farisi_numerology_smuggle",
        lambda: verify_scope_boundary_guard("al_farisi_rainbow_4_3_isomorphic_to_coulomb"),
    )

    # 25. Rank-1 matrix with valid nullspace [1, -2, 1] must fail rank=2 nonzero 2x2 minor check
    controls["r5_echelon_rank1_matrix_rejected"] = _must_fail(
        "r5_echelon_rank1_matrix_rejected",
        lambda: verify_echelon_rank_deficiency(
            mat3=[[2, 4, 6], [2, 4, 6], [2, 4, 6]],
            null_vec=[1, -2, 1],
        ),
    )

    # 26. Sylvester Hadamard H16 entry corruption caught directly
    controls["r5_gauss_paley_h16_corrupted"] = _must_fail(
        "r5_gauss_paley_h16_corrupted",
        lambda: verify_gauss_paley(h16_flip=(2, 5)),
    )

    # 27. Lean protected theorem counts as public -> caught by theorem count/set check
    def _r5_lean_protected():
        with tempfile.TemporaryDirectory() as td:
            mod = cfg["lean_spec"]["module"]
            src = _read_text(os.path.join(root, f"{mod}.lean"))
            _write_text(os.path.join(td, f"{mod}.lean"), src + "\nprotected theorem extra_pub : True := trivial\n")
            validate_lean_module(td, cfg)

    controls["r5_lean_protected_theorem_tamper"] = _must_fail(
        "r5_lean_protected_theorem_tamper",
        _r5_lean_protected,
    )

    # 28. Lean custom interpolated string ident!"..." caught
    def _r5_lean_interp():
        with tempfile.TemporaryDirectory() as td:
            mod = cfg["lean_spec"]["module"]
            src = _read_text(os.path.join(root, f"{mod}.lean"))
            _write_text(os.path.join(td, f"{mod}.lean"), src + '\ndef badStr := custom!"hello"\n')
            validate_lean_module(td, cfg)

    controls["r5_lean_custom_interp_string_tamper"] = _must_fail(
        "r5_lean_custom_interp_string_tamper",
        _r5_lean_interp,
    )

    expected_all = list(expected_names) + list(EXTRA_R5_CONTROLS)
    require_ok(
        len(set(expected_names)) == len(expected_names) and set(expected_names).isdisjoint(EXTRA_R5_CONTROLS),
        "R5_REGISTRY_OVERLAP",
    )
    require_ok(strict_eq(sorted(controls.keys()), sorted(expected_all)), "R5_REGISTRY_MISMATCH")
    killed = sum(1 for item in controls.values() if item["killed"])
    survived = len(controls) - killed
    require_ok(
        killed >= cfg["expected_r5_controls"] and killed == len(controls) and survived == 0,
        "R5_INCOMPLETE_KILLS",
    )
    return {
        "total": len(controls),
        "killed": killed,
        "survived": survived,
        "spec_expected": cfg["expected_r5_controls"],
        "controls": controls,
    }


# ---------------------------------------------------------------------------
# Section 7: Verdict Assembly, Scope Gating, Report Rendering & CLI Entry
# ---------------------------------------------------------------------------

def run_family1_hexagon(cfg):
    hs = cfg["hexagon_spec"]
    r8 = verify_eighth_turn()
    hp = verify_zsqrt3_hawking_page(
        y_h=(hs["hagedorn_y_a"], hs["hagedorn_y_b"]),
        expected_x_h=(hs["hagedorn_x_a"], hs["hagedorn_x_b"]),
    )
    pt13 = verify_pt13_schur()
    row8 = verify_app_g_row8(
        target_num=hs["app_g_row8_target_num"],
        target_den=hs["app_g_row8_target_den"],
        expected_l2=(hs["app_g_row8_l2_num"], hs["app_g_row8_l2_den"]),
        expected_u3=(hs["app_g_row8_u3_num"], hs["app_g_row8_u3_den"]),
    )
    hx = verify_hex_lattice()
    ct_q = q_new(hs["cutoff_counterterm_num"], hs["cutoff_counterterm_den"])
    cut = verify_cutoff_counterterm(counterterm_q=ct_q)
    scope_guard = verify_scope_boundary_guard("truncated_basis_symmetry_defect_abstract_analogy")
    dels = verify_delsarte_certificates(
        claimed_e8_n=hs["delsarte_e8_bound"],
        claimed_s3_n=hs["delsarte_s3_v120_floor"],
        e8_c0=hs["delsarte_e8_c0"],
        e8_f1=hs["delsarte_e8_f1"],
        s3_c0=hs["delsarte_s3_v120_c0"],
        s3_f1=hs["delsarte_s3_v120_f1"],
        s3_s_num=hs["delsarte_s3_v120_s_num"],
        s3_s_den=hs["delsarte_s3_v120_s_den"],
        v720_card=hs["delsarte_s3_v720_card"],
    )
    gp = verify_gauss_paley(
        primes=(hs["paley_p7"], hs["paley_p11"]),
        expected_kron_width=hs["paley_kronecker_width"],
    )
    checks = {
        "eighth_turn_r4_r8_ortho": r8["r4_neg_id"] and r8["r8_id"],
        "zsqrt3_hagedorn_exact": hp["z_single_letter_exact"] and hp["norm_y"] == 1 and strict_eq(hp["x_h"], [hs["hagedorn_x_a"], hs["hagedorn_x_b"]]),
        "pt13_schur_scheme_inv": pt13["scheme_invariant_scaled"] == 317,
        "app_g_row8_enclosed": row8["l2_q"] == q_str(q_new(hs["app_g_row8_l2_num"], hs["app_g_row8_l2_den"]))
        and row8["u3_q"] == q_str(q_new(hs["app_g_row8_u3_num"], hs["app_g_row8_u3_den"])),
        "hex_a2_shells_exact": strict_eq(hx["shells"], {"1": 6, "3": 6, "4": 6, "7": 12}),
        "cutoff_four_thirds_exact": cut["final_residual_q"] == "-4/51" and cut["counterterm_q"] == q_str(ct_q),
        "scope_boundary_clean": scope_guard["scope_clean"],
        "delsarte_e8_240_and_s3_132": dels["e8_bound"] == hs["delsarte_e8_bound"] and dels["s3_v120_floor"] == hs["delsarte_s3_v120_floor"],
        "gauss_paley_p7_p11_kron192": gp["p7_ortho"] and gp["p11_ortho"] and gp["h16_ortho"] and gp["kronecker_192_verified"],
    }
    assert_pillar_checks("family1_hexagon", checks)
    return {
        "checks": checks,
        "eighth_turn": r8,
        "hawking_page_zsqrt3": hp,
        "pt13_schur": pt13,
        "app_g_row8": row8,
        "hex_a2_lattice": hx,
        "cutoff_counterterm": cut,
        "delsarte_lp": dels,
        "gauss_paley": gp,
    }


def run_family2_echelon(cfg):
    es = cfg["echelon_spec"]
    ht = verify_echelon_headtail()
    cost = verify_echelon_cost(
        ht_const=es["cost_ht_const"],
        ns5_const=es["cost_ns5_const"],
        bench_4096_16=es["cost_4096_16_factor"],
        bench_4096_16384_32=es["cost_4096_16384_32_factor"],
    )
    elim = verify_echelon_elimination(bareiss_op_const=es["bareiss_op_const"])
    rank_def = verify_echelon_rank_deficiency(
        mat3=es["singular_matrix_rows"],
        null_vec=es["singular_nullspace_vec"],
    )
    checks = {
        "headtail_tail_perp_gram_align": ht["frob_tt"] > 0,
        "cost_o_slr_and_ns5_speedup": cost["speedup_4096_16_floor"] >= es["cost_4096_16_factor"]
        and cost["speedup_4096_16384_32_floor"] >= es["cost_4096_16384_32_factor"],
        "bareiss_row_ops_and_mnr_bound": elim["det3_exact"] == -6 and elim["bareiss_ops_16_24_8"] <= es["bareiss_op_const"] * 16 * 24 * 8,
        "rank_deficiency_adjugate_nullspace": rank_def["det3"] == 0 and rank_def["rank_witness"] == 2 and rank_def["nonzero_2x2_minor_count"] >= 1,
    }
    assert_pillar_checks("family2_echelon", checks)
    return {
        "checks": checks,
        "headtail": ht,
        "cost_model": cost,
        "bareiss_elimination": elim,
        "rank_deficiency": rank_def,
    }


def run_family3_heritage(cfg):
    hs = cfg["heritage_spec"]
    res = verify_heritage_samawal_kashi(
        polish_scale=hs["kashi_polish_scale"],
        pyramidal_n=hs["samawal_pyramidal_n"],
    )
    checks = {
        "samawal_poly_table_and_ruffini": strict_eq(res["bahir_quot"], [7, 5, 3]) and res["bahir_rem"] == 11,
        "kashi_horner_and_cubic_polish": res["polish_sqrt2_bracket_pass"] and res["polish_zsqrt2_witness_verified"],
        "samawal_pyramidal_sum_and_backsub": res["sum_sq_n"] == hs["samawal_pyramidal_sum_sq"],
    }
    assert_pillar_checks("family3_heritage", checks)
    return {"checks": checks, **res}


def gate_verification_scope(verdict, mode):
    require_ok(mode in ("live_lean", "static_lean"), "SCOPE_INVALID_MODE")
    scope = verdict.get("verification_scope")
    require_ok(isinstance(scope, dict), "SCOPE_MISSING")
    require_ok(scope.get("lean_verification_mode") == mode, "SCOPE_MODE_MISMATCH")
    require_ok(scope.get("lean_static_verified") is True, "SCOPE_STATIC_FLAG")
    gscope = scope.get("gate_verification_scope")
    require_ok(isinstance(gscope, dict), "SCOPE_GATE_SCOPE_MISSING")
    in_script = gscope.get("in_script_checks")
    require_ok(isinstance(in_script, dict), "SCOPE_IN_SCRIPT_MISSING")
    for req_k in (
        "spec_lock_and_schema",
        "python_ast_and_repo_hygiene",
        "lean_static_audit",
        "family1_hexagon_exact_q",
        "family2_echelon_exact_q",
        "family3_heritage_exact_q",
        "r5_negative_controls",
    ):
        require_ok(in_script.get(req_k) is True, f"SCOPE_IN_SCRIPT_FLAG:{req_k}")
    require_ok(strict_eq(gscope.get("external_cli_gates_required"), list(EXTERNAL_CLI_GATES_REQUIRED)), "SCOPE_EXTERNAL_GATES_LIST")
    require_ok(gscope.get("external_cli_gates_executed_by_script") is False, "SCOPE_EXTERNAL_EXECUTED_FLAG")

    if mode == "live_lean":
        require_ok(scope.get("leanchecker_fresh_executed") is True, "SCOPE_LEANCHECKER_FLAG")
        require_ok(scope.get("live_lean_verified_by_this_run") is True, "SCOPE_LIVE_THIS_RUN_FLAG")
        require_ok(in_script.get("lean_live_kernel_and_leanchecker") is True, "SCOPE_IN_SCRIPT_LIVE_FLAG")
        rcs = scope.get("live_lean_exit_codes")
        require_ok(isinstance(rcs, dict), "SCOPE_RCS_MISSING")
        require_ok(is_strict_int(rcs.get("lake_build")) and rcs.get("lake_build") == 0, "SCOPE_LAKE_BUILD_RC")
        require_ok(is_strict_int(rcs.get("leanchecker_fresh")) and rcs.get("leanchecker_fresh") == 0, "SCOPE_LEANCHECKER_RC")
        require_ok(is_strict_int(rcs.get("verify_axioms")) and rcs.get("verify_axioms") == 0, "SCOPE_VERIFY_AXIOMS_RC")
    else:
        require_ok(scope.get("leanchecker_fresh_executed") is False, "SCOPE_STATIC_LEANCHECKER_FLAG")
        require_ok(scope.get("live_lean_verified_by_this_run") is False, "SCOPE_STATIC_LIVE_FLAG")
        require_ok(scope.get("live_lean_exit_codes") is None, "SCOPE_STATIC_RCS_NOT_NONE")
        require_ok(in_script.get("lean_live_kernel_and_leanchecker") is False, "SCOPE_STATIC_IN_SCRIPT_LIVE_FLAG")


def compute_verdict_payload(mode="live_lean", root=BASE_DIR, live_runner=subprocess.run):
    require_ok(mode in ("live_lean", "static_lean"), "INVALID_VERIFICATION_MODE")
    cfg, spec_sha = load_locked_spec(root=root, expected_sha=SPEC_SHA256)
    ast_hygiene = scan_python_ast_hygiene(os.path.join(root, "verify_echelon_delsarte_schur.py"))
    repo_hygiene = scan_repo_hygiene(root=root)
    lean_static = validate_lean_static(root, cfg)
    live_receipts = check_live_lean_runs(root, cfg, runner=live_runner) if mode == "live_lean" else None

    fam1 = run_family1_hexagon(cfg)
    fam2 = run_family2_echelon(cfg)
    fam3 = run_family3_heritage(cfg)
    r5 = run_r5_negative_controls(cfg, root=root)

    gate_lean = (
        lean_static["theorem_count"] == cfg["lean_spec"]["expected_theorem_count"]
        and lean_static["zero_axioms_confirmed"] is True
        and mode == "live_lean"
        and live_receipts is not None
        and live_receipts["lake_build_rc"] == 0
        and live_receipts["leanchecker_fresh_rc"] == 0
        and live_receipts["verify_axioms_rc"] == 0
    )
    gate_hex = all(fam1["checks"].values())
    gate_ech = all(fam2["checks"].values())
    gate_her = (
        all(fam3["checks"].values())
        and r5["killed"] >= cfg["expected_r5_controls"]
        and r5["killed"] == r5["total"]
        and r5["survived"] == 0
        and ast_hygiene["float_consts"] == 0
        and ast_hygiene["divs"] == 0
        and ast_hygiene["pows"] == 0
        and ast_hygiene["asserts"] == 0
        and repo_hygiene["crlf_count"] == 0
        and repo_hygiene["pycache_count"] == 0
        and repo_hygiene["leak_count"] == 0
    )

    verdict_label = (
        "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS"
        if (gate_lean and gate_hex and gate_ech and gate_her)
        else "STATIC_ONLY_LIVE_LEAN_NOT_RUN"
    )
    verdict = {
        "schema": "math0.echelon_delsarte_schur_certificate.v1",
        "study": cfg["study"],
        "execution_mode": cfg["execution_mode"],
        "spec_sha256": spec_sha,
        "verdict": verdict_label,
        "gates": {
            "lean_zero_axioms_24_of_24": gate_lean,
            "hexagon_rational_qsqrt3_delsarte_paley": gate_hex,
            "echelon_headtail_cost_bareiss_exact": gate_ech,
            "heritage_ast_r5_28_parity_audit": gate_her,
        },
        "verification_scope": {
            "lean_verification_mode": mode,
            "lean_static_verified": True,
            "leanchecker_fresh_executed": (mode == "live_lean"),
            "live_lean_verified_by_this_run": (mode == "live_lean"),
            "live_lean_exit_codes": (
                {
                    "lake_build": live_receipts["lake_build_rc"],
                    "leanchecker_fresh": live_receipts["leanchecker_fresh_rc"],
                    "verify_axioms": live_receipts["verify_axioms_rc"],
                }
                if live_receipts is not None
                else None
            ),
            "gate_verification_scope": {
                "in_script_checks": {
                    "spec_lock_and_schema": True,
                    "python_ast_and_repo_hygiene": True,
                    "lean_static_audit": True,
                    "lean_live_kernel_and_leanchecker": (mode == "live_lean"),
                    "family1_hexagon_exact_q": gate_hex,
                    "family2_echelon_exact_q": gate_ech,
                    "family3_heritage_exact_q": all(fam3["checks"].values()),
                    "r5_negative_controls": (r5["survived"] == 0),
                },
                "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
                "external_cli_gates_executed_by_script": False,
            },
        },
        "lean_audit": lean_static,
        "ast_hygiene": ast_hygiene,
        "repo_hygiene": repo_hygiene,
        "family1_hexagon": fam1,
        "family2_echelon": fam2,
        "family3_heritage": fam3,
        "r5_negative_controls": r5,
    }
    validate_strict_json_tree(verdict, "verdict")
    gate_verification_scope(verdict, mode)
    return verdict


def render_report(verdict):
    scope = verdict["verification_scope"]
    mode = scope["lean_verification_mode"]
    is_live = scope["live_lean_verified_by_this_run"]
    mode_tag = "LIVE_LEAN_436_VERIFIED" if is_live else "STATIC_LEAN_ONLY_NOT_LIVE_EXECUTED"
    lean_note = "live kernel + leanchecker --fresh passed" if is_live else "static checks only; live kernel NOT executed"
    g = verdict["gates"]
    f1 = verdict["family1_hexagon"]
    f2 = verdict["family2_echelon"]
    f3 = verdict["family3_heritage"]
    r5 = verdict["r5_negative_controls"]
    hp = f1["hawking_page_zsqrt3"]
    dl = f1["delsarte_lp"]
    gp = f1["gauss_paley"]
    la = verdict["lean_audit"]
    lines = [
        "# Verification Report: Echelon Pure-Init, Delsarte LP, & Schur Certificates",
        "",
        f"- **Verdict:** `{verdict['verdict']}` (`{mode_tag}`)",
        f"- **Spec SHA-256:** `{verdict['spec_sha256']}`",
        f"- **Gates:** `lean_zero_axioms={g['lean_zero_axioms_24_of_24']}` ({lean_note}), `hexagon_delsarte={g['hexagon_rational_qsqrt3_delsarte_paley']}`, `echelon_bareiss={g['echelon_headtail_cost_bareiss_exact']}`, `heritage_r5={g['heritage_ast_r5_28_parity_audit']}`",
        f"- **Lean 4.36.0 (`{la['module']}`):** `{la['theorem_count']}/{la['expected_theorem_count']}` zero-axiom theorems, `mode={mode}`, `leanchecker_fresh_executed={scope['leanchecker_fresh_executed']}`, `live_lean_verified_by_this_run={is_live}`, `live_exit_codes={json.dumps(scope['live_lean_exit_codes'], sort_keys=True)}`",
        f"- **Family 1 (HexagonMath `174v1/175v1`):** Eighth-turn `R_8^4=-I, R_8^8=I` (`Z[sqrt(2)]` scale `-16/256`), `Z[sqrt(3)]` Hagedorn `y_H={hp['y_h']}, x_H={hp['x_h']}, z(x_H)=1`, `PT-13` Schur scheme invariance (`{f1['pt13_schur']['scheme_invariant_scaled']}`), App. G Row 8 `I(0) >= {f1['app_g_row8']['i0_lb_q']} > {f1['app_g_row8']['target_q']}` + `A_2` shells `{json.dumps(f1['hex_a2_lattice']['shells'], sort_keys=True)}`, `{f1['cutoff_counterterm']['counterterm_q']}` cutoff counterterm exact cancellation (`res={f1['cutoff_counterterm']['final_residual_q']}`) vs `>=2/3` omission obstruction, Delsarte LP (`N<=2d`, `E_8 <= {dl['e8_bound']}`, `S^3` `s={dl['s3_v120_s_q']} -> N <= {dl['s3_v120_floor']} < {dl['v720_card']}`), and `p in {gp['primes']}` Gauss-sum/Paley + `H_16` orthogonality + `{gp['kron_width']}x{gp['kron_width']}` Kronecker",
        f"- **Family 2 (Echelon Pure-Init):** Universal `HeadTail` `tail_perp`/`gram_split`/`frob_tail`/`align` (`frob_tt={f2['headtail']['frob_tt']}`), `FastMuon.Cost` `O(slr)` vs `NS-5` (`4096x4096 r=16: {f2['cost_model']['speedup_4096_16_floor']}x`, `4096x16384 r=32: {f2['cost_model']['speedup_4096_16384_32_floor']}x`), row-swap/scale/elim/Bareiss condensation (`det3={f2['bareiss_elimination']['det3_exact']}`, `<= {f2['bareiss_elimination']['bareiss_op_const']}mnr` op bound), and rank-{f2['rank_deficiency']['rank_witness']} singular witness (`det3={f2['rank_deficiency']['det3']}`, `nonzero_2x2_minors={f2['rank_deficiency']['nonzero_2x2_minor_count']}`, `v={f2['rank_deficiency']['null_vec']}`)",
        f"- **Family 3 (Al-Samaw'al & Al-Kashi):** Al-Samaw'al polynomial table homomorphism & Ruffini division (`al-Bahir` `quot={f3['bahir_quot']}, rem={f3['bahir_rem']}`), Al-Kashi Horner table & `Echelon` non-vacuous `Z[sqrt(2)]` + rational-bracket 1-step cubic polish contraction (`beta=sqrt(2) -> 1/sqrt(2) <= 1`), pyramidal sum `sumSq({f3['pyramidal_n']})={f3['sum_sq_n']}`, and `3x3` upper-triangular back-substitution uniqueness",
        f"- **R5 Negative Controls & AST Hygiene:** `{r5['killed']}/{r5['total']}` killed (`spec_expected={r5['spec_expected']}`), `0` AST float/complex/Div/Pow/Assert/AnnAssign/NamedExpr/dunder escapes, `0` CRLF, `0` leaks, `0` `__pycache__`/`.lake`",
    ]
    return "\n".join(lines) + "\n"


def verify_report(root, verdict):
    rpath = os.path.join(root, REPORT_FILENAME)
    require_ok(os.path.isfile(rpath), "REPORT_MISSING")
    rraw = _read_bytes(rpath)
    require_ok(b"\r" not in rraw, "REPORT_CRLF")
    expected = render_report(verdict)
    require_ok(rraw.decode("utf-8") == expected, "REPORT_CONTENT_MISMATCH")


def verify_written_artifacts(root, fresh_verdict, mode):
    vpath = os.path.join(root, CERTIFICATE_FILENAME)
    require_ok(os.path.isfile(vpath), "VERDICT_MISSING")
    vraw = _read_bytes(vpath)
    require_ok(b"\r" not in vraw, "VERDICT_CRLF")
    stored = loads_strict_json(vraw.decode("utf-8"))
    validate_strict_json_tree(stored, "stored_verdict")
    gate_verification_scope(stored, mode)
    require_ok(strict_eq(stored, fresh_verdict), "VERDICT_CONTENT_MISMATCH")
    verify_report(root, stored)
    return stored


def run_all_gates(mode="live_lean", check_written_artifacts=True, write_artifacts=False, root=BASE_DIR, live_runner=subprocess.run):
    verdict = compute_verdict_payload(mode=mode, root=root, live_runner=live_runner)
    if write_artifacts:
        vbytes = (json.dumps(verdict, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")
        rbytes = render_report(verdict).encode("utf-8")
        _write_bytes(os.path.join(root, CERTIFICATE_FILENAME), vbytes)
        _write_bytes(os.path.join(root, REPORT_FILENAME), rbytes)
    stored = verify_written_artifacts(root, verdict, mode=mode) if check_written_artifacts else verdict
    return {
        "status": "PASS",
        "mode": mode,
        "verdict": stored["verdict"],
        "payload_sha256": sha256_bytes(canonical_json_bytes(stored)),
        "fresh_sha256": sha256_bytes(canonical_json_bytes(verdict)),
        "spec_sha256": verdict["spec_sha256"],
        "gates": verdict["gates"],
        "lean_theorems": verdict["lean_audit"]["theorem_count"],
        "r5_killed": verdict["r5_negative_controls"]["killed"],
    }


def resolve_lean_mode(args):
    has_live = "--live-lean" in args
    has_static = "--static-lean" in args
    require_ok(not (has_live and has_static), "CLI_CONFLICTING_LEAN_MODES")
    if has_static:
        return "static_lean"
    if has_live or "--write" in args or "--check" in args:
        return "live_lean"
    return "static_lean"


# ---------------------------------------------------------------------------
# Section 8: Comprehensive Mutation-Hardened Unit Test Suite (--test)
# ---------------------------------------------------------------------------

def _set_key(d, k, v):
    d[k] = v


class TestEchelonDelsarteSchur(unittest.TestCase):
    def test_01_strict_types_pure_q_and_json_boundaries(self):
        self.assertTrue(is_strict_int(0))
        self.assertFalse(is_strict_int(True))
        self.assertFalse(strict_eq(True, 1))
        self.assertFalse(strict_eq({"a": 1}, {"a": 1, "b": 2}))
        self.assertFalse(strict_eq([1], [1, 2]))
        self.assertTrue(strict_eq([1, 2], [1, 2]))
        self.assertEqual(q_new(3, 4), Fraction(3, 4))
        with self.assertRaisesRegex(ValueError, "q_new_invalid"):
            q_new(1, 0)
        with self.assertRaisesRegex(ValueError, "q_new_invalid"):
            q_new(True, 1)
        self.assertEqual(ipow(2, 0), 1)
        self.assertEqual(ipow(2, 5), 32)
        with self.assertRaisesRegex(ValueError, "ipow_invalid"):
            ipow(2, -1)
        self.assertEqual(isqrt_exact(0), 0)
        self.assertEqual(isqrt_exact(1), 1)
        self.assertEqual(isqrt_exact(15), 3)
        self.assertEqual(isqrt_exact(16), 4)
        with self.assertRaisesRegex(ValueError, "isqrt_invalid"):
            isqrt_exact(-1)
        with self.assertRaisesRegex(ValueError, "isqrt_invalid"):
            isqrt_exact(True)
        with self.assertRaisesRegex(ValueError, "q_div_zero"):
            q_div(1, 0)
        with self.assertRaisesRegex(ValueError, "q_div_left_invalid"):
            q_div("1", 2)
        with self.assertRaisesRegex(ValueError, "q_div_right_invalid"):
            q_div(1, "2")
        self.assertEqual(q_str(Fraction(4, 2)), "2")
        self.assertEqual(q_str(Fraction(3, 4)), "3/4")
        with self.assertRaisesRegex(ValueError, "q_str_invalid"):
            q_str(2)
        self.assertEqual(parse_q(-5), Fraction(-5, 1))
        self.assertEqual(parse_q(" 3 / 4 "), Fraction(3, 4))
        with self.assertRaisesRegex(ValueError, "parse_q_type"):
            parse_q(True)
        with self.assertRaisesRegex(ValueError, "parse_q_empty"):
            parse_q(" ")
        with self.assertRaisesRegex(ValueError, "parse_q_slash"):
            parse_q("1/2/3")
        with self.assertRaisesRegex(ValueError, "parse_q_num"):
            parse_q("a/2")
        with self.assertRaisesRegex(ValueError, "parse_q_den"):
            parse_q("1/b")
        with self.assertRaisesRegex(ValueError, "parse_q_zero"):
            parse_q("1/0")
        with self.assertRaisesRegex(ValueError, "parse_q_int"):
            parse_q("abc")
        with self.assertRaisesRegex(ValueError, "PILLAR_CHECKS_FAILED"):
            assert_pillar_checks("demo", {"a": True, "b": False})
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_FLOAT_FORBIDDEN"):
            loads_strict_json('{"x": 1.5}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_CONST_FORBIDDEN"):
            loads_strict_json('{"x": NaN}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_DUPLICATE_KEY"):
            loads_strict_json('{"x": 1, "x": 2}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_FLOAT_OBJECT"):
            validate_strict_json_tree({"a": [1, json.loads("1.5")]})
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_UNSUPPORTED_TYPE"):
            validate_strict_json_tree({"f": Fraction(1, 2)})
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_NON_STR_KEY"):
            validate_strict_json_tree({1: "v"})

    def test_02_spec_ast_and_repo_hygiene(self):
        cfg, sha = load_locked_spec(root=BASE_DIR, expected_sha=SPEC_SHA256)
        self.assertEqual(sha, SPEC_SHA256)
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(ValueError, "SPEC_MISSING"):
                load_locked_spec(root=td, expected_sha=SPEC_SHA256)
            p = os.path.join(td, SPEC_FILENAME)
            _write_bytes(p, b"abc\r\ndef")
            with self.assertRaisesRegex(ValueError, "SPEC_CRLF"):
                load_locked_spec(root=td, expected_sha=SPEC_SHA256)
            _write_bytes(p, b"# bad\n")
            with self.assertRaisesRegex(ValueError, "SPEC_SHA256_MISMATCH"):
                load_locked_spec(root=td, expected_sha=SPEC_SHA256)
            bad_md = b"# no json block\n"
            _write_bytes(p, bad_md)
            with self.assertRaisesRegex(ValueError, "SPEC_JSON_BLOCK_COUNT"):
                load_locked_spec(root=td, expected_sha=sha256_bytes(bad_md))

        for mutator_fn, err_re in (
            (lambda c: _set_key(c, "study", "wrong"), "spec_mismatch:study"),
            (lambda c: _set_key(c, "gates", {}), "spec_gates_keys"),
            (lambda c: _set_key(c["gates"], "lean_zero_axioms_24_of_24", " "), "spec_gate_desc"),
            (lambda c: _set_key(c["hexagon_spec"], "delsarte_e8_bound", 239), "spec_hex_spec"),
            (lambda c: _set_key(c["hexagon_spec"], "app_g_row8_l2_num", 0), "spec_hex_spec"),
            (lambda c: _set_key(c["echelon_spec"], "cost_ht_const", 47), "spec_echelon_spec"),
            (lambda c: _set_key(c["echelon_spec"], "bareiss_op_const", 4), "spec_echelon_spec"),
            (lambda c: _set_key(c["heritage_spec"], "samawal_pyramidal_sum_sq", 384), "spec_heritage_spec"),
            (lambda c: _set_key(c["heritage_spec"], "kashi_polish_scale", 3), "spec_heritage_spec"),
            (lambda c: _set_key(c, "expected_r5_controls", 10), "spec_r5_min"),
            (lambda c: _set_key(c, "r5_control_names", ["only_one"]), "spec_r5_list"),
            (lambda c: _set_key(c, "lean_spec", "not_dict"), "spec_lean_spec_missing"),
            (lambda c: _set_key(c["lean_spec"], "toolchain", "lean4:v4.0"), "spec_toolchain"),
            (lambda c: _set_key(c["lean_spec"], "allow_packages", ["mathlib"]), "spec_allow_packages"),
            (lambda c: _set_key(c["lean_spec"], "forbidden_axioms", ["propext"]), "spec_forbidden_axioms"),
            (lambda c: _set_key(c["lean_spec"], "expected_theorem_count", 10), "spec_thm_min"),
            (lambda c: _set_key(c["lean_spec"], "theorem_names", ["only"]), "spec_thm_list"),
            (lambda c: _set_key(c["lean_spec"], "cross_bound_constants", {}), "spec_cross_bound_missing"),
            (lambda c: _set_key(c["lean_spec"]["cross_bound_constants"], "appGRow8TargetNum", 0), "spec_cross_bound_missing"),
        ):
            tcfg = loads_strict_json(json.dumps(cfg))
            mutator_fn(tcfg)
            with self.assertRaisesRegex(ValueError, err_re):
                validate_spec_config(tcfg)

        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(ValueError, "AST_PY_MISSING"):
                scan_python_ast_hygiene(os.path.join(td, "missing.py"))
            bad_py = os.path.join(td, "sample.py")
            _write_bytes(bad_py, b"x = 1\r\n")
            with self.assertRaisesRegex(ValueError, "AST_PY_CRLF"):
                scan_python_ast_hygiene(bad_py)
            for snippet, err_re in (
                ("x = 1.5\n", "AST_FLOAT_FOUND"),
                ("x = 1j\n", "AST_COMPLEX_FOUND"),
                ("x = 4 / 2\n", "AST_DIV_FOUND"),
                ("x = 2 ** 3\n", "AST_POW_FOUND"),
                ("assert True\n", "AST_ASSERT_FOUND"),
                ("x: int = 1\n", "AST_ANNASSIGN_FOUND"),
                ("if (x := 1):\n    pass\n", "AST_NAMEDEXPR_FOUND"),
                ("import math\n", "AST_BANNED_IMPORT"),
                ("from math import sqrt\n", "AST_BANNED_IMPORT"),
                ("from fractions import *\n", "AST_BANNED_IMPORT"),
                ("from . import math\n", "AST_BANNED_IMPORT"),
                ("from . import *\n", "AST_BANNED_IMPORT"),
                ("from .fractions import Fraction\n", "AST_BANNED_IMPORT"),
                ("x = float(1)\n", "AST_BANNED_CALL"),
                ("x = (1).__class__\n", "AST_BANNED_CALL"),
                ("from fractions import Fraction\nx = Fraction.from_float(1)\n", "AST_BANNED_CALL"),
                ("from fractions import Fraction\nF = Fraction\nx = F('1.5')\n", "AST_BANNED_CALL"),
                ("import fractions as fr\nx = fr.Fraction('1e-3')\n", "AST_BANNED_CALL"),
                ("from fractions import Fraction\nxs = [Fraction]\n", "AST_BANNED_CALL"),
                ("x = (lambda a: a)(1)\n", "AST_BANNED_CALL"),
                ("class C:\n    pass\nx = C.compile('a')\n", "AST_BANNED_CALL"),
                ("def f():\n    return 1\ndef f():\n    return 2\n", "AST_DUP_DEF"),
                ("if True:\n    def g():\n        pass\n    def g():\n        pass\n", "AST_DUP_DEF"),
                ("match 1:\n    case _:\n        def m():\n            pass\n        def m():\n            pass\n", "AST_DUP_DEF"),
                ("try:\n    pass\nexcept* ValueError:\n    def ts():\n        pass\n    def ts():\n        pass\n", "AST_DUP_DEF"),
            ):
                _write_text(bad_py, snippet)
                with self.assertRaisesRegex(ValueError, err_re):
                    scan_python_ast_hygiene(bad_py)

            # Positive AST check: valid isinstance(x, (float, complex)), re.compile, and benign relative import allowed
            _write_text(bad_py, "import re\nfrom . import local_helper\nP = re.compile(r'a')\nfrom fractions import Fraction\ndef ok(x):\n    return isinstance(x, (float, complex)) or isinstance(x, Fraction)\n")
            res = scan_python_ast_hygiene(bad_py)
            self.assertEqual(res["float_consts"], 0)

        with self.assertRaisesRegex(ValueError, "HOME_LEAK"):
            scan_text_for_leaks("path=" + chr(47) + "ho" + "me" + chr(47) + "alice" + chr(47) + "x", "test")

        with tempfile.TemporaryDirectory() as td:
            for fn in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            self.assertEqual(scan_repo_hygiene(td)["leak_count"], 0)
            os.makedirs(os.path.join(td, ".lake"))
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_DOT_LAKE"):
                scan_repo_hygiene(td)
            os.rmdir(os.path.join(td, ".lake"))
            os.makedirs(os.path.join(td, "__pycache__"))
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_PYCACHE"):
                scan_repo_hygiene(td)
            os.rmdir(os.path.join(td, "__pycache__"))
            bad_pyc = os.path.join(td, "junk.PYC")
            _write_bytes(bad_pyc, b"x")
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_ARTIFACT_EXT"):
                scan_repo_hygiene(td)
            os.remove(bad_pyc)
            bad_elf = os.path.join(td, "bin_obj")
            _write_bytes(bad_elf, b"\x7fELF\x00\x00")
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_ELF_BINARY"):
                scan_repo_hygiene(td)
            os.remove(bad_elf)
            bad_link = os.path.join(td, "sym_test")
            os.symlink(os.path.join(td, "lean-toolchain"), bad_link)
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_SYMLINK"):
                scan_repo_hygiene(td)
            os.remove(bad_link)
            _write_bytes(os.path.join(td, "lean-toolchain"), b"leanprover/lean4:v4.36.0\r\n")
            with self.assertRaisesRegex(ValueError, "INPUT_CRLF"):
                scan_repo_hygiene(td)
            os.remove(os.path.join(td, "lean-toolchain"))
            with self.assertRaisesRegex(ValueError, "INPUT_MISSING:lean-toolchain"):
                scan_repo_hygiene(td)

    def test_03_lean_lexer_static_and_live_mock(self):
        self.assertEqual(strip_lean_comments("a -- comment\nb /- nested /- in -/ out -/ c").strip(), "a \nb   c")
        self.assertIn('r"keep -- not comment"', strip_lean_comments('r"keep -- not comment"'))
        self.assertIn('r#"keep -- not comment"#', strip_lean_comments('r#"keep -- not comment"#'))
        self.assertIn(r"'\''", strip_lean_comments(r"let c := '\'' -- tail"))
        self.assertIn("'a'", strip_lean_comments("let c := 'a'"))
        self.assertIn(r'"a\"b"', strip_lean_comments(r'let s := "a\"b"'))
        for bad_src, err_re in (
            ("/- unclosed", "LEAN_UNCLOSED_COMMENT"),
            ('"unclosed', "LEAN_UNCLOSED_STRING"),
            ('r#"unclosed', "LEAN_UNCLOSED_RAW_STRING"),
            ("'", "LEAN_UNCLOSED_CHAR"),
            ("'\n", "LEAN_UNCLOSED_CHAR"),
            ("'\\", "LEAN_UNCLOSED_CHAR"),
            ("'\\\n", "LEAN_UNCLOSED_CHAR"),
            ("'\\\n'", "LEAN_UNCLOSED_CHAR"),
            ("'\\x\n", "LEAN_UNCLOSED_CHAR"),
            ("'ab'", "LEAN_UNCLOSED_CHAR"),
            ("''", "LEAN_UNCLOSED_CHAR"),
        ):
            with self.assertRaisesRegex(ValueError, err_re):
                strip_lean_comments(bad_src)

        cfg, _ = load_locked_spec(root=BASE_DIR, expected_sha=SPEC_SHA256)
        with tempfile.TemporaryDirectory() as td:
            for fn in LEAN_SOURCE_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            st = validate_lean_static(td, cfg)
            self.assertEqual(st["theorem_count"], 24)

            # lean-toolchain: missing, CRLF, mismatch
            tc_p = os.path.join(td, "lean-toolchain")
            os.remove(tc_p)
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_MISSING"):
                validate_lean_toolchain(td, cfg)
            _write_bytes(tc_p, b"leanprover/lean4:v4.36.0\r\n")
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_CRLF"):
                validate_lean_toolchain(td, cfg)
            _write_text(tc_p, "leanprover/lean4:v4.0.0\n")
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_MISMATCH"):
                validate_lean_toolchain(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lean-toolchain"), tc_p)

            # lakefile.toml: missing, CRLF, name, targets, require, lib, lib name, lib keys, extra key
            lf_p = os.path.join(td, "lakefile.toml")
            os.remove(lf_p)
            with self.assertRaisesRegex(ValueError, "LAKEFILE_MISSING"):
                validate_lakefile_toml(td, cfg)
            _write_bytes(lf_p, b'name = "EchelonDelsarteSchur"\r\n')
            with self.assertRaisesRegex(ValueError, "LAKEFILE_CRLF"):
                validate_lakefile_toml(td, cfg)
            for toml_txt, err_re in (
                ('name = "Bad"\ndefaultTargets = ["EchelonDelsarteSchur"]\n[[lean_lib]]\nname = "EchelonDelsarteSchur"\n', "LAKEFILE_NAME"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["Bad"]\n[[lean_lib]]\nname = "EchelonDelsarteSchur"\n', "LAKEFILE_TARGETS"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["EchelonDelsarteSchur"]\n[[require]]\nname = "mathlib"\n[[lean_lib]]\nname = "EchelonDelsarteSchur"\n', "LAKEFILE_REQUIRE_FORBIDDEN"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["EchelonDelsarteSchur"]\n', "LAKEFILE_LIB"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["EchelonDelsarteSchur"]\n[[lean_lib]]\nname = "Other"\n', "LAKEFILE_LIB"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["EchelonDelsarteSchur"]\n[[lean_lib]]\nname = "EchelonDelsarteSchur"\nroots = ["A"]\n', "LAKEFILE_LIB_KEYS"),
                ('name = "EchelonDelsarteSchur"\ndefaultTargets = ["EchelonDelsarteSchur"]\nextra = 1\n[[lean_lib]]\nname = "EchelonDelsarteSchur"\n', "LAKEFILE_EXTRA_KEY"),
            ):
                _write_text(lf_p, toml_txt)
                with self.assertRaisesRegex(ValueError, err_re):
                    validate_lakefile_toml(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lakefile.toml"), lf_p)

            # lake-manifest.json: missing, CRLF, non-dict, packages, extra key
            lm_p = os.path.join(td, "lake-manifest.json")
            os.remove(lm_p)
            with self.assertRaisesRegex(ValueError, "MANIFEST_MISSING"):
                validate_lake_manifest(td, cfg)
            _write_bytes(lm_p, b"{}\r\n")
            with self.assertRaisesRegex(ValueError, "MANIFEST_CRLF"):
                validate_lake_manifest(td, cfg)
            _write_text(lm_p, "[]\n")
            with self.assertRaisesRegex(ValueError, "MANIFEST_NOT_DICT"):
                validate_lake_manifest(td, cfg)
            _write_text(lm_p, '{"version":"1.1.0","packagesDir":".lake/packages","packages":["bad"],"name":"EchelonDelsarteSchur","lakeDir":".lake"}\n')
            with self.assertRaisesRegex(ValueError, "MANIFEST_PACKAGES_NONEMPTY"):
                validate_lake_manifest(td, cfg)
            _write_text(lm_p, '{"version":"1.1.0","packagesDir":".lake/packages","packages":[],"name":"EchelonDelsarteSchur","lakeDir":".lake","extra":1}\n')
            with self.assertRaisesRegex(ValueError, "MANIFEST_EXTRA_KEY"):
                validate_lake_manifest(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lake-manifest.json"), lm_p)

            # Lean module: missing, CRLF, import, banned token, extra pattern, dup thm, count, set mismatch, const mismatch
            mod_p = os.path.join(td, "EchelonDelsarteSchur.lean")
            orig_mod = _read_text(mod_p)
            os.remove(mod_p)
            with self.assertRaisesRegex(ValueError, "LEAN_MODULE_MISSING"):
                validate_lean_module(td, cfg)
            _write_bytes(mod_p, b"def x : Nat := 1\r\n")
            with self.assertRaisesRegex(ValueError, "LEAN_MODULE_CRLF"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, "import Init\n" + orig_mod)
            with self.assertRaisesRegex(ValueError, "LEAN_IMPORT_FORBIDDEN"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\n-- inject\ntheorem fake_s : True := by sorry\n")
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:sorry"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\n#eval 1\n")
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:hash_eval"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\nprotected theorem extra_pub : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "LEAN_UNEXPECTED_THEOREM_COUNT"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\nmeta theorem meta_bad : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:meta_decl"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\n@[reducible] theorem attr_bad : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:attr_bracket"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\ndef s := 1; theorem semi_bad : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "LEAN_NON_LINE_INITIAL_THEOREM"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + '\ndef s := custom!"{x}"\n')
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:interp_string"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + '\ndef s := custom! "hi"\n')
            with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN:interp_string"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod + "\ntheorem eighth_turn_r4_neg_id_and_r8_id : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "LEAN_DUPLICATE_THEOREM"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod.replace("theorem samawal_pyramidal_sum_and_triangular_backsub_unique", "private theorem samawal_pyramidal_sum_and_triangular_backsub_unique", 1))
            with self.assertRaisesRegex(ValueError, "LEAN_UNEXPECTED_THEOREM_COUNT"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod.replace("theorem samawal_pyramidal_sum_and_triangular_backsub_unique", "theorem renamed_thm_bad", 1))
            with self.assertRaisesRegex(ValueError, "LEAN_THEOREM_SET_MISMATCH"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod.replace("def paleyP7 : Int := 7", "def paleyP7 : Int := 13", 1))
            with self.assertRaisesRegex(ValueError, "LEAN_CONST_MISMATCH:paleyP7"):
                validate_lean_module(td, cfg)
            _write_text(mod_p, orig_mod)

            # VerifyAxioms.lean & axiom_audit.log: missing, CRLF, bad lines, forbidden axiom, mismatch
            va_p = os.path.join(td, "VerifyAxioms.lean")
            ax_p = os.path.join(td, "axiom_audit.log")
            orig_va = _read_bytes(va_p)
            orig_ax = _read_bytes(ax_p)
            os.remove(va_p)
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_MISSING"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(va_p, orig_va)
            os.remove(ax_p)
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_MISSING"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(va_p, b"import EchelonDelsarteSchur\r\n")
            _write_bytes(ax_p, orig_ax)
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_CRLF"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(va_p, orig_va)
            _write_bytes(ax_p, b"line\r\n")
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_CRLF"):
                validate_verify_axioms_and_log(td, cfg)
            _write_text(va_p, "import EchelonDelsarteSchur\n")
            _write_bytes(ax_p, orig_ax)
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_LINES"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(va_p, orig_va)
            _write_text(ax_p, "'EchelonDelsarteSchur.eighth_turn_r4_neg_id_and_r8_id' depends on axioms: [Classical.choice]\n")
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_FORBIDDEN:Classical.choice"):
                validate_verify_axioms_and_log(td, cfg)
            _write_text(ax_p, "'EchelonDelsarteSchur.eighth_turn_r4_neg_id_and_r8_id' does not depend on any axioms\n")
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_MISMATCH"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(ax_p, orig_ax)

            class _MockProc:
                def __init__(self, rc, stdout=""):
                    self.returncode = rc
                    self.stdout = stdout
                    self.stderr = ""

            exp_log = _read_text(ax_p)
            live = check_live_lean_runs(
                td,
                cfg,
                runner=lambda cmd, **kw: _MockProc(0, exp_log if "VerifyAxioms.lean" in cmd else ""),
            )
            self.assertEqual(live["verified_theorems"], 24)
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_RC:lake_build"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: _MockProc(1, ""))
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_LOG_DIFF"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: _MockProc(0, "wrong\n" if "VerifyAxioms.lean" in cmd else ""))
            os.makedirs(os.path.join(td, ".lake"))
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_POLLUTED_DOT_LAKE"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: _MockProc(0, exp_log if "VerifyAxioms.lean" in cmd else ""))
            os.rmdir(os.path.join(td, ".lake"))
            os.remove(va_p)
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_MISSING:VerifyAxioms.lean"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: _MockProc(0, exp_log))

    def test_04_oracles_and_full_r5_negative_controls(self):
        cfg, _ = load_locked_spec(root=BASE_DIR, expected_sha=SPEC_SHA256)
        f1 = run_family1_hexagon(cfg)
        f2 = run_family2_echelon(cfg)
        f3 = run_family3_heritage(cfg)
        self.assertTrue(all(f1["checks"].values()))
        self.assertTrue(all(f2["checks"].values()))
        self.assertTrue(all(f3["checks"].values()))

        # Exercise all R5 must-fail controls directly (24 core + 4 hardening = 28)
        r5 = run_r5_negative_controls(cfg, root=BASE_DIR)
        self.assertGreaterEqual(r5["killed"], 25)
        self.assertEqual(r5["killed"], 28)
        self.assertEqual(r5["survived"], 0)
        self.assertTrue(r5["controls"]["r5_echelon_rank1_matrix_rejected"]["killed"])

        # Exact boundary checks for rank, comparisons & R5 registry
        self.assertEqual(exact_rank3_int([[2, 1, -1], [4, 5, -3], [-2, 5, -2]]), 3)
        self.assertEqual(exact_rank3_int([[2, 4, 6], [1, 3, 5], [3, 7, 11]]), 2)
        self.assertEqual(exact_rank3_int([[2, 4, 6], [2, 4, 6], [2, 4, 6]]), 1)
        self.assertEqual(exact_rank3_int([[0, 0, 0], [0, 0, 0], [0, 0, 0]]), 0)
        with self.assertRaisesRegex(ValueError, "MAT3_INVALID"):
            exact_rank3_int([[1, 2]])
        with self.assertRaisesRegex(ValueError, "nonzero_2x2_minor"):
            verify_echelon_rank_deficiency(mat3=[[2, 4, 6], [2, 4, 6], [2, 4, 6]], null_vec=[1, -2, 1])
        with self.assertRaisesRegex(ValueError, "h16_ortho"):
            verify_gauss_paley(h16_flip=(2, 5))
        with self.assertRaisesRegex(ValueError, "x_h_match"):
            verify_zsqrt3_hawking_page(expected_x_h=(0, 0))
        with self.assertRaisesRegex(ValueError, "APP_G_ROW8_BOUND_FAIL"):
            verify_app_g_row8(target_num=19484529637, target_den=5604318720)
        verify_delsarte_certificates(claimed_e8_n=240, claimed_s3_n=132)
        with self.assertRaisesRegex(ValueError, "DELSARTE_E8_NEG_COEFF"):
            verify_delsarte_certificates(
                e8_weights=[q_new(3, 320), q_new(3, 40), q_new(-1, 64), q_new(39, 80), q_new(399, 640), q_new(9, 16), q_new(33, 128)]
            )
        with self.assertRaisesRegex(ValueError, "DELSARTE_E8_EXCEEDS_240"):
            verify_delsarte_certificates(claimed_e8_n=241)
        with self.assertRaisesRegex(ValueError, "DELSARTE_S3_EXCEEDS_CEILING"):
            verify_delsarte_certificates(claimed_s3_n=133)
        verify_echelon_cost(s=4, l=4, r=1, k_target=1)
        verify_echelon_cost(s=4, l=4, r=4, k_target=1)
        with self.assertRaisesRegex(ValueError, "ECHELON_COST_DOMAIN"):
            verify_echelon_cost(s=4, l=4, r=0)
        with self.assertRaisesRegex(ValueError, "ECHELON_COST_DOMAIN"):
            verify_echelon_cost(s=5, l=4, r=1)
        with self.assertRaisesRegex(ValueError, "KASHI_POLISH_DOMAIN_OUT_OF_RANGE"):
            verify_heritage_samawal_kashi(polish_test_q=q_new(-1, 2))
        with self.assertRaisesRegex(ValueError, "MAT_MUL_DIM"):
            mat_mul_int([[1, 2]], [[1]])
        with self.assertRaisesRegex(ValueError, "VEC_DOT_DIM"):
            vec_dot_int([1], [1, 2])
        with self.assertRaisesRegex(ValueError, "FROB_DIM"):
            frob_int([[1]], [[1, 2]])
        with self.assertRaisesRegex(ValueError, "ECHELON_BAREISS_DIV_ZERO"):
            verify_echelon_elimination(bareiss_div_override=0)
        with self.assertRaisesRegex(ValueError, "R5_SURVIVED"):
            _must_fail("noop", lambda: None)
        bad_cfg1 = loads_strict_json(json.dumps(cfg))
        bad_cfg1["r5_control_names"] = ["wrong"]
        with self.assertRaisesRegex(ValueError, "R5_REGISTRY_MISMATCH"):
            run_r5_negative_controls(bad_cfg1, root=BASE_DIR)
        bad_cfg_ov = loads_strict_json(json.dumps(cfg))
        bad_cfg_ov["r5_control_names"] = list(cfg["r5_control_names"][:-1]) + ["r5_echelon_rank1_matrix_rejected"]
        with self.assertRaisesRegex(ValueError, "R5_REGISTRY_OVERLAP"):
            run_r5_negative_controls(bad_cfg_ov, root=BASE_DIR)
        bad_cfg2 = loads_strict_json(json.dumps(cfg))
        bad_cfg2["expected_r5_controls"] = 99
        with self.assertRaisesRegex(ValueError, "R5_INCOMPLETE_KILLS"):
            run_r5_negative_controls(bad_cfg2, root=BASE_DIR)
        with self.assertRaisesRegex(ValueError, "INVALID_VERIFICATION_MODE"):
            compute_verdict_payload(mode="invalid_mode", root=BASE_DIR)
        self.assertEqual(poly_mul_int([], [1, 2]), [])
        self.assertEqual(ruffini_quot_int([5], 2), [])

    def test_05_verdict_scope_report_and_cli_modes(self):
        self.assertEqual(resolve_lean_mode(["--static-lean"]), "static_lean")
        self.assertEqual(resolve_lean_mode(["--live-lean"]), "live_lean")
        self.assertEqual(resolve_lean_mode(["--check"]), "live_lean")
        self.assertEqual(resolve_lean_mode(["--write"]), "live_lean")
        self.assertEqual(resolve_lean_mode([]), "static_lean")
        with self.assertRaisesRegex(ValueError, "CLI_CONFLICTING_LEAN_MODES"):
            resolve_lean_mode(["--live-lean", "--static-lean"])

        with tempfile.TemporaryDirectory() as td:
            for fn in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            out_s = run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=True, root=td)
            self.assertEqual(out_s["status"], "PASS")
            self.assertEqual(out_s["verdict"], "STATIC_ONLY_LIVE_LEAN_NOT_RUN")
            ver_p = os.path.join(td, CERTIFICATE_FILENAME)
            ver_obj = loads_strict_json(_read_text(ver_p))

            class _MockLive:
                def __init__(self, rc, stdout=""):
                    self.returncode = rc
                    self.stdout = stdout
                    self.stderr = ""

            exp_ax_log = _read_text(os.path.join(td, "axiom_audit.log"))
            live_ver = compute_verdict_payload(
                mode="live_lean",
                root=td,
                live_runner=lambda cmd, **kw: _MockLive(0, exp_ax_log if "VerifyAxioms.lean" in cmd else ""),
            )
            gate_verification_scope(live_ver, "live_lean")
            self.assertEqual(live_ver["verdict"], "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS")
            self.assertIn("LIVE_LEAN_436_VERIFIED", render_report(live_ver))
            self.assertIn("STATIC_LEAN_ONLY_NOT_LIVE_EXECUTED", render_report(ver_obj))

            with self.assertRaisesRegex(ValueError, "SCOPE_INVALID_MODE"):
                gate_verification_scope(ver_obj, "bad_mode")
            for mode_lbl, base_v, mutator_fn, err_re in (
                ("static_lean", ver_obj, lambda d: d.pop("verification_scope"), "SCOPE_MISSING"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"], "lean_verification_mode", "live_lean"), "SCOPE_MODE_MISMATCH"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"], "lean_static_verified", False), "SCOPE_STATIC_FLAG"),
                ("static_lean", ver_obj, lambda d: d["verification_scope"].pop("gate_verification_scope"), "SCOPE_GATE_SCOPE_MISSING"),
                ("static_lean", ver_obj, lambda d: d["verification_scope"]["gate_verification_scope"].pop("in_script_checks"), "SCOPE_IN_SCRIPT_MISSING"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"]["gate_verification_scope"]["in_script_checks"], "r5_negative_controls", False), "SCOPE_IN_SCRIPT_FLAG:r5_negative_controls"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"]["gate_verification_scope"], "external_cli_gates_required", []), "SCOPE_EXTERNAL_GATES_LIST"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"]["gate_verification_scope"], "external_cli_gates_executed_by_script", True), "SCOPE_EXTERNAL_EXECUTED_FLAG"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"], "leanchecker_fresh_executed", True), "SCOPE_STATIC_LEANCHECKER_FLAG"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"], "live_lean_verified_by_this_run", True), "SCOPE_STATIC_LIVE_FLAG"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"], "live_lean_exit_codes", {"lake_build": 0}), "SCOPE_STATIC_RCS_NOT_NONE"),
                ("static_lean", ver_obj, lambda d: _set_key(d["verification_scope"]["gate_verification_scope"]["in_script_checks"], "lean_live_kernel_and_leanchecker", True), "SCOPE_STATIC_IN_SCRIPT_LIVE_FLAG"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"], "leanchecker_fresh_executed", False), "SCOPE_LEANCHECKER_FLAG"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"], "live_lean_verified_by_this_run", False), "SCOPE_LIVE_THIS_RUN_FLAG"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"]["gate_verification_scope"]["in_script_checks"], "lean_live_kernel_and_leanchecker", False), "SCOPE_IN_SCRIPT_LIVE_FLAG"),
                ("live_lean", live_ver, lambda d: d["verification_scope"].pop("live_lean_exit_codes"), "SCOPE_RCS_MISSING"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"]["live_lean_exit_codes"], "lake_build", 1), "SCOPE_LAKE_BUILD_RC"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"]["live_lean_exit_codes"], "leanchecker_fresh", 1), "SCOPE_LEANCHECKER_RC"),
                ("live_lean", live_ver, lambda d: _set_key(d["verification_scope"]["live_lean_exit_codes"], "verify_axioms", 1), "SCOPE_VERIFY_AXIOMS_RC"),
            ):
                tamper = loads_strict_json(json.dumps(base_v))
                mutator_fn(tamper)
                with self.assertRaisesRegex(ValueError, err_re):
                    gate_verification_scope(tamper, mode_lbl)

            rep_p = os.path.join(td, REPORT_FILENAME)
            rep_orig = _read_bytes(rep_p)
            _write_text(rep_p, "bad\n")
            with self.assertRaisesRegex(ValueError, "REPORT_CONTENT_MISMATCH"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(rep_p, b"a\r\n")
            with self.assertRaisesRegex(ValueError, "REPORT_CRLF"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            os.remove(rep_p)
            with self.assertRaisesRegex(ValueError, "REPORT_MISSING"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(rep_p, rep_orig)

            _write_text(ver_p, json.dumps({**ver_obj, "verdict": "BAD"}))
            with self.assertRaisesRegex(ValueError, "VERDICT_CONTENT_MISMATCH"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(ver_p, b"{}\r\n")
            with self.assertRaisesRegex(ValueError, "VERDICT_CRLF"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            os.remove(ver_p)
            with self.assertRaisesRegex(ValueError, "VERDICT_MISSING"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    allowed = {"--test", "--write", "--check", "--live-lean", "--static-lean", "--json"}
    unknown = [a for a in args if a not in allowed]
    require_ok(not unknown, f"CLI_UNKNOWN_ARGS:{unknown}")
    if "--test" in args:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestEchelonDelsarteSchur)
        res = unittest.TextTestRunner(verbosity=2).run(suite)
        return 0 if res.wasSuccessful() else 1

    write_mode = "--write" in args
    check_mode = "--check" in args
    lean_mode = resolve_lean_mode(args)

    out = run_all_gates(
        mode=lean_mode,
        check_written_artifacts=check_mode or write_mode,
        write_artifacts=write_mode,
        root=BASE_DIR,
    )
    print(json.dumps(out, sort_keys=True, separators=(",", ":"), allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
