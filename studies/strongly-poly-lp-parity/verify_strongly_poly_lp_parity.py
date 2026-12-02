"""Strongly-Polynomial LP & Constructive Rational Parity Games Exact Pure-Q & Pure-Init Lean 4.36.0 Verifier.

Strictly CPU-only, pure stdlib, zero floats, zero AST Div/Pow/Assert, zero leaks.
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
SPEC_FILENAME = "strongly_poly_lp_parity_spec.md"
SPEC_SHA256 = "a35f51d0169e35a9b8ef5e7e93fe10a04aa010385ba2d845b8c06fad139091b9"
CERT_FILENAME = "strongly_poly_lp_parity_certificate.json"
REPORT_FILENAME = "REPORT.md"

LEAN_SOURCE_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "StronglyPolyLPAndParity.lean",
    "VerifyAxioms.lean",
    "axiom_audit.log",
)

STATIC_INPUT_FILES = (
    SPEC_FILENAME,
    "verify_strongly_poly_lp_parity.py",
    *LEAN_SOURCE_FILES,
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
)

BANNED_LEAN_EXTRA_PATTERNS = (
    ("decide_native", re.compile(r"\bdecide\s*\+\s*native\b")),
    ("hash_eval", re.compile(r"(?m)^\s*#eval\b")),
    ("hash_print", re.compile(r"(?m)^\s*#print\b")),
    ("interp_string", re.compile(r'(?<![A-Za-z0-9_\'])[smv]!"')),
)

HOME_LEAK_PATTERNS = (
    re.compile(chr(47) + "ho" + "me" + chr(47) + r"[A-Za-z0-9._-]+"),
    re.compile(chr(47) + "Us" + "ers" + chr(47) + r"[A-Za-z0-9._-]+"),
)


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


def qpow(q, exp):
    require_ok(isinstance(q, Fraction), "qpow_not_fraction")
    return Fraction(ipow(q.numerator, exp), ipow(q.denominator, exp))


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
        require_ok(re.fullmatch(r"-?[0-9]+", n_s) is not None, "parse_q_num")
        require_ok(re.fullmatch(r"-?[0-9]+", d_s) is not None, "parse_q_den")
        den = int(d_s)
        require_ok(den != 0, "parse_q_zero")
        return Fraction(int(n_s), den)
    require_ok(re.fullmatch(r"-?[0-9]+", s) is not None, "parse_q_int")
    return Fraction(int(s), 1)


def rat_bits(q):
    return abs(q.numerator).bit_length() + q.denominator.bit_length()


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
        ("schema", "math0.spec.strongly_poly_lp_parity.v1"),
        ("study", "strongly-poly-lp-parity"),
        ("oracle_class", "exact"),
        ("execution_mode", "cpu_only_pure_q_and_pure_init_lean436"),
    )
    for key, exp in required_top:
        require_ok(cfg.get(key) == exp, f"spec_mismatch:{key}")
    vg_cfg = cfg.get("verification_gates")
    expected_vg_keys = (
        "g1_lean_zero_axioms_20_of_20",
        "g2_strongly_poly_lp_farkas_and_quarantine",
        "g3_parity_games_rational_oracle_and_crossover",
        "g4_pure_q_ast_r5_parity_audit",
    )
    require_ok(isinstance(vg_cfg, dict) and strict_eq(sorted(vg_cfg.keys()), sorted(expected_vg_keys)), "spec_verification_gates_keys")
    for vg_k in expected_vg_keys:
        require_ok(isinstance(vg_cfg.get(vg_k), str) and len(vg_cfg.get(vg_k).strip()) > 0, f"spec_verification_gate_desc:{vg_k}")
    lp_spec = cfg.get("lp_farkas_spec")
    require_ok(isinstance(lp_spec, dict), "prereg_lp_spec_missing")
    gal_exp = lp_spec.get("galactic_degree_exponent")
    gal_d = lp_spec.get("galactic_d_values")
    gal_deg = lp_spec.get("galactic_expected_degrees")
    require_ok(is_strict_int(gal_exp) and gal_exp == 6, "prereg_galactic_exponent")
    require_ok(isinstance(gal_d, list) and len(gal_d) >= 1 and all(is_strict_int(d) and d >= 1 for d in gal_d), "prereg_galactic_d")
    require_ok(isinstance(gal_deg, list) and strict_eq(gal_deg, [ipow(d + 1, gal_exp) for d in gal_d]), "prereg_galactic_degree_mismatch")
    exp_r5 = cfg.get("expected_r5_controls")
    r5_list = cfg.get("r5_controls")
    require_ok(is_strict_int(exp_r5) and exp_r5 >= 15, "prereg_r5_min")
    require_ok(isinstance(r5_list, list) and len(r5_list) == exp_r5 and len(set(r5_list)) == exp_r5, "prereg_r5_list")
    lean_spec = cfg.get("lean_spec")
    require_ok(isinstance(lean_spec, dict), "prereg_lean_spec_missing")
    require_ok(lean_spec.get("toolchain") == "leanprover/lean4:v4.36.0", "prereg_toolchain")
    require_ok(strict_eq(lean_spec.get("allow_packages"), []), "prereg_allow_packages")
    forb_ax = lean_spec.get("forbidden_axioms")
    require_ok(
        isinstance(forb_ax, list)
        and all(isinstance(ax, str) for ax in forb_ax)
        and all(req_ax in forb_ax for req_ax in ("Classical.choice", "propext", "Quot.sound", "sorryAx")),
        "prereg_forbidden_axioms",
    )
    thms = lean_spec.get("theorem_names")
    exp_thm = lean_spec.get("expected_theorem_count")
    require_ok(is_strict_int(exp_thm) and exp_thm >= 16, "prereg_thm_min")
    require_ok(isinstance(thms, list) and len(thms) == exp_thm and len(set(thms)) == exp_thm, "prereg_thm_list")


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
    if isinstance(parent, (ast.Assign, ast.AnnAssign, ast.NamedExpr)) and parent.value is node:
        return True
    return _is_isinstance_type_arg(node, parent, grandparent)


def scan_python_ast_hygiene(py_path):
    require_ok(os.path.isfile(py_path), "AST_PY_MISSING")
    raw_bytes = _read_bytes(py_path)
    require_ok(b"\r" not in raw_bytes, "AST_PY_CRLF")
    tree = ast.parse(raw_bytes.decode("utf-8"), filename=py_path)
    counts = {"float_consts": 0, "complex_consts": 0, "divs": 0, "pows": 0, "asserts": 0}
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
        elif isinstance(node, ast.ImportFrom) and node.module:
            mod_top = node.module.split(".")[0]
            if mod_top in BANNED_PYTHON_MODULES:
                banned_imports.append(node.module)
            for alias in node.names:
                if alias.name == "*":
                    banned_imports.append(f"{node.module}.*")
                elif node.module == "fractions" and alias.name == "Fraction":
                    fraction_aliases.add(alias.asname or alias.name)

    changed = True
    while changed:
        changed = False
        for node in ast.walk(tree):
            rhs = None
            targets = ()
            if isinstance(node, ast.Assign):
                rhs = node.value
                targets = tuple(node.targets)
            elif isinstance(node, ast.AnnAssign):
                rhs = node.value
                targets = (node.target,)
            elif isinstance(node, ast.NamedExpr):
                rhs = node.value
                targets = (node.target,)
            if rhs is None:
                continue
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
            for tgt in targets:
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
            if (
                node.attr in (BANNED_PYTHON_CALL_NAMES - {"compile"})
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
    require_ok(len(banned_imports) == 0, "AST_BANNED_IMPORT")
    require_ok(len(banned_calls) == 0, "AST_BANNED_CALL")
    return {**counts, "banned_imports": banned_imports, "banned_calls": banned_calls}


def scan_text_for_leaks(text, label):
    for pat in HOME_LEAK_PATTERNS:
        require_ok(pat.search(text) is None, f"HOME_LEAK:{label}")


def scan_repo_hygiene(root=BASE_DIR):
    require_ok(not os.path.exists(os.path.join(root, ".lake")), "FORBIDDEN_DOT_LAKE")
    pycache_hits = []
    pyc_hits = []
    for dirpath, dirnames, filenames in os.walk(root):
        for d in dirnames:
            if d == "__pycache__":
                pycache_hits.append(os.path.join(dirpath, d))
        for fn in sorted(filenames):
            if fn.endswith((".pyc", ".pyo")):
                pyc_hits.append(fn)
    require_ok(len(pycache_hits) == 0, "FORBIDDEN_PYCACHE")
    require_ok(len(pyc_hits) == 0, "FORBIDDEN_PYC")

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
# Section 2: Stateful Lean 4.36.0 Static + Live Verification (G1)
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
                if hashes >= 1 and j < n and src[j] == '"':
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


def parse_lean_int_or_list_defs(stripped):
    defs = {}
    for m in re.finditer(r"(?m)^def\s+([A-Za-z0-9_]+)\s*:\s*(Nat|List Nat)\s*:=\s*([^\n]+)", stripped):
        name, ty, rhs = m.group(1), m.group(2), m.group(3).strip()
        if ty == "Nat" and re.fullmatch(r"[0-9]+", rhs):
            defs[name] = int(rhs)
        elif ty == "List Nat" and rhs.startswith("[") and rhs.endswith("]"):
            inner = rhs[1:-1].strip()
            parts = [] if inner == "" else [p.strip() for p in inner.split(",")]
            if all(re.fullmatch(r"[0-9]+", p) for p in parts):
                defs[name] = [int(p) for p in parts]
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

    pub_thms = [
        m.group(2)
        for m in re.finditer(r"(?m)^\s*(private\s+|protected\s+)?theorem\s+([A-Za-z0-9_]+)\b", stripped)
        if m.group(1) is None
    ]
    expected_thms = cfg["lean_spec"]["theorem_names"]
    require_ok(len(pub_thms) == len(set(pub_thms)), "LEAN_DUPLICATE_THEOREM")
    require_ok(len(pub_thms) == cfg["lean_spec"]["expected_theorem_count"], "LEAN_UNEXPECTED_THEOREM_COUNT")
    require_ok(strict_eq(sorted(pub_thms), sorted(expected_thms)), "LEAN_THEOREM_SET_MISMATCH")

    defs = parse_lean_int_or_list_defs(stripped)
    lp_spec = cfg["lp_farkas_spec"]
    po_spec = cfg["parity_oracle_spec"]
    br_spec = cfg["bridge_spec"]
    expected_defs = {
        "discountDenomFactor": po_spec["discount_denom_factor"],
        "bigRCoeff": po_spec["bigR_coeff"],
        "bigRBaseFactor": po_spec["bigR_base_factor"],
        "coupledGameN": po_spec["coupled_game_n"],
        "coupledGameD": po_spec["coupled_game_d"],
        "coupledGameOwners": po_spec["coupled_game_owners"],
        "coupledGamePriorities": po_spec["coupled_game_priorities"],
        "crossoverN": po_spec["crossover_n"],
        "crossoverDBelow64": po_spec["crossover_d_below_64"],
        "crossoverDWord64": po_spec["crossover_d_word64"],
        "galacticExponent": lp_spec["galactic_degree_exponent"],
        "galacticDValues": lp_spec["galactic_d_values"],
        "galacticExpectedDegrees": lp_spec["galactic_expected_degrees"],
        "cochainFarkasM": br_spec["cochain_farkas_m"],
        "cochainFarkasN": br_spec["cochain_farkas_n"],
        "cochainFarkasRankA": br_spec["cochain_farkas_rank_a"],
    }
    for lname, exp_val in expected_defs.items():
        require_ok(strict_eq(defs.get(lname), exp_val), f"LEAN_CONST_MISMATCH:{lname}")
    return {"module": mod, "public_theorem_count": len(pub_thms), "verified_theorem_names": expected_thms, "cross_bound_constants": defs}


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
        "public_theorem_count": mod_info["public_theorem_count"],
        "zero_axioms_confirmed": True,
        "axiom_audit_sha256": sha256_bytes(_read_bytes(os.path.join(root, "axiom_audit.log"))),
    }


def check_live_lean_runs(root, cfg, runner=subprocess.run):
    mod = cfg["lean_spec"]["module"]
    vmod = cfg["lean_spec"]["verify_module"]
    expected_log = _read_text(os.path.join(root, "axiom_audit.log"))
    env = dict(os.environ)
    elan_bin = os.path.join(os.path.expanduser("~"), ".elan", "bin")
    if os.path.isdir(elan_bin):
        env["PATH"] = env.get("PATH", "") + os.pathsep + elan_bin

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
# Section 3: Pure-Q Linear Algebra & Pillar 1 (Strongly-Poly LP + Farkas)
# ---------------------------------------------------------------------------

def dot_q(u, v):
    require_ok(len(u) == len(v), "DOT_Q_LEN")
    acc = Fraction(0, 1)
    for x, y in zip(u, v):
        acc = acc + x * y
    return acc


def mat_vec_q(A, x):
    return [dot_q(row, x) for row in A]


def mat_t_vec_q(A, y):
    require_ok(len(A) > 0, "MTV_EMPTY")
    require_ok(len(A) == len(y), "MTV_LEN")
    ncols = len(A[0])
    out = [Fraction(0, 1) for _ in range(ncols)]
    for row, yr in zip(A, y):
        require_ok(len(row) == ncols, "MTV_RAGGED")
        if yr != 0:
            for c, val in enumerate(row):
                out[c] = out[c] + yr * val
    return out


def rref_q(A):
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    M = [[Fraction(v) for v in row] for row in A]
    pivots = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for rr in range(r, m):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for j in range(c, n):
            M[r][j] = q_div(M[r][j], pv)
        for rr in range(m):
            if rr != r and M[rr][c] != 0:
                fac = M[rr][c]
                for j in range(c, n):
                    M[rr][j] = M[rr][j] - fac * M[r][j]
        pivots.append(c)
        r = r + 1
    return M, pivots


def nullspace_q(M):
    m = len(M)
    n = len(M[0]) if m > 0 else 0
    R, pivs = rref_q(M)
    piv_set = set(pivs)
    basis = []
    for fc in range(n):
        if fc not in piv_set:
            vec = [Fraction(0, 1) for _ in range(n)]
            vec[fc] = Fraction(1, 1)
            for ri, pc in enumerate(pivs):
                vec[pc] = -R[ri][fc]
            basis.append(vec)
    return basis, len(pivs)


def solve_square_linear_q(mat, rhs):
    n = len(mat)
    require_ok(n > 0 and len(rhs) == n, "SQ_DIM")
    aug = [list(mat[i]) + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require_ok(piv is not None, "SQ_SINGULAR")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] = q_div(aug[col][j], pv)
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] = aug[r][j] - fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def verify_scaling_invariance_independent(A, b, c, dp_row, dm_row, dp_col, dm_col, A_scaled, b_scaled, c_scaled, x_orig=None, y_farkas=None):
    m = len(A)
    n = len(A[0])
    require_ok(len(b) == m and len(c) == n, "SC_LP_DIM")
    require_ok(len(dp_row) == m and len(dm_row) == m, "SC_ROW_LEN")
    require_ok(len(dp_col) == n and len(dm_col) == n, "SC_COL_LEN")

    for i in range(m):
        require_ok(dp_row[i] > 0 and dm_row[i] > 0, "SC_ROW_NONPOS")
        require_ok(dp_row[i] * dm_row[i] == Fraction(1, 1), "SC_ROW_PROD")
    for j in range(n):
        require_ok(dp_col[j] > 0 and dm_col[j] > 0, "SC_COL_NONPOS")
        require_ok(dp_col[j] * dm_col[j] == Fraction(1, 1), "SC_COL_PROD")

    for i in range(m):
        require_ok(b_scaled[i] == dp_row[i] * b[i], "SC_B_MISMATCH")
        for j in range(n):
            require_ok(A_scaled[i][j] == dp_row[i] * A[i][j] * dm_col[j], "SC_A_MISMATCH")
    for j in range(n):
        require_ok(c_scaled[j] == dm_col[j] * c[j], "SC_C_MISMATCH")

    if x_orig is not None:
        require_ok(len(x_orig) == n, "SC_X_LEN")
        x_sc = [dp_col[j] * x_orig[j] for j in range(n)]
        Ax = mat_vec_q(A, x_orig)
        Asxs = mat_vec_q(A_scaled, x_sc)
        for i in range(m):
            require_ok(Ax[i] <= b[i] and Asxs[i] <= b_scaled[i], "SC_AX_LE_B")
        for j in range(n):
            require_ok(x_orig[j] >= 0 and x_sc[j] >= 0, "SC_X_NEG")
        return dot_q(c, x_orig), dot_q(c_scaled, x_sc)

    if y_farkas is not None:
        require_ok(len(y_farkas) == m, "SC_Y_LEN")
        y_sc = [dm_row[i] * y_farkas[i] for i in range(m)]
        for i in range(m):
            require_ok(y_farkas[i] >= 0 and y_sc[i] >= 0, "SC_Y_NEG")
        for va, vs in zip(mat_t_vec_q(A, y_farkas), mat_t_vec_q(A_scaled, y_sc)):
            require_ok(va == 0 and vs == 0, "SC_ATY_NONZERO")
        require_ok(dot_q(y_farkas, b) < 0 and dot_q(y_sc, b_scaled) < 0, "SC_BY_NONNEG")
    return None


def verify_farkas_certificate_q(A, b, y, max_support=None, x_candidate=None):
    m = len(A)
    require_ok(m > 0 and len(b) == m and len(y) == m, "FK_LEN")
    for yi in y:
        require_ok(yi >= 0, "FK_NEG_Y")
    for col_val in mat_t_vec_q(A, y):
        require_ok(col_val == 0, "FK_NONZERO_ATY")
    if x_candidate is not None:
        Ax = mat_vec_q(A, x_candidate)
        all_le = all(Ax[i] <= b[i] for i in range(m))
        require_ok(not all_le, "FK_FEASIBLE_PRIMAL")
    by = dot_q(y, b)
    require_ok(by < 0, "FK_NONNEG_BY")
    supp = sum(1 for yi in y if yi != 0)
    if max_support is not None:
        require_ok(supp <= max_support, "FK_SUPPORT_EXCEEDED")
    return {"support": supp, "b_dot_y": by}


def prune_farkas_caratheodory(A, b, y_dense):
    m = len(A)
    n = len(A[0])
    verify_farkas_certificate_q(A, b, y_dense)
    _, rank_a = nullspace_q(A)
    y = [Fraction(v) for v in y_dense]
    steps = []
    while sum(1 for v in y if v != 0) > rank_a + 1:
        supp = [i for i, v in enumerate(y) if v > 0]
        M_sub = [[A[i][j] for i in supp] for j in range(n)] + [[b[i] for i in supp]]
        ns, _ = nullspace_q(M_sub)
        z_sub = ns[0]
        if not any(v > 0 for v in z_sub):
            z_sub = [-v for v in z_sub]
        z = [Fraction(0, 1) for _ in range(m)]
        for k_s, orig_i in enumerate(supp):
            z[orig_i] = z_sub[k_s]
        theta = min(q_div(y[i], z[i]) for i in range(m) if z[i] > 0)
        y_next = [y[i] - theta * z[i] for i in range(m)]
        verify_farkas_certificate_q(A, b, y_next)
        steps.append({"theta": q_str(theta), "supp_before": len(supp), "supp_after": sum(1 for v in y_next if v != 0)})
        y = y_next
    final_check = verify_farkas_certificate_q(A, b, y, max_support=rank_a + 1)
    return {"y_pruned": y, "rank_a": rank_a, "steps": steps, "final_support": final_check["support"]}


def verify_lp_pillar_outputs(cfg, pillar1):
    dims = cfg["lp_farkas_spec"]["ill_conditioned_dims"]
    sc_rows = pillar1["scaling_compression"]
    fk_rows = pillar1["sparse_farkas_pruning"]
    require_ok(len(sc_rows) == len(dims), "LP_SCALING_ROWS")
    for row in sc_rows:
        require_ok(is_strict_int(row["scaled_max_rat_bits"]) and is_strict_int(row["raw_max_rat_bits"]), "LP_BITS_TYPE")
        require_ok(row["scaled_max_rat_bits"] < row["raw_max_rat_bits"], "LP_BITS_NOT_COMPRESSED")
        require_ok(row["recovered_eq_direct"] is True, "LP_SCALED_RECOVERY")
    require_ok(len(fk_rows) == len(dims), "LP_FARKAS_ROWS")
    for row in fk_rows:
        require_ok(is_strict_int(row["pivot_steps"]) and row["pivot_steps"] >= 1, "LP_PIVOT_STEPS")
        require_ok(is_strict_int(row["pruned_support"]) and is_strict_int(row["rank_a"]) and row["pruned_support"] <= row["rank_a"] + 1, "LP_PRUNED_SUPPORT")
    q_tab = pillar1["barrier_quarantine"]["table"]
    exp_d = cfg["lp_farkas_spec"]["galactic_d_values"]
    exp_deg = cfg["lp_farkas_spec"]["galactic_expected_degrees"]
    require_ok(len(q_tab) == len(exp_d), "LP_QUARANTINE_LEN")
    for row, d_v, dg in zip(q_tab, exp_d, exp_deg):
        require_ok(strict_eq(row["d"], d_v) and strict_eq(row["D_degree"], dg) and row["enable_nanoda"] is False, "LP_QUARANTINE_ROW")


def build_and_verify_ill_cond_lp_pillar(cfg):
    dims = cfg["lp_farkas_spec"]["ill_conditioned_dims"]
    scaling_rows = []
    farkas_rows = []

    for d in dims:
        row_scales = [Fraction(ipow(2, 6 * (i + 1)), 3 if (i % 2 == 1) else 5) for i in range(d)]
        col_scales = [Fraction(7 if (j % 2 == 1) else 3, ipow(2, 4 * (j + 1))) for j in range(d)]
        A = [[Fraction(0, 1) for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                core = Fraction(2, 1) if i == j else (Fraction(1, 3) if j == i + 1 else Fraction(0, 1))
                A[i][j] = q_div(row_scales[i] * core, col_scales[j])
        x_true = [col_scales[j] * Fraction(j + 1, 2) for j in range(d)]
        b = mat_vec_q(A, x_true)
        c = [q_div(Fraction(j + 1, 1), col_scales[j]) for j in range(d)]

        x_direct = solve_square_linear_q(A, b)
        dp_row = [q_div(Fraction(1, 1), rs) for rs in row_scales]
        dm_row = [Fraction(rs) for rs in row_scales]
        dp_col = [q_div(Fraction(1, 1), cs) for cs in col_scales]
        dm_col = [Fraction(cs) for cs in col_scales]

        A_sc = [[dp_row[i] * A[i][j] * dm_col[j] for j in range(d)] for i in range(d)]
        b_sc = [dp_row[i] * b[i] for i in range(d)]
        c_sc = [dm_col[j] * c[j] for j in range(d)]
        verify_scaling_invariance_independent(A, b, c, dp_row, dm_row, dp_col, dm_col, A_sc, b_sc, c_sc, x_orig=x_direct)

        x_sc_solve = solve_square_linear_q(A_sc, b_sc)
        x_rec = [dm_col[j] * x_sc_solve[j] for j in range(d)]

        raw_bits = max([rat_bits(v) for row in A for v in row] + [rat_bits(v) for v in b] + [rat_bits(v) for v in c])
        sc_bits = max([rat_bits(v) for row in A_sc for v in row] + [rat_bits(v) for v in b_sc] + [rat_bits(v) for v in c_sc])
        scaling_rows.append({
            "d": d,
            "raw_max_rat_bits": raw_bits,
            "scaled_max_rat_bits": sc_bits,
            "obj_q": q_str(dot_q(c, x_rec)),
            "scaling_identity_ok": True,
            "recovered_eq_direct": strict_eq(x_rec, x_direct),
        })

        A_inf = [[Fraction(0, 1) for _ in range(d)] for _ in range(d + 4)]
        for i in range(d):
            A_inf[i][i] = Fraction(1, 1)
        A_inf[d] = [Fraction(-1, 1) for _ in range(d)]
        A_inf[d + 1] = [Fraction(-2, 1) if j % 2 == 0 else Fraction(-1, 1) for j in range(d)]
        A_inf[d + 2] = [Fraction(-1, 1) if j % 2 == 0 else Fraction(-2, 1) for j in range(d)]
        A_inf[d + 3] = [Fraction(-1, 2) for _ in range(d)]
        b_inf = [Fraction(1, 1) for _ in range(d)] + [Fraction(-(d + 2), 1), Fraction(-(2 * d + 2), 1), Fraction(-(2 * d + 2), 1), Fraction(-(d + 2), 2)]
        y_dense = [Fraction(5, 1) for _ in range(d)] + [Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(2, 1)]
        pruned = prune_farkas_caratheodory(A_inf, b_inf, y_dense)
        farkas_rows.append({
            "d": d,
            "m": d + 4,
            "rank_a": pruned["rank_a"],
            "dense_support": d + 4,
            "pruned_support": pruned["final_support"],
            "pivot_steps": len(pruned["steps"]),
            "b_dot_y": q_str(dot_q(pruned["y_pruned"], b_inf)),
        })

    exp_d_list = cfg["lp_farkas_spec"]["galactic_d_values"]
    exp_deg = cfg["lp_farkas_spec"]["galactic_degree_exponent"]
    quarantine_table = []
    for d_val in exp_d_list:
        deg = ipow(d_val + 1, exp_deg)
        quarantine_table.append({
            "d": d_val,
            "D_exponent": exp_deg,
            "D_degree": deg,
            "M_exponent": deg + 1,
            "enable_nanoda": False,
            "status": "QUARANTINED_EXPLODED_RATIONAL_RAM_ONLY",
        })

    pillar1 = {
        "scaling_compression": scaling_rows,
        "sparse_farkas_pruning": farkas_rows,
        "barrier_quarantine": {"enable_nanoda": False, "memory_model": "pure_rational_ram_only", "table": quarantine_table},
    }
    verify_lp_pillar_outputs(cfg, pillar1)
    return pillar1


# ---------------------------------------------------------------------------
# Section 4: Pillar 2 — Pure-Q ParityGamesInPtime Oracle & Universal Trees
# ---------------------------------------------------------------------------

def parity_t_q(n):
    require_ok(is_strict_int(n) and n >= 1, "PG_N_LT_1")
    return q_div(1, 8 * n)


def parity_s_q(n, q):
    require_ok(is_strict_int(q) and q >= 0, "PG_Q_NEG")
    return qpow(parity_t_q(n), q + 1)


def big_R_int(n, d):
    require_ok(is_strict_int(n) and n >= 1 and is_strict_int(d) and d >= 1, "PG_BIGR_ARGS")
    return 4 * ipow(8 * n, d)


def edge_bellman_q(s_i, r_i, u):
    return s_i * r_i + (Fraction(1, 1) - s_i) * u


def point_q(R_int, p_a, p_j):
    return Fraction(1, 2) + q_div(p_j - p_a, R_int)


def step_q(s_i, r_i, u, v):
    return u < edge_bellman_q(s_i, r_i, v)


def answer_oracle_q(owner, s_i, r_i, u, nbr_vals):
    require_ok(owner in (0, 1) and len(nbr_vals) > 0, "PG_ORACLE_ARGS")
    if owner == 1:
        return all(step_q(s_i, r_i, u, v) for v in nbr_vals)
    return any(step_q(s_i, r_i, u, v) for v in nbr_vals)


def verify_parity_discount(t, s_val):
    require_ok(t > 0 and t <= Fraction(1, 8), "PG_DISCOUNT_T")
    require_ok(s_val > 0 and s_val <= Fraction(1, 8), "PG_DISCOUNT_S")


def verify_pm_edge_strict(is_odd_prio, pm_u, pm_w):
    if is_odd_prio:
        require_ok(pm_u > pm_w, "PG_PM_ODD_DECREASE")
    else:
        require_ok(pm_u >= pm_w, "PG_PM_EVEN_MONOTONE")


def solve_parity_game_exact_q(n, owners, prios, adj):
    require_ok(len(owners) == n and len(prios) == n and len(adj) == n, "PG_SOLVE_DIM")
    t = parity_t_q(n)
    s = [qpow(t, prios[i] + 1) for i in range(n)]
    r = [Fraction(1, 1) if (prios[i] % 2 == 0) else Fraction(0, 1) for i in range(n)]
    sig = [adj[i][0] for i in range(n)]
    for it in range(1, 65):
        mat = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
        rhs = [s[i] * r[i] for i in range(n)]
        for i in range(n):
            mat[i][i] = mat[i][i] + Fraction(1, 1)
            mat[i][sig[i]] = mat[i][sig[i]] - (Fraction(1, 1) - s[i])
        v = solve_square_linear_q(mat, rhs)
        changed = False
        for i in range(n):
            best = max(adj[i], key=lambda w: v[w]) if owners[i] == 0 else min(adj[i], key=lambda w: v[w])
            if v[best] != v[sig[i]]:
                sig[i] = best
                changed = True
        if not changed:
            return {"v": v, "sig": sig, "iterations": it, "t": t, "s": s, "r": r}
    raise ValueError("PG_DID_NOT_CONVERGE")


def compute_jurdzinski_pm(nodes, owners_sub, prios_sub, adj_sub, max_odd_prio):
    odd_ps = sorted([p for p in range(1, max_odd_prio + 1, 2)])
    node_set = set(nodes)
    if len(odd_ps) == 0:
        return {u: () for u in nodes}, []
    bounds = {p: sum(1 for u in nodes if prios_sub[u] == p) for p in odd_ps}
    pm = {u: tuple(0 for _ in odd_ps) for u in nodes}
    changed = True
    while changed:
        changed = False
        for u in nodes:
            u_p = prios_sub[u]
            cand_list = []
            for w in adj_sub[u]:
                require_ok(w in node_set, "PG_ESCAPE_COMPONENT")
                prefix = []
                for idx_p, p in enumerate(odd_ps):
                    if p < u_p:
                        prefix.append(pm[w][idx_p])
                    elif p == u_p:
                        prefix.append(pm[w][idx_p] + 1)
                    else:
                        prefix.append(0)
                cand_list.append(tuple(prefix))
            req = max(cand_list) if owners_sub[u] == 1 else min(cand_list)
            for idx_p, p in enumerate(odd_ps):
                require_ok(req[idx_p] <= bounds[p], "PG_PM_OVERFLOW")
            if req > pm[u]:
                pm[u] = req
                changed = True
    return pm, odd_ps


def verify_bellman_sign_oracle(owner, s_i, r_i, u_val, nbr_vals, delta):
    require_ok(answer_oracle_q(owner, s_i, r_i, u_val, nbr_vals) is False, "PG_ORACLE_FALSE_AT_V")
    require_ok(answer_oracle_q(owner, s_i, r_i, u_val - delta, nbr_vals) is True, "PG_ORACLE_TRUE_BELOW_V")


def verify_parity_certificate_independent(n, owners, prios, adj, v, sig, t_override=None, s_override=None):
    require_ok(
        is_strict_int(n) and n >= 1
        and len(owners) == n and len(prios) == n and len(adj) == n and len(v) == n and len(sig) == n,
        "PG_CERT_LEN",
    )
    for o in owners:
        require_ok(is_strict_int(o) and o in (0, 1), "PG_INVALID_OWNER")
    for p in prios:
        require_ok(is_strict_int(p) and p >= 0, "PG_INVALID_PRIO")
    for nbrs in adj:
        require_ok(isinstance(nbrs, list) and len(nbrs) > 0 and all(is_strict_int(w) and 0 <= w < n for w in nbrs), "PG_INVALID_ADJ")
    t = parity_t_q(n) if t_override is None else t_override
    qtr = Fraction(1, 4)
    three_qtr = Fraction(3, 4)
    R = big_R_int(n, max(prios) + 1)

    for i in range(n):
        require_ok(sig[i] in adj[i], "PG_INVALID_EDGE")
        s_i = parity_s_q(n, prios[i]) if s_override is None else s_override[i]
        verify_parity_discount(t, s_i)
        r_i = Fraction(1, 1) if (prios[i] % 2 == 0) else Fraction(0, 1)
        nbr_vals = [v[w] for w in adj[i]]
        target = max(nbr_vals) if owners[i] == 0 else min(nbr_vals)
        require_ok(v[sig[i]] == target, "PG_SUBOPTIMAL_SIG")
        require_ok(v[i] >= three_qtr or v[i] <= qtr, "PG_MIDDLE_BAND")
        require_ok(v[i] == edge_bellman_q(s_i, r_i, target), "PG_BELLMAN_MISMATCH")
        verify_bellman_sign_oracle(owners[i], s_i, r_i, v[i], nbr_vals, q_div(Fraction(1, 1), 8 * R))

    w_even = [i for i in range(n) if v[i] >= three_qtr]
    w_odd = [i for i in range(n) if v[i] <= qtr]

    pm_even = {}
    if w_even:
        adj_even = {u: ([sig[u]] if owners[u] == 0 else [w for w in adj[u]]) for u in w_even}
        pm_even, odd_ps_e = compute_jurdzinski_pm(
            w_even, {u: owners[u] for u in w_even}, {u: prios[u] for u in w_even}, adj_even, max(prios[u] for u in w_even),
        )
        for u in w_even:
            k_pref = sum(1 for p in odd_ps_e if p <= prios[u])
            for w in adj_even[u]:
                verify_pm_edge_strict(prios[u] % 2 == 1, pm_even[u][:k_pref], pm_even[w][:k_pref])

    pm_odd = {}
    if w_odd:
        adj_odd = {u: ([sig[u]] if owners[u] == 1 else [w for w in adj[u]]) for u in w_odd}
        flipped_prios = {u: prios[u] + 1 for u in w_odd}
        pm_odd, odd_ps_o = compute_jurdzinski_pm(
            w_odd, {u: 1 - owners[u] for u in w_odd}, flipped_prios, adj_odd, max(flipped_prios.values()),
        )
        for u in w_odd:
            k_pref = sum(1 for p in odd_ps_o if p <= flipped_prios[u])
            for w in adj_odd[u]:
                verify_pm_edge_strict(flipped_prios[u] % 2 == 1, pm_odd[u][:k_pref], pm_odd[w][:k_pref])

    return {"w_even": w_even, "w_odd": w_odd, "pm_even": pm_even, "pm_odd": pm_odd, "R": R}


def verify_parity_pillar_outputs(cfg, pillar2):
    po_spec = cfg["parity_oracle_spec"]
    c6 = pillar2["coupled_6v"]
    expected_v6_strs = ("5308416/5419007", "5308415/5419007", "5310719/5419007", "2303/112895", "2304/112895", "2303/112895")
    require_ok(strict_eq(tuple(c6["v_exact"]), expected_v6_strs), "PG_COUPLED_V_EXACT")
    require_ok(strict_eq(c6["w_even"], [0, 1, 2]) and strict_eq(c6["w_odd"], [3, 4, 5]), "PG_COUPLED_PART")
    for row in pillar2["ladder_suite"]:
        require_ok(strict_eq(row["middle_band_count"], 0), "PG_LADDER_MIDDLE")
        require_ok(is_strict_int(row["w_even_count"]) and is_strict_int(row["w_odd_count"]) and is_strict_int(row["N"]), "PG_LADDER_TYPE")
        require_ok(row["w_even_count"] + row["w_odd_count"] == row["N"], "PG_LADDER_SUM")
    d_lo = po_spec["crossover_d_below_64"]
    d_hi = po_spec["crossover_d_word64"]
    for row in pillar2["universal_tree_crossover"]["table"]:
        if row["d"] <= d_lo:
            require_ok(not row["exceeds_64bit_word"], "PG_CROSS_LO")
        if row["d"] >= d_hi:
            require_ok(row["exceeds_64bit_word"], "PG_CROSS_HI")


def build_parity_oracle_pillar(cfg):
    po_spec = cfg["parity_oracle_spec"]
    owners6 = list(po_spec["coupled_game_owners"])
    prios6 = list(po_spec["coupled_game_priorities"])
    adj6 = [[1, 3], [0, 2], [1, 4], [0, 4], [3, 5], [4, 2]]
    sol6 = solve_parity_game_exact_q(6, owners6, prios6, adj6)
    cert6 = verify_parity_certificate_independent(6, owners6, prios6, adj6, sol6["v"], sol6["sig"])

    qtr = Fraction(1, 4)
    three_qtr = Fraction(3, 4)
    ladder_results = []
    for n in (2, 4, 8, 12, po_spec["ladder_max_n"]):
        half = n // 2
        owners = [i % 2 for i in range(n)]
        prios = [0 if (i < half and i % 2 == 0) else (2 if i < half else (1 if i % 2 == 1 else 3)) for i in range(n)]
        adj = [
            [(i + 1) % half, half + (i % half)] if i < half else [half + ((i - half + 1) % (n - half)), (i - half) % half]
            for i in range(n)
        ]
        sol = solve_parity_game_exact_q(n, owners, prios, adj)
        cert = verify_parity_certificate_independent(n, owners, prios, adj, sol["v"], sol["sig"])
        mid_cnt = sum(1 for x in sol["v"] if qtr < x < three_qtr)
        ladder_results.append({
            "N": n,
            "iterations": sol["iterations"],
            "w_even_count": len(cert["w_even"]),
            "w_odd_count": len(cert["w_odd"]),
            "middle_band_count": mid_cnt,
            "max_v_rat_bits": max(rat_bits(x) for x in sol["v"]),
            "bigR_bits": cert["R"].bit_length(),
        })

    n_cross = po_spec["crossover_n"]
    d_lo = po_spec["crossover_d_below_64"]
    d_hi = po_spec["crossover_d_word64"]
    word64 = ipow(2, 64)
    crossover_table = []
    for d in (2, 4, 6, d_lo, d_hi):
        R_val = big_R_int(n_cross, d)
        jl_leaf_bound = ipow(n_cross, (d // 2).bit_length() + 1)
        crossover_table.append({
            "N": n_cross,
            "d": d,
            "bigR_bit_length": R_val.bit_length(),
            "exceeds_64bit_word": (R_val >= word64),
            "pierreohl_tree_leaf_scale_bits": jl_leaf_bound.bit_length(),
        })

    pillar2 = {
        "coupled_6v": {
            "v_exact": [q_str(x) for x in sol6["v"]],
            "sig_exact": sol6["sig"],
            "w_even": cert6["w_even"],
            "w_odd": cert6["w_odd"],
            "iterations": sol6["iterations"],
        },
        "ladder_suite": ladder_results,
        "universal_tree_crossover": {
            "N": n_cross,
            "d_below_64": d_lo,
            "d_word64_wall": d_hi,
            "bigR_16_10_bits": big_R_int(n_cross, d_hi).bit_length(),
            "table": crossover_table,
        },
    }
    verify_parity_pillar_outputs(cfg, pillar2)
    return pillar2


# ---------------------------------------------------------------------------
# Section 5: Pillar 3 — Cross-Pollination Bridge (quotient-lp-bounds 1-cochain)
# ---------------------------------------------------------------------------

def exact_shortest_paths_q(n, goals, edges):
    require_ok(is_strict_int(n) and n >= 1, "SP_N_INVALID")
    for g in goals:
        require_ok(is_strict_int(g) and 0 <= g < n, "SP_GOAL_INVALID")
    for u, v, w in edges:
        require_ok(is_strict_int(u) and is_strict_int(v) and 0 <= u < n and 0 <= v < n, "SP_EDGE_INVALID")
    dist = [None for _ in range(n)]
    for g in goals:
        dist[g] = Fraction(0, 1)
    for _ in range(n - 1):
        changed = False
        for u, v, w in edges:
            if dist[v] is not None:
                cand = dist[v] + w
                if dist[u] is None or cand < dist[u]:
                    dist[u] = cand
                    changed = True
        if not changed:
            break
    for u, v, w in edges:
        if dist[v] is not None:
            cand = dist[v] + w
            if dist[u] is None or cand < dist[u]:
                raise ValueError("SP_NEGATIVE_CYCLE")
    return dist


def verify_cochain_peeling_step(edges, pi, h_q):
    out_edges = []
    for u, v, w in edges:
        c_red = w + h_q[pi[v]] - h_q[pi[u]]
        require_ok(c_red >= 0, "BR_NEGATIVE_REDUCED_COST")
        out_edges.append((u, v, c_red))
    return out_edges


def verify_conic_nullspace_q(A, b, z):
    require_ok(all(val == 0 for val in mat_t_vec_q(A, z)) and dot_q(z, b) == 0, "BR_8X5_NULL")


def verify_bridge_pillar_outputs(cfg, pillar3):
    br_spec = cfg["bridge_spec"]
    c32 = pillar3["coupled_32_state_peeling"]
    require_ok(strict_eq(c32["states"], br_spec["coupled_2agent_states"]), "BR_STATES")
    require_ok(strict_eq(c32["sum_H"], str(br_spec["coupled_2agent_sum_h"])), "BR_SUM_H")
    require_ok(strict_eq(c32["sum_H"], c32["sum_d_exact"]) and c32["exact_pointwise_match"] is True, "BR_ZERO_GAP")
    c8 = pillar3["cochain_8x5_farkas"]
    require_ok(strict_eq(c8["m"], br_spec["cochain_farkas_m"]) and strict_eq(c8["n"], br_spec["cochain_farkas_n"]), "BR_8X5_DIMS")
    require_ok(
        strict_eq(c8["rank_a"], br_spec["cochain_farkas_rank_a"])
        and strict_eq(c8["final_support"], 2)
        and c8["final_support"] <= c8["rank_a"] + 1,
        "BR_8X5_SUPP",
    )
    trace = c8["pivot_trace"]
    require_ok(isinstance(trace, list) and len(trace) >= 1, "BR_8X5_TRACE_EMPTY")
    require_ok(strict_eq(trace[0]["supp_before"], c8["dense_support"]), "BR_8X5_TRACE_START")
    for idx_t in range(len(trace) - 1):
        require_ok(strict_eq(trace[idx_t]["supp_after"], trace[idx_t + 1]["supp_before"]), "BR_8X5_TRACE_CHAIN")
    require_ok(strict_eq(trace[-1]["supp_after"], c8["final_support"]), "BR_8X5_TRACE_END")
    y_p = [parse_q(s) for s in c8["y_pruned"]]
    require_ok(strict_eq(sum(1 for val in y_p if val != 0), c8["final_support"]), "BR_8X5_Y_SUPP")
    require_ok(pillar3["parity_to_cochain_roundtrip_nonneg"] is True, "BR_ROUNDTRIP")


def build_cross_pollination_bridge_pillar(cfg):
    br_spec = cfg["bridge_spec"]
    states = [(x, y, m) for x in range(4) for y in range(4) for m in (0, 1)]
    n_st = len(states)
    idx = {st: i for i, st in enumerate(states)}
    goals = [idx[(0, 0, 0)]]
    edges = []
    for x, y, m in states:
        u = idx[(x, y, m)]
        edges.append((u, idx[(x, y, 1 - m)], Fraction(1, 1)))
        if m == 0:
            if x > 0:
                edges.append((u, idx[(x - 1, y, 0)], Fraction(1, 1)))
            if x < 3:
                edges.append((u, idx[(x + 1, y, 0)], Fraction(1, 1)))
            if x > 0 and y > 0:
                edges.append((u, idx[(x - 1, y - 1, 0)], Fraction(2, 1)))
        else:
            if y > 0:
                edges.append((u, idx[(x, y - 1, 1)], Fraction(1, 1)))
            if y < 3:
                edges.append((u, idx[(x, y + 1, 1)], Fraction(1, 1)))

    pi_x = [2 * x + m for (x, y, m) in states]
    pi_y = [2 * y + m for (x, y, m) in states]
    pi_imb = [2 * (1 if y > x else 0) + m for (x, y, m) in states]
    cur_edges = list(edges)
    H_total = [Fraction(0, 1) for _ in range(n_st)]
    peel_layers = []

    for q_name, pi in (("pi_x", pi_x), ("pi_y", pi_y), ("pi_imbalance", pi_imb)):
        qn = max(pi) + 1
        qgoals = sorted({pi[g] for g in goals})
        min_w = {}
        for u, v, w in cur_edges:
            qu, qv = pi[u], pi[v]
            if qu != qv and ((qu, qv) not in min_w or w < min_w[(qu, qv)]):
                min_w[(qu, qv)] = w
        qedges = [(qu, qv, w) for (qu, qv), w in sorted(min_w.items())]
        h_q = exact_shortest_paths_q(qn, qgoals, qedges)
        cur_edges = verify_cochain_peeling_step(cur_edges, pi, h_q)
        for s in range(n_st):
            H_total[s] = H_total[s] + h_q[pi[s]]
        peel_layers.append({"quotient": q_name, "quotient_states": qn, "layer_sum_h": q_str(sum(h_q, Fraction(0, 1)))})

    d_exact = exact_shortest_paths_q(n_st, goals, edges)
    sum_H = sum(H_total, Fraction(0, 1))
    sum_exact = sum((d for d in d_exact if d is not None), Fraction(0, 1))

    A8 = [
        [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(-1, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1)],
        [Fraction(1, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1), Fraction(-1, 1)],
    ]
    b8 = [Fraction(v, 1) for v in (1, 1, -3, 1, 1, 0, 1, 1)]
    y8 = [Fraction(v, 1) for v in (2, 1, 3, 1, 1, 1, 0, 0)]
    pruned8 = prune_farkas_caratheodory(A8, b8, y8)

    z1 = [Fraction(v, 1) for v in (0, 1, 0, 0, -1, -1, 0, 0)]
    z2 = [Fraction(v, 1) for v in (2, 0, 1, -1, 2, 2, 0, 0)]
    for z_null in (z1, z2):
        verify_conic_nullspace_q(A8, b8, z_null)
    t1 = min(q_div(yi, zi) for yi, zi in zip(y8, z1) if zi > 0 and yi > 0)
    y1_lean = [yi - t1 * zi for yi, zi in zip(y8, z1)]
    chk1 = verify_farkas_certificate_q(A8, b8, y1_lean)
    t2 = min(q_div(yi, zi) for yi, zi in zip(y1_lean, z2) if zi > 0 and yi > 0)
    y2_lean = [yi - t2 * zi for yi, zi in zip(y1_lean, z2)]
    chk2 = verify_farkas_certificate_q(A8, b8, y2_lean, max_support=br_spec["cochain_farkas_rank_a"] + 1)

    supp_y8 = sum(1 for v in y8 if v != 0)
    lean_pivot_trace = [
        {"supp_before": supp_y8, "theta": q_str(t1), "supp_after": chk1["support"]},
        {"supp_before": chk1["support"], "theta": q_str(t2), "supp_after": chk2["support"]},
    ]

    dp_ds = [Fraction(2, 1), Fraction(3, 1), Fraction(1, 2), Fraction(4, 2), Fraction(1, 1), Fraction(5, 3), Fraction(2, 3), Fraction(3, 3)]
    dm_ds = [q_div(Fraction(1, 1), d) for d in dp_ds]
    A8_sc = [[dp_ds[i] * A8[i][j] for j in range(5)] for i in range(8)]
    b8_sc = [dp_ds[i] * b8[i] for i in range(8)]
    verify_scaling_invariance_independent(
        A8, b8, [Fraction(0, 1)] * 5, dp_ds, dm_ds, [Fraction(1, 1)] * 5, [Fraction(1, 1)] * 5,
        A8_sc, b8_sc, [Fraction(0, 1)] * 5, y_farkas=y2_lean,
    )

    pm_e = {0: 0, 1: 1, 2: 0}
    q_coupled = [2, 3, 0, 1, 2, 1]
    c_red_even = [(1 if q_coupled[u] % 2 == 1 else 0) + pm_e[v] - pm_e[u] for u, v in ((0, 1), (1, 0), (1, 2), (2, 1))]
    rt_nonneg = all(cr >= 0 for cr in c_red_even)

    pillar3 = {
        "coupled_32_state_peeling": {
            "states": n_st,
            "layers": peel_layers,
            "sum_H": q_str(sum_H),
            "sum_d_exact": q_str(sum_exact),
            "exact_pointwise_match": strict_eq(H_total, d_exact),
        },
        "cochain_8x5_farkas": {
            "m": len(A8),
            "n": len(A8[0]),
            "rank_a": pruned8["rank_a"],
            "dense_support": supp_y8,
            "final_support": chk2["support"],
            "y_pruned": [q_str(v) for v in y2_lean],
            "pivot_trace": lean_pivot_trace,
        },
        "parity_to_cochain_roundtrip_nonneg": rt_nonneg,
    }
    verify_bridge_pillar_outputs(cfg, pillar3)
    return pillar3


# ---------------------------------------------------------------------------
# Section 6: 20/20 R5 Negative Controls Suite
# ---------------------------------------------------------------------------

def _must_fail(name, fn):
    try:
        fn()
    except ValueError as exc:
        return str(exc)
    raise ValueError(f"R5_CONTROL_SURVIVED:{name}")


def verify_theorem_count(actual_count, expected_count):
    require_ok(is_strict_int(actual_count) and is_strict_int(expected_count) and actual_count == expected_count, "THM_COUNT_MISMATCH")


def validate_r5_registry(actual_names, expected_names):
    require_ok(strict_eq(sorted(actual_names), sorted(expected_names)), "R5_REGISTRY_MISMATCH")


def verify_gates(gates, mode="live_lean"):
    require_ok(isinstance(gates, dict), "GATES_NOT_DICT")
    require_ok(strict_eq(sorted(gates.keys()), ["G1", "G2", "G3", "G4"]), "GATES_KEYS")
    require_ok(gates["G2"] is True and gates["G3"] is True and gates["G4"] is True, "GATES_FAILED")
    if mode == "live_lean":
        require_ok(gates["G1"] is True, "GATES_G1_LIVE_REQUIRED")
    else:
        require_ok(gates["G1"] is False, "GATES_G1_MUST_BE_FALSE_STATIC")


def run_negative_controls(cfg):
    expected_names = cfg["r5_controls"]
    A_base = [[Fraction(1, 1)], [Fraction(-1, 1)]]
    b_base = [Fraction(1, 1), Fraction(-2, 1)]
    c_base = [Fraction(1, 1)]
    one = [Fraction(1, 1)]

    def _r5_forbidden_axiom_classical_choice():
        mod = cfg["lean_spec"]["module"]
        thms = cfg["lean_spec"]["theorem_names"]
        with tempfile.TemporaryDirectory() as td:
            _write_text(
                os.path.join(td, f"{cfg['lean_spec']['verify_module']}.lean"),
                "\n".join([f"import {mod}"] + [f"#print axioms {mod}.{t}" for t in thms]) + "\n",
            )
            bad_lines = [f"'{mod}.{t}' does not depend on any axioms" for t in thms]
            bad_lines[0] = f"'{mod}.{thms[0]}' depends on axioms: [Classical.choice]"
            _write_text(os.path.join(td, "axiom_audit.log"), "\n".join(bad_lines) + "\n")
            validate_verify_axioms_and_log(td, cfg)

    def _r5_spec_sha_and_galactic_tamper():
        try:
            load_locked_spec(expected_sha="0" * 64)
        except ValueError:
            cfg_bad = loads_strict_json(json.dumps(cfg))
            cfg_bad["lp_farkas_spec"]["galactic_expected_degrees"][0] = 63
            validate_spec_config(cfg_bad)
            return
        raise ValueError("R5_SPEC_SHA_SURVIVED")

    controls = {
        "r5_broken_reciprocal_scaling_product": lambda: verify_scaling_invariance_independent(
            A_base, b_base, c_base, [Fraction(2, 1), Fraction(1, 1)], [Fraction(1, 3), Fraction(1, 1)], one, one,
            [[Fraction(2, 1)], [Fraction(-1, 1)]], [Fraction(2, 1), Fraction(-2, 1)], c_base,
        ),
        "r5_non_positive_diagonal_scaling": lambda: verify_scaling_invariance_independent(
            A_base, b_base, c_base, [Fraction(0, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(1, 1)], one, one,
            A_base, b_base, c_base,
        ),
        "r5_farkas_nonneg_rhs_dot": lambda: verify_farkas_certificate_q(
            A_base, [Fraction(2, 1), Fraction(-1, 1)], [Fraction(1, 1), Fraction(1, 1)],
        ),
        "r5_farkas_negative_multiplier": lambda: verify_farkas_certificate_q(
            A_base, b_base, [Fraction(-1, 1), Fraction(1, 1)],
        ),
        "r5_farkas_nonzero_transpose": lambda: verify_farkas_certificate_q(
            A_base, b_base, [Fraction(0, 1), Fraction(1, 1)],
        ),
        "r5_caratheodory_support_exceeds_rank_plus_one": lambda: verify_farkas_certificate_q(
            [[Fraction(1, 1)], [Fraction(-1, 1)], [Fraction(-2, 1)]],
            [Fraction(1, 1), Fraction(-2, 1), Fraction(-2, 1)],
            [Fraction(3, 1), Fraction(1, 1), Fraction(1, 1)],
            max_support=2,
        ),
        "r5_caratheodory_pruned_corrupt_dot": lambda: verify_farkas_certificate_q(
            [[Fraction(1, 1)], [Fraction(-1, 1)], [Fraction(0, 1)]],
            [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)],
            [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)],
            max_support=2,
        ),
        "r5_feasible_perturbed_system_rejects_farkas": lambda: verify_farkas_certificate_q(
            A_base, [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(1, 1)], x_candidate=[Fraction(1, 1)],
        ),
        "r5_parity_invalid_discount_t_ge_1": lambda: verify_parity_discount(Fraction(1, 1), Fraction(1, 16)),
        "r5_parity_flipped_owner_witness": lambda: verify_parity_certificate_independent(
            6, [1, 1, 0, 1, 0, 1], [2, 3, 0, 1, 2, 1],
            [[1, 3], [0, 2], [1, 4], [0, 4], [3, 5], [4, 2]],
            [parse_q(s) for s in ("5308416/5419007", "5308415/5419007", "5310719/5419007", "2303/112895", "2304/112895", "2303/112895")],
            [1, 0, 1, 4, 3, 4],
        ),
        "r5_parity_priority_plus_one_witness": lambda: verify_parity_certificate_independent(
            6, [0, 1, 0, 1, 0, 1], [3, 3, 0, 1, 2, 1],
            [[1, 3], [0, 2], [1, 4], [0, 4], [3, 5], [4, 2]],
            [parse_q(s) for s in ("5308416/5419007", "5308415/5419007", "5310719/5419007", "2303/112895", "2304/112895", "2303/112895")],
            [1, 0, 1, 4, 3, 4],
        ),
        "r5_parity_bogus_even_strategy_odd_cycle": lambda: compute_jurdzinski_pm(
            [0, 1], {0: 0, 1: 1}, {0: 1, 1: 1}, {0: [1], 1: [0]}, 1,
        ),
        "r5_parity_bogus_progress_measure_non_decreasing": lambda: verify_pm_edge_strict(True, (0,), (0,)),
        "r5_parity_dichotomy_middle_band_value": lambda: verify_parity_certificate_independent(
            1, [0], [0], [[0]], [Fraction(1, 2)], [0],
        ),
        "r5_parity_bellman_oracle_sign_tamper": lambda: require_ok(
            answer_oracle_q(0, Fraction(1, 16), Fraction(1, 1), Fraction(1, 1), [Fraction(1, 1)]) is True,
            "R5_ORACLE_SIGN_TAMPER",
        ),
        "r5_cochain_negative_reduced_cost": lambda: verify_cochain_peeling_step(
            [(0, 1, Fraction(1, 1))], [0, 1], [Fraction(3, 1), Fraction(0, 1)],
        ),
        "r5_lean_forbidden_axiom_classical_choice": _r5_forbidden_axiom_classical_choice,
        "r5_lean_forbidden_sorry_token": lambda: require_ok(
            re.search(r"\bsorry\b", strip_lean_comments("theorem x : True := sorry")) is None,
            "R5_SORRY_TOKEN",
        ),
        "r5_lean_theorem_count_tamper": lambda: verify_theorem_count(
            len(cfg["lean_spec"]["theorem_names"][:-1]),
            cfg["lean_spec"]["expected_theorem_count"],
        ),
        "r5_spec_sha_or_galactic_threshold_tamper": _r5_spec_sha_and_galactic_tamper,
    }

    validate_r5_registry(controls.keys(), expected_names)
    results = {}
    for name in expected_names:
        reason = _must_fail(name, controls[name])
        results[name] = {"killed": True, "reason": reason}
    return {"total": len(expected_names), "killed": len(results), "survived": 0, "controls": results}


# ---------------------------------------------------------------------------
# Section 7: Verdict Assembly, Mode-Conditional Report & Verification Scope
# ---------------------------------------------------------------------------

EXTERNAL_CLI_GATES_REQUIRED = (
    "3x -I --check --json and --live-lean --check --json bit-identical parity",
    "direct_lean_kernel_and_leanchecker_fresh",
    "ci_hygiene_and_ast_audit",
)


def gate_verification_scope(verdict, mode):
    require_ok(mode in ("static_lean", "live_lean"), "SCOPE_INVALID_MODE")
    scope = verdict.get("verification_scope")
    require_ok(isinstance(scope, dict), "SCOPE_MISSING")
    recorded_mode = scope.get("lean_verification_mode")
    require_ok(recorded_mode in ("static_lean", "live_lean"), "SCOPE_RECORDED_MODE")
    require_ok(recorded_mode == mode, "SCOPE_MODE_MISMATCH")
    require_ok(scope.get("lean_static_verified") is True, "SCOPE_STATIC_FLAG")

    gscope = scope.get("gate_verification_scope")
    require_ok(isinstance(gscope, dict), "SCOPE_GATE_SCOPE_MISSING")
    in_script = gscope.get("in_script_checks")
    require_ok(isinstance(in_script, dict), "SCOPE_IN_SCRIPT_MISSING")
    for k in (
        "spec_lock_and_schema",
        "python_ast_and_repo_hygiene",
        "lean_static_audit",
        "pillar1_lp_farkas_exact_q",
        "pillar2_parity_oracle_exact_q",
        "pillar3_bridge_exact_q",
        "r5_negative_controls",
    ):
        require_ok(in_script.get(k) is True, f"SCOPE_IN_SCRIPT_FLAG:{k}")
    require_ok(
        strict_eq(gscope.get("external_cli_gates_required"), list(EXTERNAL_CLI_GATES_REQUIRED)),
        "SCOPE_EXTERNAL_GATES_LIST",
    )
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
    cfg, spec_sha = load_locked_spec(root=root)
    ast_stats = scan_python_ast_hygiene(os.path.join(root, "verify_strongly_poly_lp_parity.py"))
    hygiene = scan_repo_hygiene(root=root)
    lean_static = validate_lean_static(root, cfg)

    live_receipts = check_live_lean_runs(root, cfg, runner=live_runner) if mode == "live_lean" else None

    pillar1 = build_and_verify_ill_cond_lp_pillar(cfg)
    pillar2 = build_parity_oracle_pillar(cfg)
    pillar3 = build_cross_pollination_bridge_pillar(cfg)
    r5 = run_negative_controls(cfg)

    exp_thm = cfg["lean_spec"]["expected_theorem_count"]
    kg1_ok = (
        mode == "live_lean"
        and live_receipts is not None
        and live_receipts["lake_build_rc"] == 0
        and live_receipts["leanchecker_fresh_rc"] == 0
        and live_receipts["verify_axioms_rc"] == 0
        and live_receipts["verified_theorems"] == exp_thm
        and lean_static["zero_axioms_confirmed"] is True
        and lean_static["theorem_count"] == exp_thm
        and lean_static["public_theorem_count"] == exp_thm
    )
    kg2_ok = (
        len(pillar1["scaling_compression"]) == len(cfg["lp_farkas_spec"]["ill_conditioned_dims"])
        and len(pillar1["sparse_farkas_pruning"]) == len(cfg["lp_farkas_spec"]["ill_conditioned_dims"])
        and pillar3["coupled_32_state_peeling"]["sum_H"] == str(cfg["bridge_spec"]["coupled_2agent_sum_h"])
    )
    kg3_ok = (
        len(pillar2["ladder_suite"]) == 5
        and pillar2["universal_tree_crossover"]["bigR_16_10_bits"] == 73
    )
    kg4_ok = (
        ast_stats["float_consts"] == 0
        and ast_stats["complex_consts"] == 0
        and ast_stats["divs"] == 0
        and ast_stats["pows"] == 0
        and ast_stats["asserts"] == 0
        and len(ast_stats["banned_imports"]) == 0
        and len(ast_stats["banned_calls"]) == 0
        and r5["killed"] == cfg["expected_r5_controls"]
        and r5["survived"] == 0
        and hygiene["crlf_count"] == 0
        and hygiene["leak_count"] == 0
        and hygiene["pycache_count"] == 0
    )

    verification_gates = {
        "G1": kg1_ok,
        "G2": kg2_ok,
        "G3": kg3_ok,
        "G4": kg4_ok,
    }
    verify_gates(verification_gates, mode=mode)

    verdict_str = (
        "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS"
        if mode == "live_lean"
        else "PASS_STATIC_ONLY_LIVE_LEAN_NOT_EXECUTED"
    )
    verdict = {
        "schema": "math0.strongly_poly_lp_parity.v1",
        "study": "strongly-poly-lp-parity",
        "execution_mode": cfg["execution_mode"],
        "spec_sha256": spec_sha,
        "verdict": verdict_str,
        "verification_gates": verification_gates,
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
                    "pillar1_lp_farkas_exact_q": True,
                    "pillar2_parity_oracle_exact_q": True,
                    "pillar3_bridge_exact_q": True,
                    "r5_negative_controls": True,
                },
                "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
                "external_cli_gates_executed_by_script": False,
            },
        },
        "lean_audit": lean_static,
        "ast_hygiene": ast_stats,
        "repo_hygiene": hygiene,
        "pillar1_strongly_poly_lp": pillar1,
        "pillar2_parity_games_oracle": pillar2,
        "pillar3_cross_pollination_bridge": pillar3,
        "r5_negative_controls": r5,
    }
    validate_strict_json_tree(verdict, "verdict")
    gate_verification_scope(verdict, mode)
    return verdict


def render_report(verdict):
    scope = verdict["verification_scope"]
    mode = scope["lean_verification_mode"]
    is_live = scope["live_lean_verified_by_this_run"]
    mode_tag = "LIVE_LEAN_436_VERIFIED" if is_live else "STATIC_ONLY_LIVE_KERNEL_NOT_EXECUTED"
    g1_note = "live kernel + leanchecker --fresh passed" if is_live else "static checks only; live kernel NOT executed"
    p2 = verdict["pillar2_parity_games_oracle"]
    p3 = verdict["pillar3_cross_pollination_bridge"]
    lines = [
        "# Exact Verification Report: Strongly-Polynomial LP (`D_+ D_- = I` / Sparse Farkas) & Constructive Rational `ParityGamesInPtime` Oracle",
        "",
        f"- **Verdict:** `{verdict['verdict']}` (`{mode_tag}`)",
        f"- **Spec SHA-256:** `{verdict['spec_sha256']}`",
        f"- **Verification Gates:** `G1={verdict['verification_gates']['G1']}` ({g1_note}), `G2={verdict['verification_gates']['G2']}`, `G3={verdict['verification_gates']['G3']}`, `G4={verdict['verification_gates']['G4']}` (in-script AST/hygiene/R5; external CLI gates `3x -I`, direct Lean kernel, and CI hygiene run separately)",
        f"- **Lean 4.36.0 (`{verdict['lean_audit']['module']}`):** `{verdict['lean_audit']['theorem_count']}/20` zero-axiom theorems, `mode={mode}`, `leanchecker_fresh_executed={scope['leanchecker_fresh_executed']}`, `live_lean_verified_by_this_run={is_live}`, `live_exit_codes={json.dumps(scope['live_lean_exit_codes'], sort_keys=True)}`",
        "- **Pillar 1 (Strongly-Poly LP & Farkas):** `d in [2,4,8,12,16]` `ratBits` compressed via `D_+ D_- = I`; Lean proves universal 1-step conic pivot & iterated Caratheodory `|supp(y')| <= r+1` reduction + `8x5` witness, while Python verifies RREF `rank(A)` & `|supp(y)| <= rank(A)+1` for `d <= 16`; Barrier quarantine `D=(d+1)^6 in [64,729,4096,15625]`, `enable_nanoda=False`",
        f"- **Pillar 2 (Parity Oracle):** Coupled 6-vertex fixed-point `W_Even=[0,1,2]` (`>=3/4`), `W_Odd=[3,4,5]` (`<=1/4`), ladder `N in [2..16]` `0` middle-band, `bigR(16,10)=2^72` (`{p2['universal_tree_crossover']['bigR_16_10_bits']}` bits > 64-bit word wall)",
        f"- **Pillar 3 (Bridge):** 32-state coupled 2-resource peeling `sum_H={p3['coupled_32_state_peeling']['sum_H']}` (0 duality gap), 8x5 1-cochain Farkas `|supp|=6->5->2<=4`, parity->cochain round-trip nonnegative",
        f"- **R5 & AST Hygiene:** `{verdict['r5_negative_controls']['killed']}/{verdict['r5_negative_controls']['total']}` killed, `0` AST float/complex/Div/Pow/Assert/dunder escapes, `0` CRLF, `0` leaks, `0` `__pycache__`/`.lake`",
        "",
    ]
    return "\n".join(lines)


def verify_report(root, verdict):
    rpath = os.path.join(root, REPORT_FILENAME)
    require_ok(os.path.isfile(rpath), "REPORT_MISSING")
    rraw = _read_bytes(rpath)
    require_ok(b"\r" not in rraw, "REPORT_CRLF")
    expected = render_report(verdict)
    require_ok(rraw.decode("utf-8") == expected, "REPORT_CONTENT_MISMATCH")


def verify_written_artifacts(root, fresh_verdict, mode):
    vpath = os.path.join(root, CERT_FILENAME)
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
        _write_bytes(os.path.join(root, CERT_FILENAME), vbytes)
        _write_bytes(os.path.join(root, REPORT_FILENAME), rbytes)
    stored = verify_written_artifacts(root, verdict, mode=mode) if check_written_artifacts else verdict
    return {
        "status": "PASS",
        "mode": mode,
        "verdict": stored["verdict"],
        "verdict_sha256": sha256_bytes(canonical_json_bytes(stored)),
        "fresh_sha256": sha256_bytes(canonical_json_bytes(verdict)),
        "spec_sha256": verdict["spec_sha256"],
        "verification_gates": verdict["verification_gates"],
        "lean_theorems": verdict["lean_audit"]["theorem_count"],
        "r5_killed": verdict["r5_negative_controls"]["killed"],
    }


# ---------------------------------------------------------------------------
# Section 8: Comprehensive Mutation-Hardened Unit Test Suite (--test)
# ---------------------------------------------------------------------------

def _set_key(d, k, v):
    d[k] = v


class TestStronglyPolyLPAndParity(unittest.TestCase):
    def test_01_full_static_gates_and_all_20_r5(self):
        res = run_all_gates(mode="static_lean", check_written_artifacts=False)
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["verdict"], "PASS_STATIC_ONLY_LIVE_LEAN_NOT_EXECUTED")
        self.assertEqual(res["lean_theorems"], 20)
        self.assertEqual(res["r5_killed"], 20)
        self.assertFalse(res["verification_gates"]["G1"])
        self.assertTrue(res["verification_gates"]["G2"] and res["verification_gates"]["G3"] and res["verification_gates"]["G4"])

    def test_02_strict_types_json_prereg_and_q_helpers(self):
        with self.assertRaisesRegex(ValueError, "boom"):
            require_ok(False, "boom")
        self.assertFalse(is_strict_int(True))
        self.assertFalse(is_strict_int(False))
        self.assertTrue(is_strict_int(3))
        self.assertFalse(strict_eq(True, 1))
        self.assertFalse(strict_eq({"a": 1}, {"b": 1}))
        self.assertFalse(strict_eq({"a": 1}, {"a": 2}))
        self.assertFalse(strict_eq([1], [1, 2]))
        self.assertFalse(strict_eq([1], [2]))
        self.assertTrue(strict_eq({"a": [1, 2]}, {"a": [1, 2]}))

        for args in ((True, 1), (1, True), (1, 0)):
            with self.assertRaisesRegex(ValueError, "q_new_invalid"):
                q_new(*args)
        self.assertEqual(q_new(3, 4), Fraction(3, 4))

        for b, e in ((True, 2), (2, True), (2, -1)):
            with self.assertRaisesRegex(ValueError, "ipow_invalid"):
                ipow(b, e)
        self.assertEqual(ipow(2, 0), 1)
        self.assertEqual(ipow(2, 5), 32)
        with self.assertRaisesRegex(ValueError, "qpow_not_fraction"):
            qpow(1, 2)
        self.assertEqual(qpow(Fraction(1, 2), 3), Fraction(1, 8))

        with self.assertRaisesRegex(ValueError, "q_div_left_invalid"):
            q_div(True, 1)
        with self.assertRaisesRegex(ValueError, "q_div_right_invalid"):
            q_div(1, True)
        with self.assertRaisesRegex(ValueError, "q_div_zero"):
            q_div(1, 0)
        self.assertEqual(q_div(Fraction(3, 4), 2), Fraction(3, 8))

        with self.assertRaisesRegex(ValueError, "q_str_invalid"):
            q_str(1)
        self.assertEqual(q_str(Fraction(3, 1)), "3")
        self.assertEqual(q_str(Fraction(3, 4)), "3/4")

        for val, pat in (
            (True, "parse_q_type"),
            ("  ", "parse_q_empty"),
            ("1/2/3", "parse_q_slash"),
            ("a/2", "parse_q_num"),
            ("1/b", "parse_q_den"),
            ("1/0", "parse_q_zero"),
            ("1.5", "parse_q_int"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                parse_q(val)
        self.assertEqual(parse_q(7), Fraction(7, 1))
        self.assertEqual(parse_q("3/4"), Fraction(3, 4))

        with self.assertRaisesRegex(ValueError, "STRICT_JSON_FLOAT_FORBIDDEN"):
            loads_strict_json('{"x": 1.5}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_CONST_FORBIDDEN"):
            loads_strict_json('{"x": NaN}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_DUPLICATE_KEY"):
            loads_strict_json('{"x": 1, "x": 2}')
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_FLOAT_OBJECT"):
            validate_strict_json_tree({"a": [json.loads("1.5")]})
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_NON_STR_KEY"):
            validate_strict_json_tree({1: "a"})
        with self.assertRaisesRegex(ValueError, "STRICT_JSON_UNSUPPORTED_TYPE"):
            validate_strict_json_tree(object())

        cfg, _ = load_locked_spec(BASE_DIR)
        for mut_fn, pat in (
            (lambda c: _set_key(c, "study", "bad-study"), "spec_mismatch:study"),
            (lambda c: _set_key(c, "execution_mode", "gpu"), "spec_mismatch:execution_mode"),
            (lambda c: _set_key(c, "verification_gates", {"g1": "x"}), "spec_verification_gates_keys"),
            (lambda c: _set_key(c["verification_gates"], "g1_lean_zero_axioms_20_of_20", " "), "spec_verification_gate_desc"),
            (lambda c: _set_key(c, "lp_farkas_spec", None), "prereg_lp_spec_missing"),
            (lambda c: _set_key(c["lp_farkas_spec"], "galactic_degree_exponent", 5), "prereg_galactic_exponent"),
            (lambda c: _set_key(c["lp_farkas_spec"], "galactic_d_values", []), "^prereg_galactic_d$"),
            (lambda c: _set_key(c["lp_farkas_spec"], "galactic_d_values", [False]), "^prereg_galactic_d$"),
            (lambda c: _set_key(c["lp_farkas_spec"], "galactic_expected_degrees", [63, 729, 4096, 15625]), "prereg_galactic_degree_mismatch"),
            (lambda c: _set_key(c, "expected_r5_controls", 14), "prereg_r5_min"),
            (lambda c: _set_key(c, "lean_spec", None), "prereg_lean_spec_missing"),
            (lambda c: _set_key(c["lean_spec"], "toolchain", "bad"), "prereg_toolchain"),
            (lambda c: _set_key(c["lean_spec"], "allow_packages", ["mathlib"]), "prereg_allow_packages"),
            (lambda c: _set_key(c["lean_spec"], "forbidden_axioms", ["sorryAx"]), "prereg_forbidden_axioms"),
            (lambda c: _set_key(c["lean_spec"], "expected_theorem_count", 15), "prereg_thm_min"),
        ):
            c_bad = json.loads(json.dumps(cfg))
            mut_fn(c_bad)
            with self.assertRaisesRegex(ValueError, pat):
                validate_spec_config(c_bad)

        c_bad = json.loads(json.dumps(cfg))
        c_bad["expected_r5_controls"] = 15
        c_ok_r5 = json.loads(json.dumps(c_bad))
        c_ok_r5["r5_controls"] = c_ok_r5["r5_controls"][:15]
        validate_spec_config(c_ok_r5)
        with self.assertRaisesRegex(ValueError, "prereg_r5_list"):
            validate_spec_config(c_bad)

        c_bad = json.loads(json.dumps(cfg))
        c_bad["lean_spec"]["expected_theorem_count"] = 16
        c_ok_t = json.loads(json.dumps(c_bad))
        c_ok_t["lean_spec"]["theorem_names"] = c_ok_t["lean_spec"]["theorem_names"][:16]
        validate_spec_config(c_ok_t)
        with self.assertRaisesRegex(ValueError, "prereg_thm_list"):
            validate_spec_config(c_bad)

        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(ValueError, "SPEC_MISSING"):
                load_locked_spec(td)
            pr_p = os.path.join(td, SPEC_FILENAME)
            _write_bytes(pr_p, b"a\r\n")
            with self.assertRaisesRegex(ValueError, "SPEC_CRLF"):
                load_locked_spec(td)
            bad_md = b"# No json block\n"
            _write_bytes(pr_p, bad_md)
            with self.assertRaisesRegex(ValueError, "SPEC_SHA256_MISMATCH"):
                load_locked_spec(td)
            with self.assertRaisesRegex(ValueError, "SPEC_JSON_BLOCK_COUNT"):
                load_locked_spec(td, expected_sha=sha256_bytes(bad_md))

    def test_03_ast_and_hygiene_scanners(self):
        with tempfile.TemporaryDirectory() as td:
            miss = os.path.join(td, "missing.py")
            with self.assertRaisesRegex(ValueError, "AST_PY_MISSING"):
                scan_python_ast_hygiene(miss)

            samples = (
                ("cr.py", b"x = 1\r\n", "AST_PY_CRLF"),
                ("f.py", b"x = 1.5\n", "AST_FLOAT_FOUND"),
                ("cpx.py", b"x = 1j\n", "AST_COMPLEX_FOUND"),
                ("d.py", b"x = 4 / 2\n", "AST_DIV_FOUND"),
                ("p.py", b"x = 2 ** 3\n", "AST_POW_FOUND"),
                ("a.py", b"assert True\n", "AST_ASSERT_FOUND"),
                ("m.py", b"import math\n", "AST_BANNED_IMPORT"),
                ("imp.py", b"import importlib\n", "AST_BANNED_IMPORT"),
                ("blt.py", b"import builtins\n", "AST_BANNED_IMPORT"),
                ("fr.py", b"from random import randint\n", "AST_BANNED_IMPORT"),
                ("star.py", b"from fractions import *\n", "AST_BANNED_IMPORT"),
                ("fc.py", b"x = float(1)\n", "AST_BANNED_CALL"),
                ("pw.py", b"x = pow(2, -1)\n", "AST_BANNED_CALL"),
                ("ga.py", b"x = getattr(object, 'x')\n", "AST_BANNED_CALL"),
                ("gl.py", b"x = globals()\n", "AST_BANNED_CALL"),
                ("vr.py", b"x = vars()\n", "AST_BANNED_CALL"),
                ("ii.py", b"x = __import__('math')\n", "AST_BANNED_CALL"),
                ("dund.py", b"x = (1).__class__.__base__.__subclasses__()\n", "AST_BANNED_CALL"),
                ("fs.py", b"from fractions import Fraction\nx = Fraction('1.5')\n", "AST_BANNED_CALL"),
                ("fkw.py", b"from fractions import Fraction\nx = Fraction(numerator='0.5')\n", "AST_BANNED_CALL"),
                ("fsci.py", b"from fractions import Fraction\nx = Fraction('1e-2')\n", "AST_BANNED_CALL"),
                ("fa1.py", b"from fractions import Fraction as F\nx = F('0.5')\n", "AST_BANNED_CALL"),
                ("fa2.py", b"from fractions import Fraction\nF = Fraction\nG = F\nx = G('0.5')\n", "AST_BANNED_CALL"),
                ("fa3.py", b"from fractions import Fraction\nF: type = Fraction\nx = F('0.5')\n", "AST_BANNED_CALL"),
                ("fa4.py", b"from fractions import Fraction\nif (F := Fraction):\n    x = F('0.5')\n", "AST_BANNED_CALL"),
                ("fa5.py", b"from fractions import Fraction\nx = (F := Fraction)('0.5')\n", "AST_BANNED_CALL"),
                ("fnew.py", b"from fractions import Fraction\nx = Fraction.__new__(Fraction, '0.5')\n", "AST_BANNED_CALL"),
                ("fsub.py", b"from fractions import Fraction\nx = [Fraction][0]('0.5')\n", "AST_BANNED_CALL"),
                ("flam.py", b"from fractions import Fraction\nx = (lambda f: f('0.5'))(Fraction)\n", "AST_BANNED_CALL"),
                ("fmod.py", b"import fractions as fr\nx = fr.Fraction('0.5')\n", "AST_BANNED_CALL"),
                ("fmod2.py", b"import fractions as fr\nF = fr.Fraction\nx = F('0.5')\n", "AST_BANNED_CALL"),
                ("fattr.py", b"x = obj.Fraction('0.5')\n", "AST_BANNED_CALL"),
            )
            for fn, raw, pat in samples:
                fp = os.path.join(td, fn)
                _write_bytes(fp, raw)
                with self.assertRaisesRegex(ValueError, pat):
                    scan_python_ast_hygiene(fp)

            ok_p = os.path.join(td, "ok_exact.py")
            _write_bytes(ok_p, b"from fractions import Fraction\nx = Fraction(1, 2)\ny = isinstance(x, Fraction)\nz = isinstance(x, (Fraction, int))\n")
            ok_res = scan_python_ast_hygiene(ok_p)
            self.assertEqual(ok_res["complex_consts"], 0)

            with self.assertRaisesRegex(ValueError, "HOME_LEAK"):
                scan_text_for_leaks("p=" + chr(47) + "ho" + "me" + chr(47) + "alice" + chr(47) + "x", "test")

            sub = os.path.join(td, "repo")
            os.makedirs(sub, exist_ok=True)
            for rel in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, rel), os.path.join(sub, rel))

            os.makedirs(os.path.join(sub, ".lake"), exist_ok=True)
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_DOT_LAKE"):
                scan_repo_hygiene(sub)
            shutil.rmtree(os.path.join(sub, ".lake"))

            os.makedirs(os.path.join(sub, "__pycache__"), exist_ok=True)
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_PYCACHE"):
                scan_repo_hygiene(sub)
            shutil.rmtree(os.path.join(sub, "__pycache__"))

            _write_bytes(os.path.join(sub, "x.pyc"), b"x")
            with self.assertRaisesRegex(ValueError, "FORBIDDEN_PYC"):
                scan_repo_hygiene(sub)
            os.remove(os.path.join(sub, "x.pyc"))

            _write_bytes(os.path.join(sub, SPEC_FILENAME), b"a\r\n")
            with self.assertRaisesRegex(ValueError, "INPUT_CRLF"):
                scan_repo_hygiene(sub)
            os.remove(os.path.join(sub, SPEC_FILENAME))
            with self.assertRaisesRegex(ValueError, "INPUT_MISSING"):
                scan_repo_hygiene(sub)

    def test_04_lean_static_and_live_runner_boundaries(self):
        cfg, _ = load_locked_spec(BASE_DIR)
        self.assertEqual(strip_lean_comments('a /- /- nested -/ x -/ -- line\nb "s /- kept -/"'), 'a  \nb "s /- kept -/"')
        self.assertEqual(strip_lean_comments('def c : Char := \'"\' -- ok\ndef d := \'\\\'\''), 'def c : Char := \'"\' \ndef d := \'\\\'\'')
        self.assertEqual(strip_lean_comments('def r := r#" -- not comment "# -- line'), 'def r := r#" -- not comment "# ')
        self.assertEqual(strip_lean_comments('def y\' := 1'), 'def y\' := 1')
        with self.assertRaisesRegex(ValueError, "LEAN_UNCLOSED_COMMENT"):
            strip_lean_comments("/- unclosed")
        with self.assertRaisesRegex(ValueError, "LEAN_UNCLOSED_STRING"):
            strip_lean_comments('"unclosed')
        for bad_char in ("def c := 'a", "def c := '", "def c := '\n'", "def c := '\\\n'", "def c := '\\n"):
            with self.assertRaisesRegex(ValueError, "^LEAN_UNCLOSED_CHAR$"):
                strip_lean_comments(bad_char)
        with self.assertRaisesRegex(ValueError, "LEAN_UNCLOSED_RAW_STRING"):
            strip_lean_comments('def r := r#"unclosed')

        with tempfile.TemporaryDirectory() as td:
            for fn in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            expected_log = _read_text(os.path.join(td, "axiom_audit.log"))

            def ok_runner(cmd, cwd=None, env=None, text=None, capture_output=None):
                return subprocess.CompletedProcess(cmd, 0, stdout=(expected_log if "VerifyAxioms.lean" in cmd[-1] else ""), stderr="")

            self.assertEqual(check_live_lean_runs(td, cfg, runner=ok_runner)["verified_theorems"], 20)

            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_RC"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: subprocess.CompletedProcess(cmd, 1, stdout="", stderr="err"))
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_LOG_DIFF"):
                check_live_lean_runs(td, cfg, runner=lambda cmd, **kw: subprocess.CompletedProcess(cmd, 0, stdout=("tampered\n" if "VerifyAxioms.lean" in cmd[-1] else ""), stderr=""))
            os.makedirs(os.path.join(td, ".lake"), exist_ok=True)
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_POLLUTED_DOT_LAKE"):
                check_live_lean_runs(td, cfg, runner=ok_runner)
            shutil.rmtree(os.path.join(td, ".lake"))
            os.remove(os.path.join(td, "lean-toolchain"))
            with self.assertRaisesRegex(ValueError, "LIVE_LEAN_MISSING"):
                check_live_lean_runs(td, cfg, runner=ok_runner)
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_MISSING"):
                validate_lean_toolchain(td, cfg)
            _write_bytes(os.path.join(td, "lean-toolchain"), b"v\r\n")
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_CRLF"):
                validate_lean_toolchain(td, cfg)
            _write_text(os.path.join(td, "lean-toolchain"), "bad\n")
            with self.assertRaisesRegex(ValueError, "LEAN_TOOLCHAIN_MISMATCH"):
                validate_lean_toolchain(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lean-toolchain"), os.path.join(td, "lean-toolchain"))

            os.remove(os.path.join(td, "lakefile.toml"))
            with self.assertRaisesRegex(ValueError, "LAKEFILE_MISSING"):
                validate_lakefile_toml(td, cfg)
            _write_bytes(os.path.join(td, "lakefile.toml"), b'name = "X"\r\n')
            with self.assertRaisesRegex(ValueError, "LAKEFILE_CRLF"):
                validate_lakefile_toml(td, cfg)
            for txt, pat in (
                ('name = "X"\n', "LAKEFILE_NAME"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["X"]\n', "LAKEFILE_TARGETS"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["StronglyPolyLPAndParity"]\nrequire = []\n', "LAKEFILE_REQUIRE_FORBIDDEN"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["StronglyPolyLPAndParity"]\nlean_lib = [123]\n', "LAKEFILE_LIB"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["StronglyPolyLPAndParity"]\n[[lean_lib]]\nname = "X"\n', "LAKEFILE_LIB"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["StronglyPolyLPAndParity"]\n[[lean_lib]]\nname = "StronglyPolyLPAndParity"\nmoreLeanArgs = ["--fake"]\n', "LAKEFILE_LIB_KEYS"),
                ('name = "StronglyPolyLPAndParity"\ndefaultTargets = ["StronglyPolyLPAndParity"]\nextra = 1\n[[lean_lib]]\nname = "StronglyPolyLPAndParity"\n', "LAKEFILE_EXTRA_KEY"),
            ):
                _write_text(os.path.join(td, "lakefile.toml"), txt)
                with self.assertRaisesRegex(ValueError, pat):
                    validate_lakefile_toml(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lakefile.toml"), os.path.join(td, "lakefile.toml"))

            os.remove(os.path.join(td, "lake-manifest.json"))
            with self.assertRaisesRegex(ValueError, "MANIFEST_MISSING"):
                validate_lake_manifest(td, cfg)
            _write_bytes(os.path.join(td, "lake-manifest.json"), b"{}\r\n")
            with self.assertRaisesRegex(ValueError, "MANIFEST_CRLF"):
                validate_lake_manifest(td, cfg)
            _write_text(os.path.join(td, "lake-manifest.json"), "[]\n")
            with self.assertRaisesRegex(ValueError, "MANIFEST_NOT_DICT"):
                validate_lake_manifest(td, cfg)
            _write_text(os.path.join(td, "lake-manifest.json"), '{"packages": ["x"]}\n')
            with self.assertRaisesRegex(ValueError, "MANIFEST_PACKAGES_NONEMPTY"):
                validate_lake_manifest(td, cfg)
            _write_text(os.path.join(td, "lake-manifest.json"), '{"packages": [], "extra": 1}\n')
            with self.assertRaisesRegex(ValueError, "MANIFEST_EXTRA_KEY"):
                validate_lake_manifest(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "lake-manifest.json"), os.path.join(td, "lake-manifest.json"))

            os.remove(os.path.join(td, "VerifyAxioms.lean"))
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_MISSING"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(os.path.join(td, "VerifyAxioms.lean"), b"x\r\n")
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_CRLF"):
                validate_verify_axioms_and_log(td, cfg)
            _write_text(os.path.join(td, "VerifyAxioms.lean"), "import StronglyPolyLPAndParity\n")
            with self.assertRaisesRegex(ValueError, "VERIFY_AXIOMS_LINES"):
                validate_verify_axioms_and_log(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "VerifyAxioms.lean"), os.path.join(td, "VerifyAxioms.lean"))

            os.remove(os.path.join(td, "axiom_audit.log"))
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_MISSING"):
                validate_verify_axioms_and_log(td, cfg)
            _write_bytes(os.path.join(td, "axiom_audit.log"), b"x\r\n")
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_CRLF"):
                validate_verify_axioms_and_log(td, cfg)
            _write_text(os.path.join(td, "axiom_audit.log"), expected_log.replace("does not depend on any axioms", "depends on axioms: [Classical.choice]", 1))
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_FORBIDDEN"):
                validate_verify_axioms_and_log(td, cfg)
            _write_text(os.path.join(td, "axiom_audit.log"), "tampered\n")
            with self.assertRaisesRegex(ValueError, "AXIOM_LOG_MISMATCH"):
                validate_verify_axioms_and_log(td, cfg)
            shutil.copy2(os.path.join(BASE_DIR, "axiom_audit.log"), os.path.join(td, "axiom_audit.log"))

            lean_path = os.path.join(td, "StronglyPolyLPAndParity.lean")
            lean_orig = _read_text(lean_path)
            os.remove(lean_path)
            with self.assertRaisesRegex(ValueError, "LEAN_MODULE_MISSING"):
                validate_lean_module(td, cfg)
            _write_bytes(lean_path, b"def x := 1\r\n")
            with self.assertRaisesRegex(ValueError, "LEAN_MODULE_CRLF"):
                validate_lean_module(td, cfg)
            _write_text(lean_path, "import Mathlib\n" + lean_orig)
            with self.assertRaisesRegex(ValueError, "LEAN_IMPORT_FORBIDDEN"):
                validate_lean_module(td, cfg)
            for bad_prefix in ("theorem dummy : True := by sorry\n", "theorem dummy : True := by simp\n", "theorem dummy : True := by decide +native\n"):
                _write_text(lean_path, bad_prefix + lean_orig)
                with self.assertRaisesRegex(ValueError, "LEAN_BANNED_TOKEN"):
                    validate_lean_module(td, cfg)
            _write_text(lean_path, lean_orig + "\ntheorem extra_unlisted_public_thm : True := trivial\n")
            with self.assertRaisesRegex(ValueError, "^LEAN_UNEXPECTED_THEOREM_COUNT$"):
                validate_lean_module(td, cfg)
            _write_text(lean_path, lean_orig.replace("theorem q_eqv_and_ring_laws_universal", "private theorem q_eqv_and_ring_laws_universal"))
            with self.assertRaisesRegex(ValueError, "^LEAN_UNEXPECTED_THEOREM_COUNT$"):
                validate_lean_module(td, cfg)
            _write_text(lean_path, lean_orig.replace("theorem reciprocal_scaling_product_eq_identity_universal", "theorem q_eqv_and_ring_laws_universal", 1))
            with self.assertRaisesRegex(ValueError, "^LEAN_DUPLICATE_THEOREM$"):
                validate_lean_module(td, cfg)
            _write_text(lean_path, lean_orig.replace("theorem q_eqv_and_ring_laws_universal", "theorem q_eqv_and_ring_laws_universal_renamed"))
            with self.assertRaisesRegex(ValueError, "^LEAN_THEOREM_SET_MISMATCH$"):
                validate_lean_module(td, cfg)
            _write_text(lean_path, lean_orig.replace("def crossoverN : Nat := 16", "def crossoverN : Nat := 15"))
            with self.assertRaisesRegex(ValueError, "LEAN_CONST_MISMATCH"):
                validate_lean_module(td, cfg)

    def test_05_pillars_linalg_scope_and_artifact_boundaries(self):
        cfg, _ = load_locked_spec(BASE_DIR)

        with self.assertRaisesRegex(ValueError, "DOT_Q_LEN"):
            dot_q([Fraction(1, 1)], [])
        with self.assertRaisesRegex(ValueError, "MTV_EMPTY"):
            mat_t_vec_q([], [])
        with self.assertRaisesRegex(ValueError, "MTV_LEN"):
            mat_t_vec_q([[Fraction(1, 1)]], [])
        with self.assertRaisesRegex(ValueError, "MTV_RAGGED"):
            mat_t_vec_q([[Fraction(1, 1)], [Fraction(1, 1), Fraction(2, 1)]], [Fraction(1, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "SQ_DIM"):
            solve_square_linear_q([[Fraction(1, 1)]], [])
        with self.assertRaisesRegex(ValueError, "SQ_SINGULAR"):
            solve_square_linear_q([[Fraction(0, 1)]], [Fraction(1, 1)])

        # Test every guard & boundary in verify_scaling_invariance_independent
        A = [[Fraction(2, 1)]]
        b = [Fraction(4, 1)]
        c = [Fraction(3, 1)]
        dp = [Fraction(1, 2)]
        dm = [Fraction(2, 1)]
        dp_c = [Fraction(1, 4)]
        dm_c = [Fraction(4, 1)]
        As = [[Fraction(4, 1)]]
        bs = [Fraction(2, 1)]
        cs = [Fraction(12, 1)]
        verify_scaling_invariance_independent(A, b, c, dp, dm, dp_c, dm_c, As, bs, cs, x_orig=[Fraction(0, 1)])
        obj_pair = verify_scaling_invariance_independent(A, b, c, dp, dm, dp_c, dm_c, As, bs, cs, x_orig=[Fraction(2, 1)])
        self.assertEqual(obj_pair[0], obj_pair[1])
        for kw, pat in (
            ({"b": []}, "SC_LP_DIM"),
            ({"dp_row": []}, "SC_ROW_LEN"),
            ({"dp_col": []}, "SC_COL_LEN"),
            ({"dp_row": [Fraction(0, 1)]}, "SC_ROW_NONPOS"),
            ({"dm_row": [Fraction(3, 1)]}, "SC_ROW_PROD"),
            ({"dp_col": [Fraction(0, 1)]}, "SC_COL_NONPOS"),
            ({"dm_col": [Fraction(5, 1)]}, "SC_COL_PROD"),
            ({"b_scaled": [Fraction(9, 1)]}, "SC_B_MISMATCH"),
            ({"A_scaled": [[Fraction(9, 1)]]}, "SC_A_MISMATCH"),
            ({"c_scaled": [Fraction(9, 1)]}, "SC_C_MISMATCH"),
            ({"x_orig": []}, "SC_X_LEN"),
            ({"x_orig": [Fraction(3, 1)]}, "SC_AX_LE_B"),
            ({"x_orig": [Fraction(-1, 1)]}, "SC_X_NEG"),
        ):
            params = {"A": A, "b": b, "c": c, "dp_row": dp, "dm_row": dm, "dp_col": dp_c, "dm_col": dm_c, "A_scaled": As, "b_scaled": bs, "c_scaled": cs, "x_orig": [Fraction(2, 1)]}
            params.update(kw)
            with self.assertRaisesRegex(ValueError, pat):
                verify_scaling_invariance_independent(**params)

        with self.assertRaisesRegex(ValueError, "SC_Y_LEN"):
            verify_scaling_invariance_independent(A, b, c, dp, dm, dp_c, dm_c, As, bs, cs, y_farkas=[])
        Ai = [[Fraction(1, 1)], [Fraction(-1, 1)]]
        bi = [Fraction(1, 1), Fraction(-2, 1)]
        Asi = [[Fraction(2, 1)], [Fraction(-1, 1)]]
        bsi = [Fraction(2, 1), Fraction(-2, 1)]
        verify_scaling_invariance_independent(Ai, bi, c, [Fraction(2, 1), Fraction(1, 1)], [Fraction(1, 2), Fraction(1, 1)], [Fraction(1, 1)], [Fraction(1, 1)], Asi, bsi, c, y_farkas=[Fraction(1, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "SC_Y_NEG"):
            verify_scaling_invariance_independent(Ai, bi, c, [Fraction(2, 1), Fraction(1, 1)], [Fraction(1, 2), Fraction(1, 1)], [Fraction(1, 1)], [Fraction(1, 1)], Asi, bsi, c, y_farkas=[Fraction(-1, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "SC_ATY_NONZERO"):
            verify_scaling_invariance_independent(Ai, bi, c, [Fraction(2, 1), Fraction(1, 1)], [Fraction(1, 2), Fraction(1, 1)], [Fraction(1, 1)], [Fraction(1, 1)], Asi, bsi, c, y_farkas=[Fraction(0, 1), Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "SC_BY_NONNEG"):
            verify_scaling_invariance_independent(Ai, [Fraction(1, 1), Fraction(-1, 1)], c, [Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1)], [Fraction(1, 1)], Ai, [Fraction(1, 1), Fraction(-1, 1)], c, y_farkas=[Fraction(1, 1), Fraction(1, 1)])

        # Farkas boundaries: == max_support accepted, < 0 vs <= 0 boundary, len/neg/aty/feasible tested
        verify_farkas_certificate_q(Ai, bi, [Fraction(1, 1), Fraction(1, 1)], max_support=2, x_candidate=[Fraction(0, 1)])
        for f_args, pat in (
            ((Ai, [], [Fraction(1, 1)]), "FK_LEN"),
            ((Ai, bi, [Fraction(-1, 1), Fraction(1, 1)]), "FK_NEG_Y"),
            ((Ai, bi, [Fraction(0, 1), Fraction(1, 1)]), "FK_NONZERO_ATY"),
            ((Ai, [Fraction(1, 1), Fraction(0, 1)], [Fraction(1, 1), Fraction(1, 1)], None, [Fraction(1, 1)]), "FK_FEASIBLE_PRIMAL"),
            ((Ai, [Fraction(1, 1), Fraction(-1, 1)], [Fraction(1, 1), Fraction(1, 1)]), "FK_NONNEG_BY"),
            ((Ai, bi, [Fraction(1, 1), Fraction(1, 1)], 1), "FK_SUPPORT_EXCEEDED"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                verify_farkas_certificate_q(*f_args)

        # Helpers & boundaries for thm count, r5 registry, kill gates, point_q, shortest paths
        self.assertEqual(point_q(16, Fraction(1, 2), Fraction(1, 2)), Fraction(1, 2))
        verify_theorem_count(20, 20)
        for bad_cnt in (19, 21, True):
            with self.assertRaisesRegex(ValueError, "THM_COUNT_MISMATCH"):
                verify_theorem_count(bad_cnt, 20)
        with self.assertRaisesRegex(ValueError, "R5_REGISTRY_MISMATCH"):
            validate_r5_registry(["a"], ["b"])
        verify_gates({"G1": True, "G2": True, "G3": True, "G4": True}, mode="live_lean")
        verify_gates({"G1": False, "G2": True, "G3": True, "G4": True}, mode="static_lean")
        for bad_vg, m_arg, pat in (
            ([], "live_lean", "GATES_NOT_DICT"),
            ({"G1": True}, "live_lean", "GATES_KEYS"),
            ({"G1": True, "G2": False, "G3": True, "G4": True}, "live_lean", "GATES_FAILED"),
            ({"G1": False, "G2": True, "G3": True, "G4": True}, "live_lean", "GATES_G1_LIVE_REQUIRED"),
            ({"G1": True, "G2": True, "G3": True, "G4": True}, "static_lean", "GATES_G1_MUST_BE_FALSE_STATIC"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                verify_gates(bad_vg, mode=m_arg)

        with self.assertRaisesRegex(ValueError, "SP_N_INVALID"):
            exact_shortest_paths_q(0, [0], [])
        with self.assertRaisesRegex(ValueError, "SP_GOAL_INVALID"):
            exact_shortest_paths_q(2, [2], [])
        with self.assertRaisesRegex(ValueError, "SP_EDGE_INVALID"):
            exact_shortest_paths_q(2, [0], [(0, 2, Fraction(1, 1))])
        with self.assertRaisesRegex(ValueError, "SP_NEGATIVE_CYCLE"):
            exact_shortest_paths_q(2, [0], [(0, 1, Fraction(-1, 1)), (1, 0, Fraction(-1, 1))])

        # Parity boundaries: t == 1/8 accepted, > 1/8 rejected; pm exact decrease vs ==
        verify_parity_discount(Fraction(1, 8), Fraction(1, 8))
        with self.assertRaisesRegex(ValueError, "PG_DISCOUNT_S"):
            verify_parity_discount(Fraction(1, 8), Fraction(1, 7))
        verify_pm_edge_strict(True, (1,), (0,))
        verify_pm_edge_strict(False, (0,), (0,))
        with self.assertRaisesRegex(ValueError, "PG_PM_EVEN_MONOTONE"):
            verify_pm_edge_strict(False, (0,), (1,))
        for fn_bad, pat in (
            (lambda: parity_t_q(0), "PG_N_LT_1"),
            (lambda: parity_s_q(1, -1), "PG_Q_NEG"),
            (lambda: big_R_int(0, 1), "PG_BIGR_ARGS"),
            (lambda: answer_oracle_q(2, Fraction(1, 8), Fraction(1, 1), Fraction(0, 1), [Fraction(0, 1)]), "PG_ORACLE_ARGS"),
            (lambda: solve_parity_game_exact_q(1, [], [0], [[0]]), "PG_SOLVE_DIM"),
            (lambda: compute_jurdzinski_pm([0], {0: 0}, {0: 1}, {0: [99]}, 1), "PG_ESCAPE_COMPONENT"),
            (lambda: verify_parity_certificate_independent(0, [], [], [], [], []), "PG_CERT_LEN"),
            (lambda: verify_parity_certificate_independent(1, [0], [0], [[0]], [Fraction(1, 1)], [0]) if False else verify_parity_certificate_independent(1, [2], [0], [[0]], [Fraction(1, 1)], [0]), "PG_INVALID_OWNER"),
            (lambda: verify_parity_certificate_independent(1, [0], [-1], [[0]], [Fraction(1, 1)], [0]), "PG_INVALID_PRIO"),
            (lambda: verify_parity_certificate_independent(1, [0], [0], [[1]], [Fraction(1, 1)], [0]), "PG_INVALID_ADJ"),
            (lambda: verify_parity_certificate_independent(1, [0], [0], [[0]], [Fraction(1, 1)], [99]), "PG_INVALID_EDGE"),
            (lambda: verify_parity_certificate_independent(2, [0, 0], [0, 0], [[0, 1], [1, 1]], [Fraction(1, 1), Fraction(3, 4)], [1, 1]), "PG_SUBOPTIMAL_SIG"),
            (lambda: verify_parity_certificate_independent(1, [0], [0], [[0]], [Fraction(3, 4)], [0]), "PG_BELLMAN_MISMATCH"),
            (lambda: verify_parity_certificate_independent(1, [0], [0], [[0]], [Fraction(3, 8)], [0]), "PG_MIDDLE_BAND"),
            (lambda: verify_bellman_sign_oracle(0, Fraction(1, 16), Fraction(1, 1), Fraction(9, 10), [Fraction(1, 1)], Fraction(1, 100)), "PG_ORACLE_FALSE_AT_V"),
            (lambda: verify_bellman_sign_oracle(0, Fraction(1, 16), Fraction(1, 1), Fraction(1, 1), [Fraction(1, 1)], Fraction(-1, 100)), "PG_ORACLE_TRUE_BELOW_V"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                fn_bad()

        # Cochain reduced cost == 0 accepted, < 0 rejected
        self.assertEqual(verify_cochain_peeling_step([(0, 1, Fraction(1, 1))], [0, 1], [Fraction(1, 1), Fraction(0, 1)]), [(0, 1, Fraction(0, 1))])
        with self.assertRaisesRegex(ValueError, "BR_NEGATIVE_REDUCED_COST"):
            verify_cochain_peeling_step([(0, 1, Fraction(1, 1))], [0, 1], [Fraction(2, 1), Fraction(0, 1)])
        with self.assertRaisesRegex(ValueError, "^BR_8X5_NULL$"):
            verify_conic_nullspace_q([[Fraction(1, 1)]], [Fraction(1, 1)], [Fraction(1, 1)])
        with self.assertRaisesRegex(ValueError, "^BR_8X5_NULL$"):
            verify_conic_nullspace_q([[Fraction(0, 1)]], [Fraction(1, 1)], [Fraction(1, 1)])

        # Pillar summary validators & boundaries
        p1 = build_and_verify_ill_cond_lp_pillar(cfg)
        p1_eq = json.loads(json.dumps(p1))
        p1_eq["sparse_farkas_pruning"][0]["pivot_steps"] = 1
        verify_lp_pillar_outputs(cfg, p1_eq)
        for mod_fn, pat in (
            (lambda d: _set_key(d, "scaling_compression", []), "LP_SCALING_ROWS"),
            (lambda d: _set_key(d["scaling_compression"][0], "scaled_max_rat_bits", True), "LP_BITS_TYPE"),
            (lambda d: _set_key(d["scaling_compression"][0], "scaled_max_rat_bits", d["scaling_compression"][0]["raw_max_rat_bits"]), "LP_BITS_NOT_COMPRESSED"),
            (lambda d: _set_key(d["scaling_compression"][0], "recovered_eq_direct", False), "LP_SCALED_RECOVERY"),
            (lambda d: _set_key(d, "sparse_farkas_pruning", []), "LP_FARKAS_ROWS"),
            (lambda d: _set_key(d["sparse_farkas_pruning"][0], "pivot_steps", 0), "LP_PIVOT_STEPS"),
            (lambda d: _set_key(d["sparse_farkas_pruning"][0], "pruned_support", 999), "LP_PRUNED_SUPPORT"),
            (lambda d: _set_key(d["barrier_quarantine"], "table", []), "LP_QUARANTINE_LEN"),
            (lambda d: _set_key(d["barrier_quarantine"]["table"][0], "d", True), "LP_QUARANTINE_ROW"),
            (lambda d: _set_key(d["barrier_quarantine"]["table"][0], "enable_nanoda", True), "LP_QUARANTINE_ROW"),
        ):
            p1_t = json.loads(json.dumps(p1))
            mod_fn(p1_t)
            with self.assertRaisesRegex(ValueError, pat):
                verify_lp_pillar_outputs(cfg, p1_t)

        p2 = build_parity_oracle_pillar(cfg)
        for mod_fn, pat in (
            (lambda d: _set_key(d["coupled_6v"], "v_exact", ["0"]), "PG_COUPLED_V_EXACT"),
            (lambda d: _set_key(d["coupled_6v"], "w_even", [0]), "PG_COUPLED_PART"),
            (lambda d: _set_key(d["ladder_suite"][0], "middle_band_count", False), "PG_LADDER_MIDDLE"),
            (lambda d: _set_key(d["ladder_suite"][0], "middle_band_count", 1), "PG_LADDER_MIDDLE"),
            (lambda d: _set_key(d["ladder_suite"][0], "w_even_count", True), "PG_LADDER_TYPE"),
            (lambda d: _set_key(d["ladder_suite"][0], "w_even_count", 99), "PG_LADDER_SUM"),
            (lambda d: _set_key(d["universal_tree_crossover"]["table"][0], "exceeds_64bit_word", True), "PG_CROSS_LO"),
            (lambda d: _set_key(d["universal_tree_crossover"]["table"][-1], "exceeds_64bit_word", False), "PG_CROSS_HI"),
        ):
            p2_t = json.loads(json.dumps(p2))
            mod_fn(p2_t)
            with self.assertRaisesRegex(ValueError, pat):
                verify_parity_pillar_outputs(cfg, p2_t)

        p3 = build_cross_pollination_bridge_pillar(cfg)
        for mod_fn, pat in (
            (lambda d: _set_key(d["coupled_32_state_peeling"], "states", 16), "BR_STATES"),
            (lambda d: _set_key(d["coupled_32_state_peeling"], "sum_H", "112"), "BR_SUM_H"),
            (lambda d: _set_key(d["coupled_32_state_peeling"], "exact_pointwise_match", False), "BR_ZERO_GAP"),
            (lambda d: _set_key(d["cochain_8x5_farkas"], "m", 99), "BR_8X5_DIMS"),
            (lambda d: _set_key(d["cochain_8x5_farkas"], "final_support", 3), "BR_8X5_SUPP"),
            (lambda d: _set_key(d["cochain_8x5_farkas"], "pivot_trace", []), "BR_8X5_TRACE_EMPTY"),
            (lambda d: _set_key(d["cochain_8x5_farkas"]["pivot_trace"][0], "supp_before", 5), "BR_8X5_TRACE_START"),
            (lambda d: _set_key(d["cochain_8x5_farkas"]["pivot_trace"][0], "supp_after", 4), "BR_8X5_TRACE_CHAIN"),
            (lambda d: _set_key(d["cochain_8x5_farkas"]["pivot_trace"][-1], "supp_after", 3), "BR_8X5_TRACE_END"),
            (lambda d: _set_key(d["cochain_8x5_farkas"], "y_pruned", ["2", "0", "0", "0", "0", "0", "0", "0"]), "BR_8X5_Y_SUPP"),
            (lambda d: _set_key(d, "parity_to_cochain_roundtrip_nonneg", False), "BR_ROUNDTRIP"),
        ):
            p3_t = json.loads(json.dumps(p3))
            mod_fn(p3_t)
            with self.assertRaisesRegex(ValueError, pat):
                verify_bridge_pillar_outputs(cfg, p3_t)

        # gate_verification_scope isolated single-fault tests
        base_gscope = {
            "in_script_checks": {
                "spec_lock_and_schema": True,
                "python_ast_and_repo_hygiene": True,
                "lean_static_audit": True,
                "lean_live_kernel_and_leanchecker": True,
                "pillar1_lp_farkas_exact_q": True,
                "pillar2_parity_oracle_exact_q": True,
                "pillar3_bridge_exact_q": True,
                "r5_negative_controls": True,
            },
            "external_cli_gates_required": list(EXTERNAL_CLI_GATES_REQUIRED),
            "external_cli_gates_executed_by_script": False,
        }
        v_live = {
            "verification_scope": {
                "lean_verification_mode": "live_lean",
                "lean_static_verified": True,
                "leanchecker_fresh_executed": True,
                "live_lean_verified_by_this_run": True,
                "live_lean_exit_codes": {"lake_build": 0, "leanchecker_fresh": 0, "verify_axioms": 0},
                "gate_verification_scope": json.loads(json.dumps(base_gscope)),
            }
        }
        v_static = {
            "verification_scope": {
                "lean_verification_mode": "static_lean",
                "lean_static_verified": True,
                "leanchecker_fresh_executed": False,
                "live_lean_verified_by_this_run": False,
                "live_lean_exit_codes": None,
                "gate_verification_scope": json.loads(json.dumps(base_gscope)),
            }
        }
        v_static["verification_scope"]["gate_verification_scope"]["in_script_checks"]["lean_live_kernel_and_leanchecker"] = False
        gate_verification_scope(v_live, "live_lean")
        gate_verification_scope(v_static, "static_lean")
        with self.assertRaisesRegex(ValueError, "SCOPE_MODE_MISMATCH"):
            gate_verification_scope(v_live, "static_lean")
        with self.assertRaisesRegex(ValueError, "SCOPE_MODE_MISMATCH"):
            gate_verification_scope(v_static, "live_lean")

        for sc_bad, m_arg, pat in (
            ({}, "bad_mode", "SCOPE_INVALID_MODE"),
            ({"verification_scope": None}, "static_lean", "SCOPE_MISSING"),
            ({"verification_scope": {"lean_verification_mode": "other"}}, "static_lean", "SCOPE_RECORDED_MODE"),
            ({"verification_scope": {"lean_verification_mode": "static_lean", "lean_static_verified": False, "gate_verification_scope": base_gscope}}, "static_lean", "SCOPE_STATIC_FLAG"),
        ):
            with self.assertRaisesRegex(ValueError, pat):
                gate_verification_scope(sc_bad, m_arg)

        for mut_fn, m_arg, pat in (
            (lambda s: _set_key(s, "gate_verification_scope", None), "live_lean", "SCOPE_GATE_SCOPE_MISSING"),
            (lambda s: _set_key(s["gate_verification_scope"], "in_script_checks", None), "live_lean", "SCOPE_IN_SCRIPT_MISSING"),
            (lambda s: _set_key(s["gate_verification_scope"]["in_script_checks"], "r5_negative_controls", False), "live_lean", "SCOPE_IN_SCRIPT_FLAG"),
            (lambda s: _set_key(s["gate_verification_scope"], "external_cli_gates_required", []), "live_lean", "SCOPE_EXTERNAL_GATES_LIST"),
            (lambda s: _set_key(s["gate_verification_scope"], "external_cli_gates_executed_by_script", True), "live_lean", "SCOPE_EXTERNAL_EXECUTED_FLAG"),
            (lambda s: _set_key(s, "leanchecker_fresh_executed", False), "live_lean", "SCOPE_LEANCHECKER_FLAG"),
            (lambda s: _set_key(s, "live_lean_verified_by_this_run", False), "live_lean", "SCOPE_LIVE_THIS_RUN_FLAG"),
            (lambda s: _set_key(s["gate_verification_scope"]["in_script_checks"], "lean_live_kernel_and_leanchecker", False), "live_lean", "SCOPE_IN_SCRIPT_LIVE_FLAG"),
            (lambda s: _set_key(s, "live_lean_exit_codes", None), "live_lean", "SCOPE_RCS_MISSING"),
            (lambda s: _set_key(s["live_lean_exit_codes"], "lake_build", False), "live_lean", "SCOPE_LAKE_BUILD_RC"),
            (lambda s: _set_key(s["live_lean_exit_codes"], "leanchecker_fresh", 1), "live_lean", "SCOPE_LEANCHECKER_RC"),
            (lambda s: _set_key(s["live_lean_exit_codes"], "verify_axioms", 1), "live_lean", "SCOPE_VERIFY_AXIOMS_RC"),
            (lambda s: _set_key(s, "leanchecker_fresh_executed", True), "static_lean", "SCOPE_STATIC_LEANCHECKER_FLAG"),
            (lambda s: _set_key(s, "live_lean_verified_by_this_run", True), "static_lean", "SCOPE_STATIC_LIVE_FLAG"),
            (lambda s: _set_key(s, "live_lean_exit_codes", {}), "static_lean", "SCOPE_STATIC_RCS_NOT_NONE"),
            (lambda s: _set_key(s["gate_verification_scope"]["in_script_checks"], "lean_live_kernel_and_leanchecker", True), "static_lean", "SCOPE_STATIC_IN_SCRIPT_LIVE_FLAG"),
        ):
            src_v = json.loads(json.dumps(v_live if m_arg == "live_lean" else v_static))
            mut_fn(src_v["verification_scope"])
            with self.assertRaisesRegex(ValueError, pat):
                gate_verification_scope(src_v, m_arg)

        # Mode selection & CLI conflict check
        self.assertEqual(resolve_lean_mode(["--check"]), "live_lean")
        self.assertEqual(resolve_lean_mode(["--write"]), "live_lean")
        self.assertEqual(resolve_lean_mode(["--check", "--static-lean"]), "static_lean")
        self.assertEqual(resolve_lean_mode([]), "static_lean")
        with self.assertRaisesRegex(ValueError, "CLI_CONFLICTING_LEAN_MODES"):
            resolve_lean_mode(["--live-lean", "--static-lean"])

        # Artifacts write/check/tamper round-trip (static_lean AND live_lean mocked runner)
        with tempfile.TemporaryDirectory() as td:
            for fn in STATIC_INPUT_FILES:
                shutil.copy2(os.path.join(BASE_DIR, fn), os.path.join(td, fn))
            expected_log = _read_text(os.path.join(td, "axiom_audit.log"))

            def ok_runner(cmd, cwd=None, env=None, text=None, capture_output=None):
                return subprocess.CompletedProcess(cmd, 0, stdout=(expected_log if "VerifyAxioms.lean" in cmd[-1] else ""), stderr="")

            # Live write & check, plus verify static check fails closed against live artifacts (never pops verification_scope!)
            live_res = run_all_gates(mode="live_lean", check_written_artifacts=True, write_artifacts=True, root=td, live_runner=ok_runner)
            self.assertEqual(live_res["verdict"], "PASS_VERIFIED_CPU_PURE_Q_ZERO_AXIOMS")
            run_all_gates(mode="live_lean", check_written_artifacts=True, write_artifacts=False, root=td, live_runner=ok_runner)
            with self.assertRaisesRegex(ValueError, "SCOPE_MODE_MISMATCH"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)

            # Static write & check round-trip
            st_res = run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=True, root=td)
            self.assertEqual(st_res["verdict"], "PASS_STATIC_ONLY_LIVE_LEAN_NOT_EXECUTED")
            run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)

            # Report tamper, CRLF, missing
            rep_p = os.path.join(td, REPORT_FILENAME)
            rep_orig = _read_bytes(rep_p)
            _write_text(rep_p, "tampered\n")
            with self.assertRaisesRegex(ValueError, "REPORT_CONTENT_MISMATCH"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(rep_p, b"a\r\n")
            with self.assertRaisesRegex(ValueError, "REPORT_CRLF"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            os.remove(rep_p)
            with self.assertRaisesRegex(ValueError, "REPORT_MISSING"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(rep_p, rep_orig)

            # Verdict tamper, CRLF, missing
            ver_p = os.path.join(td, CERT_FILENAME)
            ver_obj = json.loads(_read_text(ver_p))
            ver_tampered = json.loads(json.dumps(ver_obj))
            ver_tampered["verdict"] = "TAMPERED"
            _write_text(ver_p, json.dumps(ver_tampered))
            with self.assertRaisesRegex(ValueError, "VERDICT_CONTENT_MISMATCH"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            _write_bytes(ver_p, b"{}\r\n")
            with self.assertRaisesRegex(ValueError, "VERDICT_CRLF"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)
            os.remove(ver_p)
            with self.assertRaisesRegex(ValueError, "VERDICT_MISSING"):
                run_all_gates(mode="static_lean", check_written_artifacts=True, write_artifacts=False, root=td)


def resolve_lean_mode(args):
    has_live = "--live-lean" in args
    has_static = "--static-lean" in args
    require_ok(not (has_live and has_static), "CLI_CONFLICTING_LEAN_MODES")
    if has_static:
        return "static_lean"
    if has_live or "--write" in args or "--check" in args:
        return "live_lean"
    return "static_lean"


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    if "--test" in args:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestStronglyPolyLPAndParity)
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
