#!/usr/bin/env python3
"""Run kind-pinned F0-D1 faults and their clean twins for Aletheia #171-#175."""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import re
from string import punctuation
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Callable
from unittest.mock import patch

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import f0d1_counterfactual_grader as grader
import f0d1_exact_verifier as exact
from f0d1_exact_verifier import Claim, ErrorCode as Code, Frames, VerificationError, require


ISSUES = (171, 172, 173, 174, 175)
ROOT = HERE.parent
HOST_PATH = re.compile(r"/" r"Users/|/" r"home/|[A-Za-z]:\\+" r"Users\\+")
ADVERSE = re.compile(
    r"(?<!\w)(?:FALSIFIED|FAIL(?:ED)?|REFUTED|DISPROVED|DISPROVEN|INCORRECT|NOT[_\s]+SHOWN|"
    r"(?:(?:HAS|IS)[_\s]+)?NOT[_\s]+(?:(?:YET|BEEN)[_\s]+)?(?:VERIFIED|PASS(?:ED)?|PROVED|OK)|"
    r"PARTIAL|FRAGILE|VIOLATED|UNKNOWN|PENDING|REJECTED|BROKEN|INVALID|UNVERIFIED|ERROR)(?!\w)",
    re.IGNORECASE,
)
NEGATIVE_PROSE = re.compile(
    r"(?<!\w)(?:TODO|TBD|FIXME|UNVERIFIED|NOT[_\s]+YET[_\s]+VERIFIED|FALSIFIED|PLACEHOLDER|WORK[_\s]+IN[_\s]+PROGRESS)(?!\w)",
    re.IGNORECASE,
)
SUCCESS = re.compile(r"(?:VERIFIED|PASS(?:ED)?)", re.IGNORECASE)
TOKEN = re.compile(r"\\[" + re.escape(punctuation) + r"]|\x60+|.")
SEPARATOR = re.compile(r":?-+:?")
AUDIT_HEADER = "| ID | Result | Evidence |\n| --- | --- | --- |\n"
CLEAN_AUDIT = AUDIT_HEADER + "| F0-D1 | VERIFIED | `2|1` |\n"
EXPECTED_PYTHON_ENTRIES = frozenset({
    "README.md",
    "f0d1_counterfactual_grader.py",
    "f0d1_exact_verifier.py",
    "f0d1_fault_suite.py",
    "vendor",
    "verdict_f0d1_fugacity.json",
    "verify_all.sh",
})
PINNED_DOCS_AND_AUDITS = {
    "README.md": "fce9e91b9e57d31cac0bd74f7874018fc2d98100a2708c8e981b8d2ccf33b4bf",
    "python/README.md": "24bf0ced2271465982deeea80583407ac9ef4c63599c869e9011c2b2f15953e3",
    "lean/CheckSignatures.lean": "4cc226cd4286aba34746869edcf66945de93b72dc5bdfd8bd1ba27656531cd0c",
    "lean/TaletskiiFugacity.lean": "12cfd416a98c33ad8ba33854e2d5dbcd02c041b20f8af72e7c6a4e998c1a8fc3",
    "lean/TaletskiiFugacity/Branches.lean": "473ad0c3da6bf39ada6f6426cf7ab5782d076b4a8f7b7bbbe3616a10508cbbca",
    "lean/TaletskiiFugacity/Certificates.lean": "3d2a1b2521d8a5310f4fd868d7e0caef78960b772ed6772a9fe6d6213d8be761",
    "lean/TaletskiiFugacity/Graph.lean": "f01e30348c706da1312e5d7194b73f04736802d385e14c6102f692f8c96d9e94",
    "lean/TaletskiiFugacity/Induction.lean": "7324d4d0632d9f67f779261f3c16f336a2292c807d8edc8e3a0e21c163cf39a8",
    "lean/TaletskiiFugacity/LocalScalars.lean": "216941fd70ff5e9f8b02658998ed187e633f189b050a2f0eb1ee478f8dc6871d",
    "lean/TaletskiiFugacity/Main.lean": "6690df4bd187e6f11ae88363959c5a8bec94e85ae2bada6548735ea38fb8a742",
    "lean/TaletskiiFugacity/OrderedRing.lean": "0843310fec51b2a83a8fb4037b8e371919fe0b7062e1d25c900ad56a4b0bda6f",
    "lean/TaletskiiFugacity/Packed.lean": "b7f802c5dbd5159fa6838c78f6337b0f270b5f61cd749d1f3aa99fb0ada22924",
    "lean/TaletskiiFugacity/PolyCert.lean": "8b073ff7ca1e1fa4fc4390565e058cf7743f9cf0e056f865703e47c4aedab154",
    "lean/TaletskiiFugacity/RationalModel.lean": "78b2d1bcb1df0487235e7b9e9b15c3bef134640d0f51c33f515da4079c81ad69",
    "lean/lake-manifest.json": "bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2",
    "lean/lakefile.toml": "643e2da8e8c1c17a1044324e78081cbd6b66e3daf50fd1cbc2b003325e8d53c8",
    "lean/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lean/taletskii_axioms_receipt.txt": "98de30127a3f73ab941cc001b1309e8bb1589ec39d7984f8e90b7e7a2830b59d",
}
EXPECTED_AST_DIV_POW_COUNTS = {
    "f0d1_exact_verifier.py": (20, 97),
    "f0d1_counterfactual_grader.py": (9, 9),
    "f0d1_fault_suite.py": (14, 2),
}
README_CLAIMS = (
    "6 * lambda^3 <= 5 * lambda + 2",
    "[(11/5)^(1/4), sqrt(3/2)]",
    "lambda * x",
    "37 coarse rows and 12 refined rows",
    "256 polynomials",
    "336,535 labelled cases",
    "9,587 directly enumerated cases",
    "11 SHA-256 pins",
    "23,896 frames",
    "77 faults and 77 clean twins across 41 error codes",
    "1.000000000000",
    "never rewrites the verdict",
    "checked read-only",
)
ROOT_README_CLAIMS = (
    "fugacity_phase_boundary_iff",
    "unit_exchange_interval_iff",
    "6 * lam^3 <= 5 * lam + 2",
    "1069983 / 10^6 < lam_c < 1069984 / 10^6",
    "[(11/5)^(1/4), sqrt(3/2)]",
    "334",
    "80",
    "1,331",
    "336,535",
    "77",
    "41",
    "1.000000000000",
)
READONLY_FORBIDDEN_ATTRS = frozenset({
    "write_bytes", "write_text", "unlink", "rename", "mkdir", "rmdir",
    "touch", "symlink_to", "hardlink_to", "chmod", "open",
})
READONLY_FORBIDDEN_NAMES = frozenset({"open", "link", "symlink"})
AXIOM_ZERO_LINE = re.compile(r"^'([^']+)' does not depend on any axioms$")
AXIOM_LIST_LINE = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})
REQUIRED_ZERO_AXIOM_THEOREMS = frozenset({
    "Taletskii.critical_fugacity_bracket",
    "Taletskii.unit_checks",
    "Taletskii.sqrt_refinedRows",
    "Taletskii.cube_refinedRows",
    "Taletskii.branch_crossover",
    "Taletskii.sqrt_checks_two",
    "Taletskii.cube_checks_low",
    "Taletskii.cube_checks_high",
})


def _literal_int(node: ast.AST) -> bool:
    while isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        node = node.operand
    return isinstance(node, ast.Constant) and type(node.value) is int


def _literal_int_value(node: ast.AST) -> int | None:
    sign = 1
    while isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        if isinstance(node.op, ast.USub):
            sign = -sign
        node = node.operand
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return sign * node.value
    return None


def _is_float_type_guard(node: ast.AST, parents: dict[ast.AST, ast.AST]) -> bool:
    parent = parents.get(node)
    if isinstance(parent, ast.Tuple):
        grand = parents.get(parent)
        if (isinstance(grand, ast.Call) and isinstance(grand.func, ast.Name)
                and grand.func.id == "isinstance" and len(grand.args) == 2 and grand.args[1] is parent):
            return True
    if (isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name)
            and parent.func.id == "isinstance" and len(parent.args) == 2 and parent.args[1] is node):
        return True
    if (isinstance(parent, ast.Compare) and len(parent.ops) == 1
            and isinstance(parent.ops[0], (ast.Is, ast.IsNot))
            and len(parent.comparators) == 1 and parent.comparators[0] is node
            and isinstance(parent.left, ast.Call) and isinstance(parent.left.func, ast.Name)
            and parent.left.func.id == "type"):
        return True
    return False


def check_python_source(source: str, *, vendor_file: str = "", filename: str = "") -> None:
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError):
        raise VerificationError("invalid Python source", Code.SOURCE_HYGIENE) from None
    parents: dict[ast.AST, ast.AST] = {}
    for parent in ast.walk(tree):
        for child in ast.iter_child_nodes(parent):
            parents[child] = parent
    div_count = 0
    pow_count = 0
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), f"bare assertion on line {getattr(node, 'lineno', '?')}",
                Code.BARE_ASSERT_DETECTED)
        literal = (vendor_file != "selftest.py" and isinstance(node, ast.Constant)
                   and (type(node.value) is float or type(node.value) is complex))
        constructor = False
        if isinstance(node, ast.Call):
            target = node.func
            constructor = ((isinstance(target, ast.Name) and target.id == "float"
                            and vendor_file != "core.py")
                           or (isinstance(target, ast.Attribute) and target.attr == "float"))
            if not vendor_file and isinstance(target, ast.Name) and target.id == "pow":
                raise VerificationError(f"pow() forbidden in authored source on line {getattr(node, 'lineno', '?')}",
                                        Code.FLOAT_FORBIDDEN)
        float_alias = (not vendor_file and (
            (isinstance(node, ast.Name) and node.id in {"float", "truediv", "sqrt"}
             and not _is_float_type_guard(node, parents))
            or (isinstance(node, ast.Attribute) and node.attr in {"float", "__float__", "__truediv__", "truediv", "sqrt"})
        ))
        aug_div_pow = (not vendor_file and isinstance(node, ast.AugAssign)
                       and isinstance(node.op, (ast.Div, ast.Pow)))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            div_count += 1
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            pow_count += 1
        integer_division = (not vendor_file and isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
                            and _literal_int(node.left) and _literal_int(node.right))
        neg_power = (not vendor_file and isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
                     and (_literal_int_value(node.right) or 0) < 0)
        require(not (literal or constructor or float_alias or aug_div_pow or integer_division or neg_power),
                f"binary float source on line {getattr(node, 'lineno', '?')}", Code.FLOAT_FORBIDDEN)
    if filename in EXPECTED_AST_DIV_POW_COUNTS:
        expected_counts = EXPECTED_AST_DIV_POW_COUNTS[filename]
        require((div_count, pow_count) == expected_counts,
                f"unexpected Div/Pow count in {filename}: {(div_count, pow_count)} != {expected_counts}",
                Code.FLOAT_FORBIDDEN)


def check_readonly_python_source(source: str, label: str = "script") -> None:
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError):
        raise VerificationError(f"invalid Python source in {label}", Code.SOURCE_HYGIENE) from None
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and node.attr in READONLY_FORBIDDEN_ATTRS:
            raise VerificationError(f"write attribute .{node.attr} forbidden in read-only {label}",
                                    Code.SOURCE_HYGIENE)
        if isinstance(node, ast.Name) and node.id in READONLY_FORBIDDEN_NAMES:
            raise VerificationError(f"write symbol {node.id} forbidden in read-only {label}",
                                    Code.SOURCE_HYGIENE)


def check_python_inventory(root: Path = HERE) -> None:
    try:
        entries = list(root.iterdir())
    except OSError as exc:
        raise VerificationError(f"cannot inspect python directory: {exc.strerror}", Code.SOURCE_HYGIENE) from None
    names = {entry.name for entry in entries}
    require(names == EXPECTED_PYTHON_ENTRIES,
            f"unexpected python directory inventory: {sorted(names)}", Code.SOURCE_HYGIENE)
    for entry in entries:
        require(not entry.is_symlink(), f"symlink forbidden in python/: {entry.name}", Code.SOURCE_HYGIENE)


def check_text_bytes(raw: bytes, label: str, code: Code = Code.SOURCE_HYGIENE) -> str:
    require(b"\r" not in raw and raw.endswith(b"\n"), f"{label} requires LF and a trailing newline", code)
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        raise VerificationError(f"invalid UTF-8 in {label}", code) from None
    require(HOST_PATH.search(text) is None and "\u2028" not in text and "\u2029" not in text,
            f"host path or invalid line separator in {label}", code)
    return text


def check_python_readme_bytes(raw: bytes, *, expected_sha256: str | None = PINNED_DOCS_AND_AUDITS["python/README.md"]) -> None:
    text = check_text_bytes(raw, "python/README.md", Code.README_INTEGRITY_FAILED)
    require(NEGATIVE_PROSE.search(text) is None, "adverse or placeholder prose in python/README.md",
            Code.README_INTEGRITY_FAILED)
    for claim in README_CLAIMS:
        require(text.count(claim) == 1, f"README claim missing or repeated: {claim}",
                Code.README_INTEGRITY_FAILED)
    if expected_sha256 is not None:
        require(sha256(raw).hexdigest() == expected_sha256,
                "python/README.md SHA-256 digest drift", Code.README_INTEGRITY_FAILED)


def check_root_readme_bytes(raw: bytes, *, expected_sha256: str | None = PINNED_DOCS_AND_AUDITS["README.md"]) -> None:
    text = check_text_bytes(raw, "README.md", Code.README_INTEGRITY_FAILED)
    require(NEGATIVE_PROSE.search(text) is None, "adverse or placeholder prose in README.md",
            Code.README_INTEGRITY_FAILED)
    for claim in ROOT_README_CLAIMS:
        require(claim in text, f"root README claim missing: {claim}", Code.README_INTEGRITY_FAILED)
    if expected_sha256 is not None:
        require(sha256(raw).hexdigest() == expected_sha256,
                "root README.md SHA-256 digest drift", Code.README_INTEGRITY_FAILED)


def check_pinned_lean_bytes(rel: str, raw: bytes) -> None:
    check_text_bytes(raw, rel, Code.SOURCE_HYGIENE)
    expected = PINNED_DOCS_AND_AUDITS[rel]
    require(sha256(raw).hexdigest() == expected, f"pinned SHA-256 digest drift for {rel}", Code.SOURCE_HYGIENE)


def check_axiom_receipt_bytes(raw: bytes, *, expected_sha256: str | None = PINNED_DOCS_AND_AUDITS["lean/taletskii_axioms_receipt.txt"]) -> None:
    text = check_text_bytes(raw, "lean/taletskii_axioms_receipt.txt", Code.SOURCE_HYGIENE)
    lines = text.splitlines()
    seen: set[str] = set()
    zero_names: set[str] = set()
    for line in lines:
        m0 = AXIOM_ZERO_LINE.fullmatch(line)
        if m0:
            name = m0.group(1)
            require(name not in seen, f"duplicate theorem in axiom receipt: {name}", Code.SOURCE_HYGIENE)
            seen.add(name)
            zero_names.add(name)
            continue
        m1 = AXIOM_LIST_LINE.fullmatch(line)
        require(m1 is not None, f"unrecognized axiom receipt line: {line}", Code.SOURCE_HYGIENE)
        name = m1.group(1)
        require(name not in seen, f"duplicate theorem in axiom receipt: {name}", Code.SOURCE_HYGIENE)
        seen.add(name)
        axioms = [item.strip() for item in m1.group(2).split(",") if item.strip()]
        require(bool(axioms) and all(ax in ALLOWED_LEAN_AXIOMS for ax in axioms),
                f"disallowed axiom in receipt for {name}: {axioms}", Code.SOURCE_HYGIENE)
    require(len(seen) == 334, f"expected 334 distinct axiom receipt lines, got {len(seen)}", Code.SOURCE_HYGIENE)
    require(len(zero_names) == 80 and REQUIRED_ZERO_AXIOM_THEOREMS.issubset(zero_names),
            f"unexpected zero-axiom receipt count or targets: {len(zero_names)}", Code.SOURCE_HYGIENE)
    if expected_sha256 is not None:
        require(sha256(raw).hexdigest() == expected_sha256,
                "axiom receipt SHA-256 digest drift", Code.SOURCE_HYGIENE)


def check_sources() -> dict[str, int]:
    check_python_inventory()
    require(not tuple(HERE.rglob("__pycache__")) and not tuple(HERE.rglob("*.pyc")),
            "bytecode cache present", Code.SOURCE_HYGIENE)
    vendor_root = HERE / "vendor"
    require(vendor_root.is_dir() and not vendor_root.is_symlink(),
            "missing or symlinked python/vendor directory", Code.SOURCE_HYGIENE)
    expected_vendor = {f"counterfactual_harness/{name}": digest for name, digest in grader.HELPER_PINS.items()}
    found_vendor = {}
    for item in sorted(vendor_root.rglob("*")):
        require(not item.is_symlink(), f"symlink forbidden in python/vendor/: {item}", Code.SOURCE_HYGIENE)
        if item.is_file():
            found_vendor[item.relative_to(vendor_root).as_posix()] = item
    require(set(found_vendor) == set(expected_vendor),
            f"python/vendor/ file inventory mismatch: {sorted(found_vendor)}", Code.SOURCE_HYGIENE)
    authored = sorted(path for path in HERE.rglob("*") if path.is_file()
                      and grader.HELPERS not in path.parents and path.suffix in {".py", ".sh", ".md", ".json"})
    vendored = sorted(grader.HELPERS / name for name in grader.HELPER_PINS)
    for path in authored + vendored:
        source = check_text_bytes(path.read_bytes(), path.name)
        if path.suffix == ".py":
            is_vendor = path.parent == grader.HELPERS
            check_python_source(source, vendor_file=path.name if is_vendor else "",
                                filename="" if is_vendor else path.name)
            if path.name in {"f0d1_exact_verifier.py", "f0d1_counterfactual_grader.py"}:
                check_readonly_python_source(source, path.name)
    check_root_readme_bytes((ROOT / "README.md").read_bytes())
    lean_root = ROOT / "lean"
    require(lean_root.is_dir() and not lean_root.is_symlink(),
            "missing or symlinked lean directory", Code.SOURCE_HYGIENE)
    expected_lean = {rel.removeprefix("lean/"): digest
                     for rel, digest in PINNED_DOCS_AND_AUDITS.items() if rel.startswith("lean/")}
    found_lean = {}
    for item in sorted(lean_root.rglob("*")):
        if ".lake" in item.relative_to(lean_root).parts:
            continue
        require(not item.is_symlink(), f"symlink forbidden in lean/: {item}", Code.SOURCE_HYGIENE)
        if item.is_file():
            found_lean[item.relative_to(lean_root).as_posix()] = item
    require(set(found_lean) == set(expected_lean),
            f"lean/ file inventory mismatch: {sorted(found_lean)}", Code.SOURCE_HYGIENE)
    for rel_lean in sorted(expected_lean):
        rel = f"lean/{rel_lean}"
        raw = found_lean[rel_lean].read_bytes()
        if rel == "lean/taletskii_axioms_receipt.txt":
            check_axiom_receipt_bytes(raw)
        else:
            check_pinned_lean_bytes(rel, raw)
    return {"python_files": sum(path.suffix == ".py" for path in authored + vendored),
            "files": len(authored) + len(vendored),
            "pinned_docs_and_audits": len(PINNED_DOCS_AND_AUDITS)}


def _markdown_cells(line: str) -> tuple[str, ...]:
    source = line.strip()
    if not source.startswith("|"):
        return ()
    fields, field = [], []
    span = 0
    for token in TOKEN.findall(source[1:]):
        if token.startswith("`"):
            if span == 0 or span == len(token):
                span = 0 if span else len(token)
        if token == "|" and not span:
            fields.append("".join(field).strip())
            field.clear()
        else:
            field.append(token[1:] if len(token) == 2 and token.startswith("\\") else token)
    require(span == 0, "unterminated code span in audit row", Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
    if field or not source.endswith("|"):
        fields.append("".join(field).strip())
    return tuple(fields)


def _plain(text: str) -> str:
    text = text.replace("&nbsp;", " ").replace("\u00a0", " ")
    for zw in ("\u200b", "\u200c", "\u200d", "\ufeff"):
        text = text.replace(zw, "")
    text = re.sub(r"\\([" + re.escape(punctuation) + "])", r"\1", text)
    return text.strip().strip("`*_").strip().replace("*", "").replace("`", "")


def accept_audit(text: str) -> tuple[tuple[str, ...], ...]:
    rows = []
    width = None
    for number, line in enumerate(text.splitlines(), 1):
        cells = _markdown_cells(line)
        prose_or_cells = cells or (line,)
        normalized = tuple(_plain(cell) for cell in prose_or_cells)
        require(not any(ADVERSE.search(cell) for cell in normalized),
                f"adverse audit verdict on line {number}", Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
        if not cells or all(SEPARATOR.fullmatch(cell) for cell in cells):
            continue
        if len(cells) >= 2 and normalized[0].casefold() in {"id", "audit id", "claim id"}:
            require(width is None and not rows, f"repeated or misplaced audit header on line {number}",
                    Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
            width = len(cells)
            continue
        require(len(cells) >= 2 and (width is None or len(cells) == width) and bool(normalized[0])
                and SUCCESS.fullmatch(normalized[1]) is not None,
                f"invalid claim or result on audit line {number}", Code.COMPOUND_FALSIFIED_AUDIT_PARSE)
        rows.append(cells)
    require(bool(rows), "no audit records", Code.CS33_NO_INPUT)
    return tuple(rows)


def _check_audit_cli(text: str, expected: Code | None = None) -> None:
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-" + "O"*sys.flags.optimize)
    if "error" in sys.warnoptions:
        flags.extend(("-W", "error"))
    child = subprocess.run([sys.executable, *flags, str(Path(__file__).resolve()), "--audit"],
                           input=text.encode("utf-8"), capture_output=True, check=False)
    if expected is None:
        rows = accept_audit(text)
        require(child.returncode == 0 and child.stdout == f"PASS {len(rows)} audit rows\n".encode("ascii")
                and not child.stderr, "clean audit CLI failed", Code.FAULT_SUITE_FAILURE)
    else:
        code = 2 if expected is Code.CS33_NO_INPUT else 1
        require(child.returncode == code and not child.stdout
                and child.stderr.startswith(expected.value.encode("ascii") + b":"),
                "audit CLI returned wrong exit or kind", Code.FAULT_SUITE_FAILURE)
        accept_audit(text)


class _BrokenHardZeroHarness:
    """Keep the pinned harness gate results while returning the ungated score."""

    def __init__(self, inner):
        self.inner = inner

    def grade_verdict(self, verdict: dict) -> dict:
        result = self.inner.grade_verdict(verdict)
        if not result["all_gates_passed"]:
            result["final_score"] = result["ungated_score"]
        return result


def check_hard_zero(harness, verdict: dict) -> None:
    drops = dict(verdict["gates"]["equivariance"]["perturbed_scores"])
    drops[grader.PERTURBATIONS[0]] = "0"
    mutations = {
        "decoy_collapse": ("decoy_score", "1"),
        "equivariance": ("perturbed_scores", drops),
        "positive_control": ("control_score", "0"),
        "frame_parity": ("actual_count", verdict["gates"]["frame_parity"]["actual_count"] - 1),
    }
    for gate, (field, value) in mutations.items():
        broken = deepcopy(verdict)
        broken["gates"][gate][field] = value
        result = harness.grade_verdict(broken)
        require(not result["gates"][gate]["passed"] and not result["all_gates_passed"]
                and result["ungated_score"] == "1.000000000000" and result["final_score"] == "0.000000000000",
                f"failed {gate} did not hard-zero final score", Code.HARNESS_HARD_ZERO_BROKEN)


def _check_pin_copy(tamper: bool) -> None:
    with TemporaryDirectory(prefix="f0d1-pin-test-") as directory:
        root = Path(directory)
        for name in grader.HELPER_PINS:
            data = (grader.HELPERS / name).read_bytes()
            (root / name).write_bytes(data + b"\n" if tamper and name == "gates.py" else data)
        grader.verify_helpers(root)


def _check_inventory_copy(extra: bool) -> None:
    with TemporaryDirectory(prefix="f0d1-inv-test-") as directory:
        root = Path(directory)
        for name in EXPECTED_PYTHON_ENTRIES:
            if name == "vendor":
                (root / name).mkdir()
            else:
                (root / name).write_bytes(b"")
        if extra:
            (root / "rogue.json").write_bytes(b"{}\n")
        check_python_inventory(root)


def _equivariance(baseline: dict, corrupt_idx: int | None) -> None:
    changed = deepcopy(baseline)
    if corrupt_idx == 0:
        key = grader.PERTURBATIONS[0]
        cap_sum, values = changed[key]
        f, independent = values[0]
        changed[key] = (cap_sum, ((f+1, independent), *values[1:]))
    elif corrupt_idx == 1:
        key = grader.PERTURBATIONS[1]
        cap_sum, values = changed[key]
        f, independent = values[0]
        changed[key] = (cap_sum, ((f+1, independent), *values[1:]))
    elif corrupt_idx == 2:
        key = grader.PERTURBATIONS[2]
        changed[key] = (changed[key][0] + 1, *changed[key][1:])
    elif corrupt_idx == 3:
        key = grader.PERTURBATIONS[3]
        coeffs, values = changed[key]
        changed[key] = (coeffs, (values[0] + 1, *values[1:]))
    grader.check_equivariance_scores(grader.equivariance_scores(changed, Frames()))


def _grade_field(harness, verdict: dict, gate: str, field: str, value: object) -> None:
    changed = deepcopy(verdict)
    changed["gates"][gate][field] = value
    grader.grade_authored_verdict(harness, changed)


def _identity_relabel(baseline: dict) -> None:
    with patch.object(exact.Graph, "relabel", return_value=exact.NECESSITY_GRAPH):
        _equivariance(baseline, None)


def _substitute_census(name: str, factory: Callable, witness: exact.CensusWitness) -> dict:
    original = getattr(exact, name)
    with patch.object(exact, name, factory(original)):
        return exact.verify_census(witness, Frames())


def _drop_represented_count(original):
    def count(n, *args):
        labelled, classes, graphs = original(n, *args)
        return (labelled-1, classes, graphs) if n == 5 else (labelled, classes, graphs)
    return count


def _drop_direct_count(original):
    def count(n, *args):
        return original(n, *args) - (n == 4)
    return count


def _wrong_orbit_weight(original):
    def orbits(n):
        for graph, size in original(n):
            yield graph, size + (n == 5 and graph.edges == 0)
    return orbits


def _allow_forbidden_subsets(original):
    def masks(graph):
        allowed, sizes, independent, degrees = original(graph)
        if graph == exact.K1:
            allowed[0][3] = 3
        return allowed, sizes, independent, degrees
    return masks


def _old_inequality(rows: tuple[exact.Certificate, ...]):
    buggy, _, reduced = exact.cube_bug_margins(exact.BUG_POINT)
    with patch.object(exact, "cube_bug_margins", return_value=(buggy, buggy, reduced)):
        exact.verify_claim(Claim.MOBIUS, exact.MobiusCertWitness(rows), Frames())


def _bad_crossover(rows: tuple[exact.Certificate, ...]):
    orig = exact.check_crossover
    with patch.object(exact, "check_crossover", lambda: orig(square_top=Q(123, 100))):
        exact.verify_claim(Claim.MOBIUS, exact.MobiusCertWitness(rows), Frames())


def _bad_square_clique(rows: tuple[exact.Certificate, ...]):
    orig = exact.check_square_clique
    with patch.object(exact, "check_square_clique", lambda: orig(exact.Poly((0, 2, 5, 0, -5)))):
        exact.verify_claim(Claim.MOBIUS, exact.MobiusCertWitness(rows), Frames())


@dataclass(frozen=True)
class Fault:
    issue: int
    name: str
    code: Code
    planted: Callable[[], object]
    twin: Callable[[], object]


def fault_cases(harness, verdict: dict, baseline: dict) -> tuple[Fault, ...]:
    rows = exact.certificates()
    sample = next(row for row in rows if row.label == ("cube", "clique", 2))
    square_z = next(row for row in rows if row.label == ("square", "z", 2, 3, 1))
    split = next(row for row in rows if row.key[0] == "split_y")
    altered_split = tuple(replace(row, interval=(Q(111, 100), Q(6, 5))) if row == split else row for row in rows)
    obstruction = exact.NecessityWitness()
    bad_edges = ((0, 4), *obstruction.graph.edge_list()[1:])
    unit = exact.UnitIntervalWitness(rows)
    two_branch = exact.TwoBranchWitness()
    census = exact.CensusWitness()
    raw = harness.canonical_json(verdict).encode("ascii")
    readme = (HERE / "README.md").read_bytes()
    root_readme = (ROOT / "README.md").read_bytes()
    check_sigs = (ROOT / "lean/CheckSignatures.lean").read_bytes()
    axiom_receipt = (ROOT / "lean/taletskii_axioms_receipt.txt").read_bytes()
    equiv_gate = verdict["gates"]["equivariance"]
    missing = {name: score for name, score in equiv_gate["perturbed_scores"].items()
               if name != grader.PERTURBATIONS[0]}
    drifted_frames = dict(grader.EXPECTED_FRAMES)
    drifted_frames["unit_mobius"] -= 1
    drifted_frames["square_mobius"] += 1

    def verify(witness: object, claim: Claim) -> object:
        return exact.verify_claim(claim, witness, Frames())

    def verify_sample(certificate: exact.Certificate = sample) -> object:
        return exact.certify(certificate, Frames())

    def clean_grade() -> dict:
        return grader.grade_authored_verdict(harness, verdict)

    def check_source(source: str) -> None:
        check_python_source(source + "\n")

    def census_clean() -> object:
        return verify(census, Claim.CENSUS)

    def clean_unit() -> object:
        return exact.verify_unit_endpoints(unit, Frames())

    def clean_obstruction() -> object:
        return verify(obstruction, Claim.NECESSITY)

    def gate(name: str, field: str, value: object) -> None:
        _grade_field(harness, verdict, name, field, value)

    def check_partition(expected: tuple[Q, Q]) -> object:
        return exact.check_partition(exact.K4, (2, 2, 2, 2), Q(1), expected)

    faults = [
        Fault(171, "noninteger_poly", Code.INVALID_POLYNOMIAL,
              lambda: exact.Poly((1, Q(1, 2))), lambda: exact.Poly((1, 2))),
        Fault(171, "mobius_reversed_interval", Code.INVALID_INTERVAL,
              lambda: exact.mobius_clear(sample.polynomial, *sample.interval[::-1]), verify_sample),
        Fault(171, "empty_mobius_coefficients", Code.MOBIUS_EMPTY,
              lambda: verify_sample(replace(sample, polynomial=exact.Poly(0))), verify_sample),
        Fault(171, "mobius_negative_coefficient", Code.MOBIUS_NEGATIVE,
              lambda: verify_sample(replace(sample, polynomial=-sample.polynomial)), verify_sample),
        Fault(171, "newton_interpolation_mismatch", Code.NEWTON_MISMATCH,
              lambda: verify_sample(replace(sample, polynomial=sample.polynomial + 1)), verify_sample),
        Fault(171, "missing_z_certificate", Code.CERTIFICATE_COVERAGE,
              lambda: verify(exact.MobiusCertWitness(tuple(row for row in rows if row != square_z)), Claim.MOBIUS),
              lambda: verify(exact.MobiusCertWitness(rows), Claim.MOBIUS)),
        Fault(171, "unrepaired_ineq2_rejected", Code.UNREPAIRED_INEQ2,
              lambda: _old_inequality(rows), lambda: verify(exact.MobiusCertWitness(rows), Claim.MOBIUS)),
        Fault(171, "cube_split_shifted", Code.CUBE_SPLIT,
              lambda: verify(exact.MobiusCertWitness(altered_split), Claim.MOBIUS),
              lambda: verify(exact.MobiusCertWitness(rows), Claim.MOBIUS)),
        Fault(171, "crossover_coverage_lost", Code.CROSSOVER,
              lambda: _bad_crossover(rows), lambda: verify(exact.MobiusCertWitness(rows), Claim.MOBIUS)),
        Fault(171, "square_k4_cubic_drift", Code.SQUARE_CLIQUE,
              lambda: _bad_square_clique(rows), lambda: verify(exact.MobiusCertWitness(rows), Claim.MOBIUS)),
        Fault(171, "graph_duplicate_edge", Code.INVALID_GRAPH,
              lambda: exact.Graph.from_edges(2, ((0, 1), (1, 0))),
              lambda: exact.Graph.from_edges(2, ((0, 1),))),
        Fault(171, "invalid_demand", Code.INVALID_DEMAND,
              lambda: exact.caps(exact.K1, (4,)), lambda: exact.caps(exact.K1, (3,))),
        Fault(171, "invalid_weight", Code.INVALID_WEIGHT,
              lambda: exact.partition_functions(exact.K1, (3,), Q(0)),
              lambda: exact.partition_functions(exact.K1, (3,), Q(1))),
        Fault(171, "partition_function_drift", Code.PARTITION_MISMATCH,
              lambda: check_partition((Q(10), Q(5))), lambda: check_partition((Q(11), Q(5)))),
        Fault(171, "census_dropped_count", Code.CENSUS_COUNT,
              lambda: _substitute_census("_compressed_order", _drop_represented_count, census), census_clean),
        Fault(171, "census_bad_orbit_weight", Code.CENSUS_ORBIT,
              lambda: _substitute_census("graph_orbits", _wrong_orbit_weight, census), census_clean),
        Fault(171, "census_direct_dropped_count", Code.CENSUS_DIRECT,
              lambda: _substitute_census("_direct_order", _drop_direct_count, census), census_clean),
        Fault(171, "census_forbidden_subset", Code.CENSUS_BOUND,
              lambda: _substitute_census("_subset_masks", _allow_forbidden_subsets, census), census_clean),
        Fault(171, "K4_uplus_2K2_polynomial_drift", Code.NECESSITY_POLYNOMIAL,
              lambda: verify(replace(obstruction, graph=exact.Graph.from_edges(8, bad_edges)), Claim.NECESSITY),
              clean_obstruction),
        Fault(171, "cubic_wrong_value", Code.NECESSITY_VALUE,
              lambda: verify(replace(obstruction, value=Q(13804, 50000000)), Claim.NECESSITY), clean_obstruction),
        Fault(171, "cubic_root_bracket_shift", Code.NECESSITY_BRACKET,
              lambda: verify(replace(obstruction, bracket=(Q(1069984, 10**6), Q(1069985, 10**6))),
                             Claim.NECESSITY), clean_obstruction),
        Fault(171, "unit_interval_lower_endpoint", Code.UNIT_LOWER_ENDPOINT,
              lambda: verify(replace(unit, bracket=(Q(1218, 1000), exact.UNIT_HIGH)), Claim.UNIT_INTERVAL),
              lambda: verify(unit, Claim.UNIT_INTERVAL)),
        Fault(171, "unit_interval_upper_endpoint", Code.UNIT_UPPER_ENDPOINT,
              lambda: verify(replace(unit, bracket=(exact.UNIT_LOW, Q(1224, 1000))), Claim.UNIT_INTERVAL),
              lambda: verify(unit, Claim.UNIT_INTERVAL)),
        Fault(171, "unit_lower_witness_changed", Code.UNIT_LOWER_ENDPOINT,
              lambda: verify(replace(unit, lower_demands=(2, 2, 2, 3)), Claim.UNIT_INTERVAL),
              lambda: verify(unit, Claim.UNIT_INTERVAL)),
        Fault(171, "unit_upper_witness_changed", Code.UNIT_UPPER_ENDPOINT,
              lambda: verify(replace(unit, upper_demands=(1, 2)), Claim.UNIT_INTERVAL),
              lambda: verify(unit, Claim.UNIT_INTERVAL)),
        Fault(171, "K1_two_branch_wrong_demand", Code.TWO_BRANCH_NECESSITY,
              lambda: verify(replace(two_branch, isolated_demand=(2,)), Claim.TWO_BRANCH),
              lambda: verify(two_branch, Claim.TWO_BRANCH)),
        Fault(172, "harness_pin_tamper", Code.HELPER_DIGEST_DRIFT,
              lambda: _check_pin_copy(True), lambda: _check_pin_copy(False)),
        Fault(172, "harness_hard_zero_enforced", Code.HARNESS_HARD_ZERO_BROKEN,
              lambda: check_hard_zero(_BrokenHardZeroHarness(harness), verdict),
              lambda: check_hard_zero(harness, verdict)),
        Fault(172, "corrupt_shipped_verdict", Code.VERDICT_DRIFT,
              lambda: grader.verify_shipped_verdict(harness, raw, raw + b" "),
              lambda: grader.verify_shipped_verdict(harness, raw)),
        Fault(172, "duplicate_verdict_key", Code.VERDICT_DRIFT,
              lambda: grader.verify_shipped_verdict(harness, raw, b'{"eps": 1,' + raw[1:]),
              lambda: grader.verify_shipped_verdict(harness, raw)),
        Fault(172, "wrong_verdict_epsilon", Code.VERDICT_SCHEMA,
              lambda: grader.grade_authored_verdict(harness, dict(verdict, eps="1/10")), clean_grade),
        Fault(172, "equivariance_broken_baseline", Code.BAD_EQUIVARIANCE,
              lambda: _equivariance(baseline, 0), lambda: _equivariance(baseline, None)),
        Fault(172, "equivariance_broken_reorder", Code.BAD_EQUIVARIANCE,
              lambda: _equivariance(baseline, 1), lambda: _equivariance(baseline, None)),
        Fault(172, "equivariance_broken_bisect", Code.BAD_EQUIVARIANCE,
              lambda: _equivariance(baseline, 2), lambda: _equivariance(baseline, None)),
        Fault(172, "equivariance_broken_rescale", Code.BAD_EQUIVARIANCE,
              lambda: _equivariance(baseline, 3), lambda: _equivariance(baseline, None)),
        Fault(172, "equivariance_missing_perturbation", Code.MISSING_EQUIVARIANCE_PERTURB,
              lambda: gate("equivariance", "perturbed_scores", missing), clean_grade),
        Fault(172, "equivariance_identity_transformation", Code.MISSING_EQUIVARIANCE_PERTURB,
              lambda: _identity_relabel(baseline), lambda: _equivariance(baseline, None)),
        Fault(172, "equivariance_vacuous_threshold", Code.VACUOUS_MAX_DROP,
              lambda: gate("equivariance", "max_drop", 1), clean_grade),
        Fault(172, "decoy_survives", Code.DECOY_SURVIVED,
              lambda: gate("decoy_collapse", "decoy_score", "1/20"), clean_grade),
        Fault(172, "positive_control_missed", Code.BAD_POSITIVE_CONTROL,
              lambda: gate("positive_control", "control_score", "0"), clean_grade),
        Fault(172, "wrong_frame_kind_same_total", Code.DROPPED_FRAME,
              lambda: grader.verify_frame_counts(drifted_frames),
              lambda: grader.verify_frame_counts(grader.EXPECTED_FRAMES)),
        Fault(172, "dropped_verdict_frame", Code.DROPPED_FRAME,
              lambda: gate("frame_parity", "actual_count", sum(grader.EXPECTED_FRAMES.values())-1), clean_grade),
        Fault(172, "python_readme_corruption", Code.README_INTEGRITY_FAILED,
              lambda: check_python_readme_bytes(readme.replace(b"336,535", b"336,534", 1)),
              lambda: check_python_readme_bytes(readme)),
        Fault(172, "root_readme_corruption", Code.README_INTEGRITY_FAILED,
              lambda: check_root_readme_bytes(root_readme.replace(b"336,535", b"336,534", 1)),
              lambda: check_root_readme_bytes(root_readme)),
        Fault(172, "root_readme_negative_prose", Code.README_INTEGRITY_FAILED,
              lambda: check_root_readme_bytes(root_readme + b"TODO: finish check\n", expected_sha256=None),
              lambda: check_root_readme_bytes(root_readme)),
        Fault(172, "grader_write_bytes_forbidden", Code.SOURCE_HYGIENE,
              lambda: check_readonly_python_source("def f(p):\n    p.write_bytes(b'x')\n", "grader"),
              lambda: check_readonly_python_source("def f(p):\n    return p.read_bytes()\n", "grader")),
        Fault(172, "check_signatures_digest_drift", Code.SOURCE_HYGIENE,
              lambda: check_pinned_lean_bytes("lean/CheckSignatures.lean", check_sigs + b"\n"),
              lambda: check_pinned_lean_bytes("lean/CheckSignatures.lean", check_sigs)),
        Fault(172, "axiom_receipt_classical_choice", Code.SOURCE_HYGIENE,
              lambda: check_axiom_receipt_bytes(
                  axiom_receipt.replace(b"[propext]", b"[propext, Classical.choice]", 1), expected_sha256=None),
              lambda: check_axiom_receipt_bytes(axiom_receipt)),
        Fault(173, "unexpected_python_entry", Code.SOURCE_HYGIENE,
              lambda: _check_inventory_copy(True), lambda: _check_inventory_copy(False)),
        Fault(173, "source_without_trailing_newline", Code.SOURCE_HYGIENE,
              lambda: check_text_bytes(b"result = 0", "fixture"),
              lambda: check_text_bytes(b"result = 0\n", "fixture")),
        Fault(173, "noncanonical_decimal_verdict", Code.VERDICT_DRIFT,
              lambda: grader.verify_shipped_verdict(
                  harness, raw, raw.replace(b'"eps": "1/20"', b'"eps": 0.05', 1)),
              lambda: grader.verify_shipped_verdict(harness, raw)),
        Fault(173, "bare_assert_detected", Code.BARE_ASSERT_DETECTED,
              lambda: check_source("assert False"), lambda: check_source("require(ok, msg, code)")),
        Fault(173, "invalid_python_syntax", Code.SOURCE_HYGIENE,
              lambda: check_source("result = ("), lambda: check_source("result = ()")),
        Fault(173, "crlf_source", Code.SOURCE_HYGIENE,
              lambda: check_text_bytes(b"result = 0\r\n", "fixture"),
              lambda: check_text_bytes(b"result = 0\n", "fixture")),
        Fault(173, "hardcoded_host_path", Code.SOURCE_HYGIENE,
              lambda: check_text_bytes(b"path = '/" b"Users/example'\n", "fixture"),
              lambda: check_text_bytes(b"path = 'example'\n", "fixture")),
    ]
    for name, source in (
        ("binary_float_literal", "x = 0.5"),
        ("binary_float_call", "x = float('0.5')"),
        ("qualified_float_call", "x = builtins.float('0.5')"),
        ("aliased_float_name", "f = float\nx = f('0.5')"),
        ("positive_int_division", "x = 1 / 2"),
        ("negative_int_division", "x = -1 / 2"),
        ("negative_int_power", "x = 2 ** -1"),
    ):
        faults.append(Fault(173, name, Code.FLOAT_FORBIDDEN,
                            lambda source=source: check_source(source), lambda: check_source("x = Q(1, 2)")))

    adverse = Code.COMPOUND_FALSIFIED_AUDIT_PARSE
    for name, text, code in (
        ("compound_falsified_audit_parse", AUDIT_HEADER + "| F0-D1 | VERIFIED | FALSIFIED |\n", adverse),
        ("escaped_pipe_falsified_audit", AUDIT_HEADER + r"| F0-D1 | VERIFIED \| **FALSIFIED** | ok |" + "\n", adverse),
        ("escaped_not_shown_audit", AUDIT_HEADER + r"| F0-D1 | VERIFIED | NOT\_SHOWN |" + "\n", adverse),
        ("empty_claim_id_audit", AUDIT_HEADER + "| | VERIFIED | ok |\n", adverse),
        ("negated_verified_audit", AUDIT_HEADER + "| F0-D1 | NOT VERIFIED | ok |\n", adverse),
        ("not_yet_verified_audit", AUDIT_HEADER + "| F0-D1 | NOT YET VERIFIED | ok |\n", adverse),
        ("bold_negated_verified_audit", AUDIT_HEADER + "| F0-D1 | NOT **VERIFIED** | ok |\n", adverse),
        ("disproved_audit", AUDIT_HEADER + "| F0-D1 | VERIFIED | disproved |\n", adverse),
        ("prose_falsified_audit", CLEAN_AUDIT + "FALSIFIED in prose.\n", adverse),
        ("cs33_no_input", "", Code.CS33_NO_INPUT),
        ("cs33_header_only", AUDIT_HEADER, Code.CS33_NO_INPUT),
    ):
        faults.append(Fault(174, name, code, lambda text=text, code=code: _check_audit_cli(text, code),
                            lambda: _check_audit_cli(CLEAN_AUDIT)))

    for own, wrong, witness in (
        (Claim.NECESSITY, Claim.MOBIUS, obstruction),
        (Claim.MOBIUS, Claim.UNIT_INTERVAL, exact.MobiusCertWitness(rows)),
        (Claim.UNIT_INTERVAL, Claim.TWO_BRANCH, unit),
        (Claim.CENSUS, Claim.NECESSITY, census),
    ):
        faults.append(Fault(175, f"{own.value}_witness_swap", Code.CLAIM_WITNESS_MISMATCH,
                            lambda wrong=wrong, witness=witness: verify(witness, wrong),
                            lambda own=own, witness=witness: verify(witness, own)))
    return tuple(faults)


def run_faults(harness, verdict: dict, baseline: dict) -> dict:
    cases = fault_cases(harness, verdict, baseline)
    require(len(cases) >= 42 and len({case.name for case in cases}) == len(cases)
            and len({case.code for case in cases}) >= 25, "fault inventory is incomplete", Code.FAULT_SUITE_FAILURE)
    killed, clean, issues = {}, [], Counter()
    for case in cases:
        try:
            case.planted()
        except VerificationError as error:
            require(error.code is case.code, f"{case.name}: expected {case.code.value}, got {error.code.value}",
                    Code.FAULT_SUITE_FAILURE)
        else:
            raise VerificationError(f"fault survived: {case.name}", Code.FAULT_SUITE_FAILURE)
        killed[case.name] = case.code.value
        try:
            case.twin()
        except VerificationError as error:
            raise VerificationError(f"clean twin failed for {case.name}: {error}", Code.FAULT_SUITE_FAILURE) from None
        clean.append(case.name)
        issues[str(case.issue)] += 1
    require(set(issues) == {str(issue) for issue in ISSUES}, "Aletheia coverage is incomplete",
            Code.FAULT_SUITE_FAILURE)
    return {"status": "PASS", "planted_faults": len(killed), "clean_twins": len(clean),
            "distinct_error_codes": len(set(killed.values())), "issues": dict(issues),
            "killed": killed, "accepted_twins": clean}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="read a Markdown audit from stdin")
    args = parser.parse_args()
    try:
        if args.audit:
            print(f"PASS {len(accept_audit(sys.stdin.read()))} audit rows")
        else:
            harness = grader.load_harness()
            syntax = check_sources()
            check_python_readme_bytes((HERE / "README.md").read_bytes())
            verdict, report, baseline = grader.run(harness)
            faults = run_faults(harness, verdict, baseline)
            print(harness.canonical_json({"fugacity": report, "source_hygiene": syntax, "faults": faults}), end="")
    except VerificationError as error:
        print(error, file=sys.stderr)
        return 2 if error.code is Code.CS33_NO_INPUT else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
