#!/usr/bin/env python3
"""Verify or regenerate the exact arithmetic bundle."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
import ast
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
from tempfile import NamedTemporaryFile, TemporaryDirectory


PRIMARY = "verify_cmi_dales_zelazko.py"
ORACLE = "independent_oracle.py"
MUTATION = "mutate_cmi_dales_zelazko.py"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
GENERATED = {CERTIFICATE, RECEIPT, MANIFEST}
FILES = tuple(sorted({"README.md", "MANUSCRIPT.md", PRIMARY, ORACLE, MUTATION,
                      "verify_bundle.py"} | GENERATED))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))

IMPORTS = {"argparse", "ast", "copy", "fractions", "hashlib", "json",
           "os", "pathlib", "re", "stat", "subprocess", "sys", "tempfile"}
FORBIDDEN_NAMES = {"float", "complex", "pow", "eval", "exec", "compile", "__import__",
                   "breakpoint", "math", "cmath", "Decimal"}
FORBIDDEN_ATTRIBUTES = FORBIDDEN_NAMES | {
    "sqrt", "cbrt", "log", "log2", "log10", "exp", "exp2", "fpow",
    "__pow__", "__rpow__", "__truediv__", "__rtruediv__", "__float__", "float_info",
}


class Refusal(Exception):
    """A bundle check failed."""


def need(condition, label):
    if not condition:
        raise Refusal(label)


def checked_root(path):
    candidate = path if path.is_absolute() else Path.cwd().joinpath(path)
    component = Path(candidate.anchor)
    for part in candidate.parts[1:]:
        component = component.joinpath(part)
        info = os.lstat(component)
        need(not stat.S_ISLNK(info.st_mode), "symlinked root path")
        need(stat.S_ISDIR(info.st_mode), "root path must be a directory")
    return candidate.resolve(strict=True)


def temporary_parent(root):
    path = Path(os.environ.get("TMPDIR", "/tmp")).resolve(strict=True)
    need(path != root and root not in path.parents, "TMPDIR must be outside the bundle")
    need(path.is_dir(), "TMPDIR must name a directory")
    return path


def inventory(root, write=False):
    found = set()
    for entry in root.iterdir():
        name = entry.name
        found.add(name)
        need(name in FILES, "unlisted entry " + name)
        need(stat.S_ISREG(os.lstat(entry).st_mode), "nonregular entry " + name)
    required = set(FILES) - GENERATED if write else set(FILES)
    need(required <= found, "missing entries " + ", ".join(sorted(required - found)))


def exactness(path):
    for node in ast.walk(ast.parse(path.read_bytes(), filename=path.name)):
        defect = None
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            defect = "inexact literal"
        elif isinstance(node, ast.Assert):
            defect = "assert statement"
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            if isinstance(node.op, ast.Div) and isinstance(node, ast.BinOp):
                left_int = (isinstance(node.left, ast.Constant)
                            and type(node.left.value) is int)
                right_int = (isinstance(node.right, ast.Constant)
                             and type(node.right.value) is int)
                if left_int and right_int:
                    defect = "integer true division produces float"
            elif isinstance(node.op, ast.Pow):
                operand = node.right if isinstance(node, ast.BinOp) else node.value
                if not (isinstance(operand, ast.Constant)
                        and type(operand.value) is int and operand.value >= 0):
                    defect = "exponent must be a nonnegative integer literal"
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            defect = "forbidden name " + node.id
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_ATTRIBUTES:
            defect = "forbidden attribute " + node.attr
        elif isinstance(node, ast.Import):
            if any(entry.name not in IMPORTS for entry in node.names):
                defect = "import outside the standard library allowlist"
        elif isinstance(node, ast.ImportFrom):
            if node.level or node.module not in IMPORTS or any(entry.name == "*" for entry in node.names):
                defect = "import outside the standard library allowlist"
        if defect is not None:
            raise Refusal(f"exactness {path.name}:{node.lineno}: {defect}")


def digest(data):
    return sha256(data).hexdigest()


def manifest_bytes(root):
    return "".join(f"{digest(root.joinpath(name).read_bytes())}  {name}\n"
                   for name in FILES if name != MANIFEST).encode("ascii")


def json_bytes(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def execute(root, temp, mode, component, *args):
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "TMPDIR": str(temp)}
    timeout = None if component == MUTATION else 120
    result = subprocess.run([sys.executable, *mode, str(root.joinpath(component)), *map(str, args)],
                            cwd=root, env=env, capture_output=True, check=False, timeout=timeout)
    need(result.returncode == 0 and not result.stderr,
         f"{component} {' '.join(mode)} exit={result.returncode}: "
         f"{result.stdout.decode(errors='replace')}{result.stderr.decode(errors='replace')}")
    return result.stdout


def component_results(root, temp, certificate):
    baseline = None
    for mode in MODES:
        output = {
            PRIMARY: execute(root, temp, mode, PRIMARY, "--check", "--certificate", certificate),
            ORACLE: execute(root, temp, mode, ORACLE, "--certificate", certificate),
            MUTATION: execute(root, temp, mode, MUTATION, "--root", root, "--certificate", certificate),
        }
        if baseline is None:
            baseline = output
        else:
            need(output == baseline, "component stdout differs by Python mode")
    counts = {}
    for component, role in ((PRIMARY, b"primary"), (ORACLE, b"oracle")):
        match = re.fullmatch(rb"PASS " + role + rb" checks=([1-9][0-9]*)\n", baseline[component])
        need(match is not None, "component result format " + component)
        counts[role.decode()] = int(match[1])
    fields = ("primary_math_mutants", "oracle_math_mutants", "certificate_mutants",
              "crash_controls", "crash_processes", "crash_as_kill", "wrong_scorer")
    pattern = rb"PASS mutation " + b" ".join(key.encode() + rb"=([0-9]+)" for key in fields) + rb"\n"
    match = re.fullmatch(pattern, baseline[MUTATION])
    need(match is not None, "mutation result format")
    mutations = dict(zip(fields, map(int, match.groups())))
    need(mutations["crash_as_kill"] == 0, "a crash was counted as a mutation kill")
    need(mutations["wrong_scorer"] == 0, "a mutant was refused by the wrong check")
    need(mutations["primary_math_mutants"] >= 30 and mutations["oracle_math_mutants"] >= 15
         and mutations["certificate_mutants"] >= 14 and mutations["crash_controls"] >= 6
         and mutations["crash_processes"] == 2 * mutations["crash_controls"],
         "mutation coverage")
    return {
        "format": 1, "files": list(FILES), "checks": counts, "mutations": mutations,
        "python_modes": [" ".join(mode) for mode in MODES],
        "component_stdout_sha256": {name: digest(raw) for name, raw in baseline.items()},
        "arithmetic_sources_scanned": sum(name.endswith(".py") for name in FILES),
    }


def atomic_bytes(path, blob):
    name = None
    try:
        with NamedTemporaryFile(dir=path.parent, prefix=".verify-", delete=False) as stage:
            name = Path(stage.name)
            stage.write(blob)
        name.chmod(0o644)
        os.replace(name, path)
    finally:
        if name is not None:
            name.unlink(missing_ok=True)


def verify(root, temp, write):
    inventory(root, write)
    if not write:
        need(root.joinpath(MANIFEST).read_bytes() == manifest_bytes(root), "binary manifest mismatch")
    for name in FILES:
        if name.endswith(".py"):
            exactness(root.joinpath(name))
    certificate = root.joinpath(CERTIFICATE)
    if write:
        with TemporaryDirectory(prefix="cmi-dz-seal-", dir=temp) as folder:
            candidate = Path(folder).joinpath(CERTIFICATE)
            execute(root, temp, MODES[0], PRIMARY, "--write", "--certificate", candidate)
            report = component_results(root, temp, candidate)
            atomic_bytes(certificate, candidate.read_bytes())
        atomic_bytes(root.joinpath(RECEIPT), json_bytes(report))
        atomic_bytes(root.joinpath(MANIFEST), manifest_bytes(root))
        inventory(root)
        need(root.joinpath(MANIFEST).read_bytes() == manifest_bytes(root), "seal failed")
    else:
        report = component_results(root, temp, certificate)
        need(root.joinpath(RECEIPT).read_bytes() == json_bytes(report), "bundle receipt mismatch")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    parser.add_argument("--root", type=Path, default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
        parent = temporary_parent(root)
        report = verify(root, parent, args.write)
    except (Refusal, OSError, SyntaxError, subprocess.TimeoutExpired) as error:
        print(f"REFUSED bundle: {error}", file=sys.stderr)
        return 2
    print(f"PASS bundle files={len(report['files'])} "
          f"primary={report['checks']['primary']} oracle={report['checks']['oracle']}")
    print("PASS " + " ".join(f"{key}={value}" for key, value in report["mutations"].items()))
    print(f"PASS exactness_sources={report['arithmetic_sources_scanned']} python_modes={len(MODES)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
