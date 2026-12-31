#!/usr/bin/env python3
"""Test mathematical rejection, certificate rejection, and crash classification."""

import argparse
import ast
import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


ENGINES = (("verify_robust_ame.py", "--pure-math"), ("independent_oracle.py", "--math"))
SOURCES = tuple(name for name, _ in ENGINES) + ("mutate_robust_ame.py", "verify_bundle.py")
CRASH_TYPES = ("OSError", "ValueError", "KeyError", "ZeroDivisionError", "TypeError", "RuntimeError")


class SuiteFailure(Exception):
    """A control did not give its expected result."""


def demand(condition, message):
    if not condition:
        raise SuiteFailure(message)


def checked_root(argument):
    candidate = Path(argument)
    if not candidate.is_absolute():
        candidate = Path.cwd().joinpath(candidate)
    prefix = Path(candidate.anchor)
    for part in candidate.parts[1:]:
        prefix = prefix.joinpath(part)
        demand(stat.S_ISDIR(os.lstat(prefix).st_mode), "root component is not a real directory")
    root = Path(os.path.realpath(candidate))
    configured = os.getenv("TMPDIR")
    if configured:
        location = Path(os.path.realpath(configured))
        demand(not location.is_relative_to(root), "TMPDIR is inside the bundle")
    for candidate in (configured, "/tmp", "/var/tmp", "/dev/shm"):
        if candidate:
            location = Path(os.path.realpath(candidate))
            if (not location.is_relative_to(root) and location.is_dir()
                    and os.access(location, os.W_OK | os.X_OK)):
                return root, location
    raise SuiteFailure("no writable temporary directory outside the bundle")


def read_regular(path):
    info = os.lstat(path)
    demand(stat.S_ISREG(info.st_mode) and info.st_size <= 65536, "expected a small regular file")
    raw = path.read_bytes()
    demand(b"\r" not in raw, "expected LF line endings")
    return raw


FORBIDDEN = {"float", "complex", "decimal", "numpy", "scipy", "cmath",
             "sqrt", "cos", "sin", "exp", "log", "tan", "eval", "exec",
             "getattr", "__import__", "importlib", "operator",
             "open", "globals", "locals", "vars", "breakpoint"}
MATH_MEMBERS = {"isqrt", "gcd", "comb"}
DUNDER_ALLOWED = {"__file__", "__name__", "__doc__", "__main__"}


def is_dunder(text):
    return len(text) > 4 and text.startswith("__") and text.endswith("__")


def integer_argument(node):
    """True when the expression is built from ints, names and int operations."""
    if isinstance(node, ast.Constant):
        return type(node.value) is int
    if isinstance(node, ast.Name):
        return True
    if isinstance(node, ast.BinOp):
        return (isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv,
                                     ast.Mod, ast.LShift, ast.RShift))
                and integer_argument(node.left) and integer_argument(node.right))
    if isinstance(node, ast.UnaryOp):
        return (isinstance(node.op, (ast.USub, ast.UAdd, ast.Invert))
                and integer_argument(node.operand))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords:
        return (node.func.id in {"min", "max", "abs"}
                and all(integer_argument(arg) for arg in node.args))
    if isinstance(node, ast.IfExp):
        return integer_argument(node.body) and integer_argument(node.orelse)
    return False


def exponent_is_safe(node):
    if isinstance(node, ast.Constant):
        return type(node.value) is int and node.value >= 0
    return (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == "abs" and len(node.args) == 1 and not node.keywords
            and integer_argument(node.args[0]))


def exactness_violations(source):
    tree = ast.parse(source)
    modules = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                modules[alias.asname or root] = root
    violations = []
    for node in ast.walk(tree):
        invalid = False
        if isinstance(node, ast.Constant):
            invalid = type(node.value).__name__ in {"float", "complex"}
        elif isinstance(node, ast.Name):
            invalid = (node.id in FORBIDDEN
                       or is_dunder(node.id) and node.id not in DUNDER_ALLOWED
                       or node.id == "abs" and isinstance(node.ctx, ast.Store))
        elif isinstance(node, ast.arg):
            invalid = node.arg == "abs"
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            invalid = (node.name == "abs"
                       or is_dunder(node.name) and node.name not in DUNDER_ALLOWED)
        elif isinstance(node, ast.Attribute):
            invalid = (node.attr in FORBIDDEN or node.attr == "pow"
                       or is_dunder(node.attr) and node.attr not in DUNDER_ALLOWED
                       or isinstance(node.value, ast.Name)
                       and modules.get(node.value.id) == "math"
                       and node.attr not in MATH_MEMBERS)
        elif isinstance(node, ast.alias):
            invalid = (bool(set(node.name.split(".")) & FORBIDDEN)
                       or node.asname == "abs"
                       or bool(node.asname) and node.asname in FORBIDDEN)
        elif isinstance(node, ast.Import):
            invalid = any(alias.name.split(".")[0] in FORBIDDEN for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            invalid = (root in FORBIDDEN
                       or root == "math"
                       and any(alias.name not in MATH_MEMBERS for alias in node.names))
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            exponent = node.right if isinstance(node, ast.BinOp) else node.value
            invalid = (isinstance(node.op, ast.Div)
                       or isinstance(node.op, ast.Pow) and not exponent_is_safe(exponent))
        elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
              and node.func.id == "pow"):
            invalid = len(node.args) < 2 or not exponent_is_safe(node.args[1])
        if invalid:
            violations.append((node.lineno, type(node).__name__))
    return violations


def scan_sources(sources):
    for name, source in sources.items():
        demand(not exactness_violations(source), f"inexact operation in {name}")
    controls = (
        "float", "float('1')", "x = 1.25", "x = 1j", "x = 3 / 2", "x /= 2",
        "x = 2 ** -1", "x **= -2", "x = pow(2, -1)", "e = -1\nx = 2 ** e",
        "import math\nx = math.sqrt(4)", "import math\nx = math.cos(0)",
        "import math\nx = math.sin(0)", "import math\nx = math.exp(0)",
        "import math\nx = math.log(1)", "from math import sqrt as root",
        "import decimal as exact", "from decimal import Decimal",
        "import numpy.linalg as la", "from scipy import special",
        "abs = lambda n: -1\nx = 2 ** abs(1)",
        "x = eval('1/3')", "x = exec('pass')",
        "import math\nx = getattr(math, 'sq' + 'rt')(2)",
        "x = __import__('math')",
        "import importlib\nx = importlib.import_module('math')",
        "import operator\nx = operator.truediv(1, 3)",
        "x = (1).__truediv__(3)",
        "import math\nx = math.pow(2, 3)",
        "import math\nx = math.tan(1)",
        "import math\nx = math.pi",
        "from math import tan",
        "x = 2 ** abs(Fraction(1, 2))",
    )
    anchor = sources[ENGINES[0][0]]
    for injected in controls:
        demand(exactness_violations(anchor + "\n" + injected), "inexact control passed the scan")
    allowed = ("from fractions import Fraction\nfrom math import isqrt, gcd, comb\n"
               "import math\nx = Fraction(3, 2)\ny = 2 ** 3 + isqrt(4) + gcd(4, 6)"
               " + comb(5, 2) + math.isqrt(9) + pow(2, 10)")
    demand(not exactness_violations(allowed), "exact control failed the scan")
    return len(controls) + 1


def semantic_edits():
    # Each pair targets the same mathematical feature in the two engines.
    return (
        ("swap sign",
         ("sign = -1 if site < t else 1", "sign = -1 if site >= t else 1"),
         ("((-1) ** abs(h))", "(1 ** abs(h))")),
        ("binomial multiplicities",
         ("count * (n - step + 1)", "count * (n - step)"),
         ("plus[degree - h]", "plus[-(degree - h)]")),
        ("recurrence sign",
         ("- (n - j + 1) * previous", "+ (n - j + 1) * previous"),
         ("- (n - j + 1) * prior", "+ (n - j + 1) * prior")),
        ("complement baseline",
         ("abs(min(j, n - j))", "abs(min(j, n - j + 1))"),
         ("if 2 * j <= n else n - j)", "if 2 * j <= n else n - j + 1)")),
        ("slack sign",
         ("s = sum(value * weight", "s = -sum(value * weight"),
         ("s = scaled.numerator", "s = -scaled.numerator")),
        ("strict negative slack",
         ("return s < 0", "return s <= 0"),
         ("return slack < 0", "return slack <= 0")),
        ("signed mass",
         ("mass = sum(max(value, 0) for value in interior)", "mass = sum(interior)"),
         ("mass = sum(v for v in interior if v > 0)", "mass = sum(interior)")),
        ("absolute mass",
         ("mass = sum(max(value, 0) for value in interior)", "mass = sum(map(abs, interior))"),
         ("mass = sum(v for v in interior if v > 0)", "mass = sum(map(abs, interior))")),
        ("endpoint inclusion",
         ("interior = c[1:-1]", "interior = c"),
         ("interior = c[1:n]", "interior = c")),
        ("scale exponent",
         ("scale = D ** abs(k)", "scale = D ** abs(k + 1)"),
         ("scale = d ** abs(n // 2)", "scale = d ** abs(n // 2 + 1)")),
        ("missing triple",
         ("for D in dimensions]", "for D in dimensions if (n, D) != (12, 3)]"),
         ("if n in cases:", "if n in cases and (n, d) != (12, 3):")),
        ("local swap factor",
         ("sign * int(bra == ket[::-1])", "-sign * int(bra == ket[::-1])"),
         ("int(i == flip[j])", "int(i != flip[j])")),
        ("removed projector line",
         ("parent_term - line_term", "parent_term + line_term"),
         ("parent_entry - removed_entry", "parent_entry + removed_entry")),
        ("Pauli product moment",
         ("* real_phase[phase] * expectation(word)", "* real_phase[phase] * expectation(tuple(u))"),
         ("* trace_paulis(u, v)", "* trace_paulis(u)")),
        ("orbit denominator",
         ("* Fraction(1, pairs)", "* Fraction(1, pairs + 1)"),
         ("* Q(1, pairs)", "* Q(1, pairs + 1)")),
        ("gap denominator",
         ("Fraction(-s, scale * mass)", "Fraction(-s, scale * (mass + 1))"),
         ("Q(-s, scale * mass)", "Q(-s, scale * (mass + 1))")),
    )


def edit_source(source, old, new):
    demand(source.count(old) == 1, f"mutation anchor is not unique: {old}")
    edited = source.replace(old, new, 1)
    ast.parse(edited)
    return edited


def certificate_edits(raw):
    original = json.loads(raw)
    test_data = []

    def row_edit(field, value, index=0):
        copied = copy.deepcopy(original)
        copied["bounds"][index][field] = value
        return copied

    test_data.extend((
        ("slack sign", row_edit("s", 480)),
        ("positive mass", row_edit("positive_mass", 2048)),
        ("reduced fraction", row_edit("bound", "160/497178")),
        ("minus count", row_edit("t", 10)),
        ("local dimension", row_edit("D", 2)),
        ("signed coefficient", row_edit("coefficients", [0] + original["bounds"][0]["coefficients"][1:])),
        ("boolean schema", dict(original, schema=True)),
        ("missing row", dict(original, bounds=original["bounds"][:-1])),
        ("duplicate row", dict(original, bounds=original["bounds"][:-1] + original["bounds"][:1])),
        ("reordered rows", dict(original, bounds=list(reversed(original["bounds"])))),
        ("orbit mean", dict(original, projector=dict(original["projector"], average="1/486"))),
        ("orbit size", dict(original, projector=dict(original["projector"], pairs=215))),
    ))
    return [(label, json.dumps(value).encode("ascii")) for label, value in test_data] + [
        ("duplicate JSON key", raw.replace(b'"schema":1', b'"schema":1,"schema":1', 1)),
        ("non-integer token", raw.replace(b'"schema":1', b'"schema":1.0', 1)),
        ("non-finite token", raw.replace(b'"schema":1', b'"schema":NaN', 1)),
        ("CRLF", raw.replace(b"\n", b"\r\n")),
    ]


def run_script(script, *arguments, data=None, env=None):
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-" + "O" * sys.flags.optimize)
    for warning in sys.warnoptions:
        command.extend(("-W", warning))
    command.extend((str(script),) + tuple(str(argument) for argument in arguments))
    return subprocess.run(command, input=data, capture_output=True, check=False,
                          timeout=120, env=env)


def run_engine(script, flag, root, data=None, env=None):
    arguments = [] if flag is None else [flag]
    arguments.extend(("--root", str(root)))
    if data is not None:
        arguments.append("--certificate-stdin")
    return run_script(script, *arguments, data=data, env=env)


def rejected(result, code, prefix):
    return (result.returncode == code and not result.stdout and result.stderr.startswith(prefix)
            and result.stderr.count(b"\n") == 1 and result.stderr.endswith(b"\n"))


def run_suite(root, scratch):
    names = {filename: read_regular(root.joinpath(filename)).decode("utf-8") for filename in SOURCES}
    scans = scan_sources(names)
    raw = read_regular(root.joinpath("CERTIFICATES.json"))
    baseline = []
    for filename, flag in ENGINES:
        for data in (None, raw):
            result = run_engine(root.joinpath(filename), flag, root, data)
            demand(result.returncode == 0 and not result.stderr and result.stdout,
                   f"baseline failed for {filename}: {result.stderr!r}")
            baseline.append(result.stdout)
    demand(len(set(baseline)) == 1, "baseline summaries differ")

    mutations = semantic_edits()
    trials = certificate_edits(raw)
    crash_anchors = (
        ("    s = sum(value * weight", "    histogram = Counter()"),
        ("    scaled = averaged * scale", "    accumulator = Q(0)"),
    )
    stage_anchors = (
        ("    supplied = json.loads(", "        verify_certificate(raw, expected)"),
        ("    value = json.loads(", "        verify(raw, result)"),
    )
    crash_as_kill = 0
    stage_crash = 0
    stage_rejections = 0
    full_mode_runs = 0
    guards = 0
    with tempfile.TemporaryDirectory(prefix="ame-check-", dir=scratch) as directory:
        working = Path(directory)
        for index, (filename, flag) in enumerate(ENGINES):
            candidate = working.joinpath(filename)
            for label, *variants in mutations:
                source = edit_source(names[filename], *variants[index])
                candidate.write_bytes(source.encode("utf-8"))
                result = run_engine(candidate, flag, root)
                demand(rejected(result, 2, b"MATH: "),
                       f"{filename}, {label}: wanted math rejection, got {result.returncode} {result.stderr!r}")

            for label, data in trials:
                result = run_engine(root.joinpath(filename), flag, root, data)
                demand(rejected(result, 3, b"CERTIFICATE: "),
                       f"{filename}, {label}: wanted certificate rejection, got {result.returncode} {result.stderr!r}")

            for position, error in enumerate(CRASH_TYPES):
                anchor = crash_anchors[index][position % 2]
                injected = f"    raise {error}('crash control')\n" + anchor
                candidate.write_bytes(edit_source(names[filename], anchor, injected).encode("utf-8"))
                result = run_engine(candidate, flag, root)
                crash_as_kill += int(rejected(result, 2, b"MATH: ") or rejected(result, 3, b"CERTIFICATE: "))
                demand(result.returncode == 4 and not result.stdout
                       and result.stderr == f"CRASH: {error}\n".encode("ascii"),
                       f"{filename}, {error}: crash classification failed")

            # Crash controls in the certificate stage: the parse block and the main block.
            stage_targets = (
                (stage_anchors[index][0], "    ", "ValueError"),
                (stage_anchors[index][0], "    ", "RecursionError"),
                (stage_anchors[index][1], "        ", "OSError"),
            )
            for anchor, indent, error in stage_targets:
                injected = f"{indent}raise {error}('crash control')\n" + anchor
                candidate.write_bytes(edit_source(names[filename], anchor, injected).encode("utf-8"))
                result = run_engine(candidate, flag, root, raw)
                crash_as_kill += int(rejected(result, 2, b"MATH: ") or rejected(result, 3, b"CERTIFICATE: "))
                demand(result.returncode == 4 and not result.stdout
                       and result.stderr == f"CRASH: {error}\n".encode("ascii"),
                       f"{filename}, stage {error}: crash classification failed")
                stage_crash += 1

        # Certificate-stage rejections must carry their specific message.
        stage_cases = (
            (raw.replace(b"\n", b"\r\n"),
             (b"CERTIFICATE: certificate size or line endings\n",) * 2),
            (raw.replace(b'"schema":1', b'"schema":1,"schema":1', 1),
             (b"CERTIFICATE: duplicate JSON key\n", b"CERTIFICATE: duplicate key\n")),
            (raw.replace(b'"schema":1', b'"schema":1.0', 1),
             (b"CERTIFICATE: non-integer JSON number\n", b"CERTIFICATE: unexpected JSON number\n")),
            (raw.replace(b'"schema":1', b'"schema":NaN', 1),
             (b"CERTIFICATE: non-integer JSON number\n", b"CERTIFICATE: unexpected JSON number\n")),
        )
        for data, messages in stage_cases:
            for index, (filename, flag) in enumerate(ENGINES):
                result = run_engine(root.joinpath(filename), flag, root, data)
                demand(result.returncode == 3 and not result.stdout
                       and result.stderr == messages[index],
                       f"{filename}: stage rejection mismatch: {result.stderr!r}")
                stage_rejections += 1
        for data in (b"{", b"\xff\xfe"):
            for filename, flag in ENGINES:
                result = run_engine(root.joinpath(filename), flag, root, data)
                demand(rejected(result, 3, b"CERTIFICATE: "),
                       f"{filename}: malformed stage input: {result.stderr!r}")
                stage_rejections += 1

        # Full mode exercises the manifest digest check once per engine.
        fullmode = working.joinpath("fullmode")
        fullmode.mkdir()
        fullmode.joinpath("CERTIFICATES.json").write_bytes(raw)
        digest = sha256(raw).hexdigest()
        fullmode.joinpath("SHA256SUMS.txt").write_bytes(
            f"{digest}  CERTIFICATES.json\n".encode("ascii"))
        for filename, _ in ENGINES:
            result = run_engine(root.joinpath(filename), None, fullmode)
            demand(result.returncode == 0 and not result.stderr
                   and result.stdout == baseline[0],
                   f"full mode failed for {filename}: {result.stderr!r}")
            full_mode_runs += 1

        # Negative controls for the path, manifest and environment guards.
        bundle_files = ("README.md", "MANUSCRIPT.md", "CERTIFICATES.json",
                        "BUNDLE_RECEIPT.json", "SHA256SUMS.txt") + SOURCES

        def replica(name):
            target = working.joinpath(name)
            target.mkdir()
            for entry in bundle_files:
                target.joinpath(entry).write_bytes(read_regular(root.joinpath(entry)))
            return target

        link = working.joinpath("root-link")
        link.symlink_to(root, target_is_directory=True)
        for filename, flag in ENGINES:
            result = run_engine(root.joinpath(filename), flag, link)
            demand(result.returncode == 5 and result.stderr.startswith(b"INPUT: "),
                   f"{filename}: symlinked root accepted: {result.stderr!r}")
            guards += 1
        for script, *options in (("verify_bundle.py", "--check"), ("mutate_robust_ame.py",)):
            result = run_script(root.joinpath(script), *options, "--root", str(link))
            demand(result.returncode == 1 and result.stderr.startswith(b"FAIL: "),
                   f"{script}: symlinked root accepted: {result.stderr!r}")
            guards += 1

        parent_link = working.joinpath("parent-link")
        parent_link.symlink_to(root.parent, target_is_directory=True)
        nested = parent_link.joinpath(root.name)
        for filename, flag in ENGINES:
            result = run_engine(root.joinpath(filename), flag, nested)
            demand(result.returncode == 5 and result.stderr.startswith(b"INPUT: "),
                   f"{filename}: symlinked parent accepted: {result.stderr!r}")
            guards += 1

        env = dict(os.environ, TMPDIR=str(root))
        for filename, flag in ENGINES:
            result = run_engine(root.joinpath(filename), flag, root, env=env)
            demand(result.returncode == 5 and result.stderr.startswith(b"INPUT: "),
                   f"{filename}: TMPDIR inside the bundle accepted: {result.stderr!r}")
            guards += 1
        result = run_script(root.joinpath("verify_bundle.py"), "--check", "--root", str(root), env=env)
        demand(result.returncode == 1 and result.stderr.startswith(b"FAIL: "),
               f"verify_bundle.py: TMPDIR inside the bundle accepted: {result.stderr!r}")
        guards += 1

        crlf = replica("replica-crlf")
        manifest = crlf.joinpath("SHA256SUMS.txt")
        manifest.write_bytes(manifest.read_bytes().replace(b"\n", b"\r\n"))
        for filename, _ in ENGINES:
            result = run_engine(root.joinpath(filename), None, crlf)
            demand(rejected(result, 3, b"CERTIFICATE: "),
                   f"{filename}: CRLF manifest accepted: {result.stderr!r}")
            guards += 1
        result = run_script(root.joinpath("verify_bundle.py"), "--check", "--root", str(crlf))
        demand(result.returncode == 1 and result.stderr.startswith(b"FAIL: "),
               f"verify_bundle.py: CRLF manifest accepted: {result.stderr!r}")
        guards += 1

        wrong = replica("replica-wrong")
        manifest = wrong.joinpath("SHA256SUMS.txt")
        lines = manifest.read_bytes().split(b"\n")
        for position, line in enumerate(lines):
            if line.endswith(b"  CERTIFICATES.json"):
                lines[position] = (b"0" if line[:1] != b"0" else b"1") + line[1:]
        manifest.write_bytes(b"\n".join(lines))
        for filename, _ in ENGINES:
            result = run_engine(root.joinpath(filename), None, wrong)
            demand(rejected(result, 3, b"CERTIFICATE: "),
                   f"{filename}: wrong digest accepted: {result.stderr!r}")
            guards += 1
        result = run_script(root.joinpath("verify_bundle.py"), "--check", "--root", str(wrong))
        demand(result.returncode == 1 and result.stderr.startswith(b"FAIL: "),
               f"verify_bundle.py: wrong digest accepted: {result.stderr!r}")
        guards += 1

    demand(crash_as_kill == 0, "a crash counted as rejection")
    return {
        "semantic_pairs": len(mutations),
        "semantic_mutants": len(mutations) * len(ENGINES),
        "certificate_mutants": len(trials),
        "certificate_rejections": len(trials) * len(ENGINES),
        "crash_controls": len(CRASH_TYPES) * len(ENGINES) + stage_crash,
        "crash_as_kill": crash_as_kill,
        "exactness_controls": scans,
        "stage_crash_controls": stage_crash,
        "stage_rejections": stage_rejections,
        "full_mode_runs": full_mode_runs,
        "guard_controls": guards,
    }


def main():
    if sys.version_info < (3, 10) or os.name != "posix":
        print("FAIL: requires Python 3.10 or later on POSIX", file=sys.stderr)
        return 1
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root, scratch = checked_root(args.root)
        summary = run_suite(root, scratch)
    except (SuiteFailure, OSError, SyntaxError, ValueError, subprocess.SubprocessError) as exc:
        message = str(exc) if isinstance(exc, SuiteFailure) else type(exc).__name__
        print(f"FAIL: {message}", file=sys.stderr)
        return 1
    print(json.dumps(summary, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
