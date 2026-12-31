#!/usr/bin/env python3
"""Seal or check the exact-arithmetic verification bundle."""

import argparse
import ast
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

SOURCES = ("README.md", "MANUSCRIPT.md", "STUDY_REPORT.md", "verify_hg_r4.py",
           "independent_checks.py", "mutate_hg_r4.py", "run_r4.py")
CERTIFICATE = "hg_r4_certificates.json"
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
PRODUCTS = (CERTIFICATE, RECEIPT, MANIFEST)
SEALED = SOURCES + PRODUCTS[:2]
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
COUNTERS = ("falsification_probes", "json_value", "source_logic", "prose_math",
            "seal_integrity", "fresh_write", "scanner", "operational_controls", "crash_controls",
            "semantic_kills", "expected_refusals", "survivors", "misattributed",
            "exception_only", "crash_as_kill", "control_failures")
QUALITY = ("survivors", "misattributed", "exception_only", "crash_as_kill", "control_failures")
HYGIENE = ("assertions", "inexact_numbers", "true_division", "dynamic_execution", "text_hits")
RUNTIME_ERROR = "Traceback (most recent call last):"
TRACKING = re.compile(r"(?<![\w-])(?:[A-Z]{2,8}-[0-9]{2,}|[A-Z][A-Z0-9]{2,}_[0-9a-f]{12,})(?![\w-])")
MENTION = re.compile(r"(?<![\w.@])@[A-Za-z][A-Za-z0-9-]*")
LOCAL_DIRS = ("home", "Users", "root", "tmp", "var", "private", "mnt", "workspace",
              "workspaces", "opt", "srv", "etc", "run", "proc", "sys", "dev", "Volumes")
HOST_PATH = re.compile(
    r"(?<![\w:/])/(?:"
    + "|".join(LOCAL_DIRS)
    + r")/[^\s`'\"<>]+|(?<!\w)[A-Za-z]:\\[^\s`'\"<>]+|\\\\[\w.-]+\\[\w.-]+|file:" + "/" * 2
)
DYNAMIC = {"eval", "exec", "compile", "__import__"}
INEXACT = {"float", "complex", "Decimal", "round", "total_seconds", "timestamp",
           "st_atime", "st_ctime", "st_mtime"}
# Review new library entry points before admitting them to these scripts.
LIBRARY_MEMBERS = {
    "argparse": {"ArgumentParser"},
    "ast": {"Assert", "Attribute", "AugAssign", "BinOp", "Call", "Constant", "Div", "Import",
            "ImportFrom", "Load", "Name", "Pow", "Starred", "parse", "walk"},
    "collections": {"Counter"},
    "concurrent.futures": {"ThreadPoolExecutor"},
    "fcntl": {"LOCK_EX", "LOCK_SH", "flock"},
    "fractions": {"Fraction"},
    "hashlib": {"file_digest", "sha256"},
    "itertools": {"combinations", "combinations_with_replacement", "permutations", "product"},
    "json": {"JSONDecodeError", "dumps", "load", "loads"},
    "math": {"comb", "factorial", "gcd", "isqrt", "lcm", "prod"},
    "os": {"O_DIRECTORY", "O_RDONLY", "W_OK", "X_OK", "access", "close", "environ", "open",
           "readlink", "scandir"},
    "pathlib": {"Path"},
    "re": {"compile"},
    "shutil": {"copyfile", "copytree"},
    "stat": {"S_ISREG"},
    "subprocess": {"TimeoutExpired", "run"},
    "sys": {"executable", "exit", "stderr", "stdout"},
    "tempfile": {"TemporaryDirectory"},
}


class Refusal(Exception):
    def __init__(self, stage, detail, crash=False):
        super().__init__(detail)
        self.stage = stage
        self.crash = crash


def require(condition, stage, detail):
    if not condition:
        raise Refusal(stage, detail)


def canonical(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def reject_constant(token):
    raise ValueError("inexact JSON number " + token)


def load_exact(data):
    return json.loads(data, parse_float=reject_constant, parse_constant=reject_constant)


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def text(path):
    return path.read_text(encoding="ascii")


def check_layout(root, need_seal):
    with os.scandir(root) as scan:
        found = {entry.name: entry.is_file(follow_symlinks=False) for entry in scan}
    require(set(SOURCES) <= found.keys(), "layout", "required source file missing")
    require(found.keys() <= set(SOURCES + PRODUCTS), "layout", "unlisted directory entry")
    require(all(found.values()), "layout", "bundle entries must be regular files")
    present = set(PRODUCTS) & found.keys()
    require(len(present) in (0, len(PRODUCTS)), "layout", "incomplete existing seal")
    require(not need_seal or present, "layout", "seal missing")
    return bool(present)


def integer_modulus(node):
    return (isinstance(node, ast.Constant) and type(node.value) is int
            or isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "int")


def scan_ast(tree, counts):
    nodes = list(ast.walk(tree))
    modules = {}
    for node in nodes:
        if isinstance(node, ast.Import):
            for alias in node.names:
                modules[alias.asname or alias.name] = alias.name
                counts["inexact_numbers"] += alias.name not in LIBRARY_MEMBERS
        elif isinstance(node, ast.ImportFrom):
            members = LIBRARY_MEMBERS.get(node.module, set()) - {"load", "loads"}
            counts["inexact_numbers"] += bool(node.level) or any(x.name not in members for x in node.names)

    approved_module_uses = {
        node.value for node in nodes if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
        and node.attr in LIBRARY_MEMBERS.get(modules.get(node.value.id), ())
    }
    modular_powers = {
        node.func for node in nodes if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
        and node.func.id == "pow" and len(node.args) == 3 and not node.keywords
        and not any(isinstance(arg, ast.Starred) for arg in node.args)
        and integer_modulus(node.args[2])
    }
    json_decoders = {
        node for node in approved_module_uses if modules[node.id] == "json"
    }
    exact_json_calls = {
        node.func for node in nodes if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
        and {kw.arg for kw in node.keywords if isinstance(kw.value, ast.Name)
             and kw.value.id == "reject_constant"} >= {"parse_float", "parse_constant"}
    }
    for node in nodes:
        if isinstance(node, ast.Assert):
            counts["assertions"] += 1
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            exponent = node.right if isinstance(node, ast.BinOp) else node.value
            counts["true_division"] += isinstance(node.op, ast.Div)
            if isinstance(node.op, ast.Pow):
                counts["inexact_numbers"] += not (isinstance(exponent, ast.Constant)
                                                  and type(exponent.value) is int and exponent.value >= 0)
        if isinstance(node, ast.Constant):
            counts["inexact_numbers"] += type(node.value).__name__ in ("float", "complex")
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            counts["inexact_numbers"] += (node.id in INEXACT or node.id in modules and node not in approved_module_uses
                                          or node.id == "pow" and node not in modular_powers)
            counts["dynamic_execution"] += node.id in DYNAMIC
        elif isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load):
            counts["inexact_numbers"] += (node.attr in INEXACT or node.value in json_decoders
                                          and node.attr in {"load", "loads"} and node not in exact_json_calls)


def hygiene(root):
    counts = dict.fromkeys(HYGIENE, 0)
    for name in SOURCES:
        try:
            content = text(root.joinpath(name))
        except UnicodeError as exc:
            raise Refusal("hygiene_text", name + " contains non-ASCII bytes") from exc
        hits = [label for pattern, label in ((TRACKING, "tracking identifier"),
                                             (MENTION, "account mention"), (HOST_PATH, "host path"))
                if pattern.search(content)]
        counts["text_hits"] += len(hits)
        require(not hits, "hygiene_text", name + " contains " + ", ".join(hits))
        if name.endswith(".py"):
            try:
                tree = ast.parse(content)
            except SyntaxError as exc:
                raise Refusal("hygiene_syntax", name + " cannot be parsed", crash=True) from exc
            scan_ast(tree, counts)
    require(not any(counts.values()), "hygiene_ast", "source AST violates exact-arithmetic rules")
    return counts


def report_counts(root):
    report = text(root.joinpath("STUDY_REPORT.md")).splitlines()
    first, last = "<!-- MUTATION-BREAKDOWN-START -->", "<!-- MUTATION-BREAKDOWN-END -->"
    require(report.count(first) == report.count(last) == 1, "report", "missing or repeated count markers")
    try:
        pairs = [line.split("=", 1) for line in report[report.index(first) + 1:report.index(last)]]
        counts = {k: int(v) for k, v in pairs}
    except ValueError as exc:
        raise Refusal("report", "invalid mutation count block") from exc
    require(len(pairs) == len(counts) and set(counts) == set(COUNTERS)
            and all(v >= 0 for v in counts.values()), "report", "mutation count fields")
    validate_counts(counts, "report")
    return counts


def validate_counts(counts, stage):
    require(type(counts) is dict and set(counts) == set(COUNTERS)
            and all(type(value) is int and value >= 0 for value in counts.values()), stage, "invalid counters")
    require(not any(counts[k] for k in QUALITY), stage, "mutation quality counter is nonzero")
    require(counts["falsification_probes"] == sum(counts[k] for k in
            ("json_value", "source_logic", "prose_math", "seal_integrity", "fresh_write", "scanner"))
            and counts["semantic_kills"] == sum(counts[k] for k in ("json_value", "source_logic", "prose_math"))
            and counts["expected_refusals"] == sum(counts[k] for k in ("seal_integrity", "fresh_write", "scanner")),
            stage, "mutation counter totals")


def receipt_for(root, counts, scan):
    return {"scheme": "hg-r4-receipt-v2", "mutation": counts, "hygiene": scan,
            "parity": {"modes": [" ".join(mode) for mode in MODES], "generator": "passed",
                       "independent": "passed", "bundle_check": "read-only"},
            "independent_checks": "passed", "files": {name: digest(root.joinpath(name)) for name in SEALED[:-1]}}


def manifest_for(root):
    return "".join(digest(root.joinpath(name)) + "  " + name + "\n" for name in sorted(SEALED))


def check_manifest(root):
    manifest = root.joinpath(MANIFEST).read_bytes()
    require(manifest == manifest_for(root).encode("ascii"), "manifest", "manifest bytes differ")


def check_receipt(root, counts, scan):
    receipt = root.joinpath(RECEIPT).read_bytes()
    require(receipt == canonical(receipt_for(root, counts, scan)).encode("ascii"), "receipt",
            "receipt fields or source digests differ")


def json_object(path):
    try:
        raw = path.read_bytes()
        value = load_exact(raw)
        require(type(value) is dict and value.get("scheme") == "hg-r4-certificates-v2"
                and raw == canonical(value).encode("ascii"), "certificate",
                "certificate must be a canonical JSON object")
    except (ValueError, UnicodeError) as exc:
        raise Refusal("certificate", "invalid certificate JSON") from exc


def execute(root, mode, script, args, *, timeout=300, env=None):
    command = [sys.executable, *mode, str(root.joinpath(script)), *map(str, args)]
    try:
        return subprocess.run(command, cwd=root, capture_output=True, text=True, encoding="utf-8",
                              errors="replace", timeout=timeout, env=env)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise Refusal(script, type(exc).__name__, crash=True) from exc


def child_success(process, stage):
    combined = process.stdout + process.stderr
    if RUNTIME_ERROR in combined:
        raise Refusal(stage, "unexpected child traceback", crash=True)
    if process.returncode == 0 and not process.stderr:
        return process.stdout
    if process.returncode == 1 and not process.stderr and process.stdout.startswith("MATH REFUSE "):
        try:
            message = load_exact(process.stdout.removeprefix("MATH REFUSE "))
        except ValueError:
            message = None
        if type(message) is str:
            raise Refusal(stage, message)
    raise Refusal(stage, f"unexpected child exit {process.returncode}", crash=True)


def run_modes(root, script, args, jobs, stage):
    def call(mode):
        return child_success(execute(root, mode, script, args), stage)
    with ThreadPoolExecutor(max_workers=min(len(MODES), jobs)) as workers:
        results = list(workers.map(call, MODES))
    require(len(set(results)) == 1, "parity", stage + " output differs by interpreter mode")
    return results[0]


def check_math(root, scratch, jobs, existing):
    blob = run_modes(root, "verify_hg_r4.py", (), jobs, "generator")
    expected = scratch.joinpath(CERTIFICATE)
    expected.write_bytes(blob.encode("ascii"))
    if existing:
        require((root.joinpath(CERTIFICATE)).read_bytes() == expected.read_bytes(),
                "consistency", "certificate differs from live generation")
    message = run_modes(root, "independent_checks.py", ("--cert", expected), jobs, "independent")
    require(message == "independent checks passed\n", "independent", "invalid success output")
    return expected


def run_mutations(root, scratch, jobs, report):
    # The harness bounds each child separately, independent of worker count.
    process = execute(root, MODES[0], "mutate_hg_r4.py", ("--jobs", jobs), timeout=None,
                      env=dict(os.environ, TMPDIR=str(scratch)))
    if process.returncode or process.stderr:
        crash = RUNTIME_ERROR in process.stdout + process.stderr or process.returncode != 0
        detail = "mutation subprocess failed" if crash else process.stderr.strip()
        raise Refusal("mutation_harness", detail, crash=crash)
    try:
        actual = load_exact(process.stdout)
    except ValueError as exc:
        raise Refusal("mutation_harness", "non-JSON harness output", crash=True) from exc
    validate_counts(actual, "mutation")
    require(actual == report, "report", "live mutation counters disagree with report")
    return actual


def scratch_parent(root):
    # gettempdir() tests writability by creating a file. Resolve and check
    # candidates before using TemporaryDirectory with an explicit parent.
    candidates = [os.environ.get(key) for key in ("TMPDIR", "TEMP", "TMP")]
    candidates.extend(Path("/").joinpath(*parts) for parts in (("tmp",), ("var", "tmp"), ("usr", "tmp")))
    for candidate in filter(None, candidates):
        path = Path(candidate).resolve()
        require(not path.is_relative_to(root), "scratch", "temporary parent lies inside the bundle")
        if path.is_dir() and os.access(path, os.W_OK | os.X_OK):
            return path
    raise Refusal("scratch", "no writable temporary parent outside the bundle")


def validate(root, args):
    existing = check_layout(root, args.check)
    if existing:
        check_manifest(root)
    scan = hygiene(root)
    report = report_counts(root)
    if existing:
        check_receipt(root, report, scan)
        json_object(root.joinpath(CERTIFICATE))
    with tempfile.TemporaryDirectory(dir=scratch_parent(root)) as directory:
        scratch = Path(directory)
        fresh_certificate = check_math(root, scratch, args.jobs, existing)
        if not existing:
            staged = scratch.joinpath("bundle")
            staged.mkdir()
            for name in SOURCES:
                shutil.copyfile(root.joinpath(name), staged.joinpath(name))
            shutil.copyfile(fresh_certificate, staged.joinpath(CERTIFICATE))
            (staged.joinpath(RECEIPT)).write_text(canonical(receipt_for(staged, report, scan)), encoding="ascii")
            (staged.joinpath(MANIFEST)).write_text(manifest_for(staged), encoding="ascii")
            run_mutations(staged, scratch, args.jobs, report)
            require(all(digest(root.joinpath(name)) == digest(staged.joinpath(name)) for name in SOURCES),
                    "layout", "source changed during staging")
            committed = []
            try:
                for name in PRODUCTS:
                    with (root.joinpath(name)).open("xb") as handle:
                        committed.append(name)
                        handle.write((staged.joinpath(name)).read_bytes())
            except OSError:
                for name in committed:
                    (root.joinpath(name)).unlink()
                raise
        elif not args.skip_mutations:
            run_mutations(root, scratch, args.jobs, report)
        if existing:
            check_layout(root, True)
            check_manifest(root)
    action = "WRITE VERIFIED" if args.write and existing else "WRITE SEALED" if args.write else "CHECK PASSED"
    details = "mutations=skipped" if args.skip_mutations else f"falsification_probes={report['falsification_probes']}"
    print(f"R4 {action} files={len(SEALED)} {details}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    switch = parser.add_mutually_exclusive_group(required=True)
    switch.add_argument("--write", action="store_true")
    switch.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--skip-mutations", action="store_true", help="check every seal layer except nested probes")
    args = parser.parse_args()
    if args.jobs < 1 or (args.write and args.skip_mutations):
        parser.error("jobs must be positive and write always runs mutations")
    root = args.root.resolve()
    try:
        # A directory lock serializes cooperating writers and readers without
        # creating a lockfile or touching a sealed file.
        fd = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX if args.write else fcntl.LOCK_SH)
            validate(root, args)
        finally:
            os.close(fd)
    except Refusal as exc:
        print("R4 REFUSE " + json.dumps({"stage": exc.stage, "detail": str(exc), "crash": exc.crash}, sort_keys=True))
        return 1
    except (OSError, UnicodeError) as exc:
        print("R4 REFUSE " + json.dumps({"stage": "io", "detail": type(exc).__name__, "crash": True}, sort_keys=True))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
