"""Verify the release files, exact arithmetic, and live controls."""

import argparse
import ast
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile


ENGINES = ("verify_matroid_splitting.py", "independent_oracle.py")
MUTATOR = "mutate_matroid_splitting.py"
ENTRYPOINT = "verify_bundle.py"
SOURCES = (*ENGINES, MUTATOR, ENTRYPOINT)
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
COVERED = tuple(sorted(("README.md", "MANUSCRIPT.md", CERTIFICATE, RECEIPT, *SOURCES)))
FILES = frozenset((*COVERED, MANIFEST))
EXACT_MATH = frozenset({"isqrt", "gcd", "lcm", "comb", "perm", "factorial"})
FROM_IMPORTS = {"collections": {"Counter", "deque"}, "functools": {"cache"},
                "itertools": {"combinations", "product"}, "math": EXACT_MATH, "pathlib": {"Path"}}
# Nested allowlists: a value of None means a leaf attribute that permits no
# further chaining; a nested dict allowlists the next attribute in the chain.
MODULE_ATTRIBUTES = {
    "argparse": {"ArgumentParser": None},
    "ast": {"AnnAssign": None, "Assert": None, "Assign": None, "Attribute": None, "Call": None,
            "ClassDef": None, "Constant": None, "Div": None, "ExceptHandler": None,
            "FunctionDef": None, "AsyncFunctionDef": None, "Global": None, "Import": None,
            "ImportFrom": None, "Load": None, "MatchAs": None, "MatchStar": None,
            "MatchMapping": None, "Name": None, "Nonlocal": None, "Pow": None, "Raise": None,
            "alias": None, "arg": None, "iter_child_nodes": None, "parse": None, "walk": None},
    "hashlib": {"sha256": None},
    "json": {"dumps": None, "loads": None, "JSONDecodeError": None},
    "os": {"environ": {"get": None, "items": None}, "fspath": None, "getcwd": None,
           "lstat": None,
           "path": {"abspath": None, "isabs": None, "join": None, "normpath": None},
           "sep": None},
    "re": {"fullmatch": None, "search": None},
    "shutil": {"copyfile": None},
    "stat": {"S_IFDIR": None, "S_IFMT": None, "S_IFREG": None, "S_ISDIR": None,
             "S_ISLNK": None, "S_ISREG": None},
    "subprocess": {"PIPE": None, "Popen": None, "run": None, "TimeoutExpired": None},
    "sys": {"executable": None, "exit": None, "flags": {"optimize": None},
            "stdout": {"buffer": {"write": None}}, "warnoptions": None},
    "tempfile": {"TemporaryDirectory": None},
}
BLOCKED = frozenset({
    "float", "complex", "Float", "eval", "exec", "compile", "getattr", "setattr",
    "delattr", "hasattr", "__import__", "importlib", "builtins", "vars", "globals", "locals",
    "__float__", "__complex__", "__builtins__", "numpy", "scipy", "sympy", "decimal",
    "statistics", "format", "memoryview", "pow",
})
HOOK_ERRORS = {"CertificateError", "BadCertificate", "SuiteError", "BundleError"}
TEMP_KEYS = ("TMPDIR", "TEMP", "TMP")
MANIFEST_RECORD = rb"([0-9a-f]{64})  ([A-Za-z0-9_.]+)"
EXPECTED_MATH = {
    "concrete_by_rank": [4, 92, 31232],
    "orbits_by_rank": [2, 6, 36],
    "direct_by_rank": [4, 92, 36],
    "exhaustive_long_circuits": [0, 7, 74529],
    "exhaustive_two_deletions": [0, 42, 6120],
    "balanced_rank_four": 455,
    "balanced_four_long_circuits": 20160,
    "balanced_four_two_deletions": 201600,
    "named_by_rank": {"0": 1, "1": 1, "3": 1, "4": 10, "5": 9, "6": 9},
    "named_count": 31,
    "named_at_least_three_times_rank": 15,
    "named_long_circuits": 5044866,
    "named_split_representatives": 2372,
    "named_two_deletions": 41931,
    "other_fields": 2,
    "prescribed_chord_patterns": 1891,
}
EXPECTED_MUTATIONS = {
    "semantic_pairs": 24, "semantic_mutants": 48, "semantic_kills": 48,
    "semantic_survivors": 0, "semantic_crashes": 0,
    "certificate_cases": 17, "certificate_rejections": 34, "certificate_acceptances": 4,
    "math_crash_controls": 12, "certificate_crash_controls": 12,
    "certificate_stage_bypasses": 12, "crash_as_kill": 0,
}
EXPECTED_GUARDS = {"path": 36, "manifest": 9, "ast": 76, "ast_in_release": 4, "ast_positive": 1,
                   "optimization": 6}


class GuardError(Exception):
    pass


class BundleError(Exception):
    pass


class BundleTimeout(Exception):
    pass


def require(condition, message):
    if not condition:
        raise BundleError(message)


def safe_path(raw, *, directory=False, optional=False):
    raw = os.fspath(raw)
    absolute = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    parts = [component for component in absolute.split(os.sep) if component]
    cursor = os.sep
    try:
        mode = os.lstat(cursor).st_mode
        for index, component in enumerate(parts):
            cursor = os.path.join(cursor, component)
            try:
                mode = os.lstat(cursor).st_mode
            except FileNotFoundError:
                if optional and index == len(parts) - 1:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise GuardError("symlink component")
            if index < len(parts) - 1 and not stat.S_ISDIR(mode):
                raise GuardError("path ancestor must be a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("unexpected path type")
        return Path(absolute).resolve(strict=True)
    except OSError as error:
        raise GuardError("unavailable path") from error


def release_locations(raw, writing):
    own_path = safe_path(__file__)
    spelling = own_path.parent if raw is None else raw
    root = safe_path(spelling, directory=True)
    lexical_root = Path(os.path.abspath(spelling))
    scratch = []
    for key in TEMP_KEYS:
        value = os.environ.get(key)
        if value:
            inspected = safe_path(value, directory=True)
            lexical_temp = Path(os.path.abspath(value))
            if (lexical_temp.is_relative_to(lexical_root) or lexical_temp.is_relative_to(root)
                    or inspected.is_relative_to(root)):
                raise GuardError("temporary directory inside root")
            scratch.append(inspected)
    check_files(root, writing)
    if not scratch:
        for default in ("/dev/shm", "/tmp"):
            try:
                possible = safe_path(default, directory=True)
            except GuardError:
                continue
            if not possible.is_relative_to(root):
                scratch.append(possible)
    if not scratch:
        raise GuardError("no temporary directory outside root")
    return root, scratch[0]


def check_files(root, writing=False):
    optional = {CERTIFICATE, RECEIPT, MANIFEST} if writing else set()
    present = {file.name for file in root.iterdir()}
    if not FILES - optional <= present <= FILES:
        raise GuardError("release file coverage")
    for filename in sorted(present):
        safe_path(root.joinpath(filename))


def digest(content):
    return hashlib.sha256(content).hexdigest()


def manifest_content(root):
    return "".join(f"{digest((root.joinpath(filename)).read_bytes())}  {filename}\n"
                   for filename in COVERED).encode("ascii")


def read_manifest(root):
    with (root.joinpath(MANIFEST)).open("rb") as stream:
        raw = stream.read()
    if b"\r" in raw:
        raise GuardError("manifest requires LF line endings")
    if not raw.endswith(b"\n"):
        raise GuardError("manifest requires a terminal LF")
    records = {}
    for line in raw[:-1].split(b"\n"):
        match = re.fullmatch(MANIFEST_RECORD, line)
        if match is None:
            raise GuardError("malformed manifest record")
        checksum, name = (value.decode("ascii") for value in match.groups())
        if name in records:
            raise GuardError("duplicate manifest entry")
        records[name] = checksum
    if len(records) != 8 or records.keys() != set(COVERED):
        raise GuardError("manifest entry coverage")
    for name, checksum in records.items():
        if digest((root.joinpath(name)).read_bytes()) != checksum:
            raise GuardError("manifest digest mismatch")
    return len(records)


def denied(node, filename, reason):
    raise GuardError(f"AST exactness {filename}:{node.lineno} {reason}")


def verify_import(node, filename):
    if isinstance(node, ast.Import):
        for item in node.names:
            if item.name not in MODULE_ATTRIBUTES or item.asname is not None:
                denied(node, filename, "module import outside allowlist")
    elif isinstance(node, ast.ImportFrom):
        available = FROM_IMPORTS.get(node.module, set())
        if node.level or any(item.name not in available or item.asname is not None for item in node.names):
            denied(node, filename, "named import outside allowlist")


def check_json_hook(call, tree, filename):
    keywords = {item.arg: item.value for item in call.keywords}
    if len(call.args) != 1 or len(call.keywords) != 2 or keywords.keys() != {"parse_float", "parse_constant"}:
        denied(call, filename, "JSON reader requires both exact hooks")
    names = list(keywords.values())
    if any(not isinstance(value, ast.Name) for value in names) or names[0].id != names[1].id:
        denied(call, filename, "JSON hooks must share a named rejecting function")
    name = names[0].id
    definitions = [node for node in ast.walk(tree)
                   if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name == name]
    if len(definitions) != 1 or definitions[0] not in tree.body or not isinstance(definitions[0], ast.FunctionDef):
        denied(call, filename, "JSON hook must have one top-level definition")
    function = definitions[0]
    signature = function.args
    if (function.decorator_list or signature.defaults or signature.kw_defaults or signature.kwonlyargs
            or signature.posonlyargs or signature.vararg or signature.kwarg or len(signature.args) != 1
            or len(function.body) != 1 or not isinstance(function.body[0], ast.Raise)):
        denied(call, filename, "JSON hook must raise unconditionally")
    exception = function.body[0].exc
    if (not isinstance(exception, ast.Call) or not isinstance(exception.func, ast.Name)
            or exception.func.id not in HOOK_ERRORS or len(exception.args) != 1 or exception.keywords
            or not isinstance(exception.args[0], ast.Constant) or type(exception.args[0].value) is not str):
        denied(call, filename, "JSON hook must raise a certificate or bundle error")
    return name


def module_chain(node):
    """Attribute chain rooted at an allowlisted module, root first, or None."""
    chain = []
    cursor = node
    while isinstance(cursor, ast.Attribute):
        chain.append(cursor.attr)
        cursor = cursor.value
    if isinstance(cursor, ast.Name) and cursor.id in MODULE_ATTRIBUTES:
        chain.append(cursor.id)
        chain.reverse()
        return chain
    return None


def scan_exactness(source, filename):
    try:
        syntax = ast.parse(source, filename=filename)
    except SyntaxError as error:
        raise GuardError(f"AST exactness {filename} invalid syntax") from error
    parents = {child: parent for parent in ast.walk(syntax) for child in ast.iter_child_nodes(parent)}
    hooks = set()
    for node in ast.walk(syntax):
        verify_import(node, filename)
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "json":
            if node.attr == "loads":
                call = parents.get(node)
                if not isinstance(call, ast.Call) or call.func is not node:
                    denied(node, filename, "JSON reader must be called directly")
                hooks.add(check_json_hook(call, syntax, filename))
    protected = hooks | MODULE_ATTRIBUTES.keys() | EXACT_MATH | HOOK_ERRORS
    for node in ast.walk(syntax):
        name = None
        if isinstance(node, ast.Name):
            name = node.id
            if name in protected and not isinstance(node.ctx, ast.Load):
                denied(node, filename, "protected binding")
            if name in MODULE_ATTRIBUTES:
                parent = parents.get(node)
                if not isinstance(parent, ast.Attribute) or parent.value is not node:
                    denied(node, filename, "module object cannot escape the allowlist")
        elif isinstance(node, ast.Attribute):
            name = node.attr
            chain = module_chain(node)
            if chain is not None:
                level = MODULE_ATTRIBUTES[chain[0]]
                for attribute in chain[1:]:
                    if not isinstance(level, dict) or attribute not in level:
                        denied(node, filename, "module attribute outside allowlist")
                    level = level[attribute]
                if not isinstance(node.ctx, ast.Load):
                    denied(node, filename, "module attribute outside allowlist")
            if name.startswith("__") or name in {"st_atime", "st_mtime", "st_ctime", "modules",
                                                 "f_globals", "f_locals", "f_builtins", "gi_frame"}:
                denied(node, filename, "reflective or inexact attribute")
        elif isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)):
            name = node.name
            if name in protected:
                denied(node, filename, "protected binding")
        elif isinstance(node, ast.MatchMapping):
            name = node.rest
            if name in protected:
                denied(node, filename, "protected binding")
        elif isinstance(node, ast.arg):
            name = node.arg
            if name in protected:
                denied(node, filename, "protected parameter")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            name = node.name
            if name in protected and name not in hooks | HOOK_ERRORS:
                denied(node, filename, "protected definition")
        if name in BLOCKED:
            denied(node, filename, "blocked identifier")
        if isinstance(node, ast.Constant) and type(node.value) not in {str, bytes, bool, int, type(None)}:
            denied(node, filename, "inexact or unsupported literal")
        if isinstance(node, (ast.Global, ast.Nonlocal, ast.Assert)):
            denied(node, filename, "unsupported binding or optimization-sensitive assertion")
        if isinstance(node, ast.Div):
            denied(parents[node], filename, "true division")
        if isinstance(node, ast.Pow):
            denied(parents[node], filename, "power operator")


def ast_controls():
    blocked = {f"identifier {name}": (f"{name}(0)", "blocked identifier") for name in BLOCKED}
    imports = {
        "plain math": ("import math", "module import"),
        "aliased math": ("import math as m", "module import"),
        "math star": ("from math import *", "named import"),
        "math symbol alias": ("from math import gcd as g", "named import"),
        "inexact math symbol": ("from math import sqrt", "named import"),
        "stdlib alias": ("import json as j", "module import"),
        "relative import": ("from .math import gcd", "named import"),
        "unknown library": ("import operator", "module import"),
        "unsafe JSON import": ("from json import loads", "named import"),
        "unsafe module attribute": ("os.getloadavg()", "module attribute"),
        "escape module object": ("j = json", "module object"),
        "overwrite module": ("json = 0", "protected binding"),
    }
    for module in ("numpy", "scipy", "sympy", "decimal", "statistics", "importlib", "builtins"):
        imports[f"module {module}"] = (f"import {module}", "module import")
    cases = {
        **blocked, **imports,
        "fractional literal": ("x = 1.25", "inexact or unsupported literal"),
        "scientific literal": ("x = 1e3", "inexact or unsupported literal"),
        "imaginary literal": ("x = 1j", "inexact or unsupported literal"),
        "true division": ("x = 2 / 3", "true division"),
        "assertion": ("assert False", "optimization-sensitive assertion"),
        "global binding": ("global x", "unsupported binding"),
        "nonlocal binding": ("def outer():\n    def inner():\n        nonlocal x\n", "unsupported binding"),
        "ordinary power function": ("pow(2, -1)", "blocked identifier"),
        "negative exponent power": ("x = 2 ** -1", "power operator"),
        "plain power operator": ("x = 2 ** 3", "power operator"),
        "chained path attribute": ("os.path.getmtime(p)", "module attribute outside allowlist"),
        "re-exported module attribute": ("os.path.os.getloadavg()",
                                         "module attribute outside allowlist"),
        "environment chain escape": ("os.environ.getcwd()", "module attribute outside allowlist"),
        "stdout chain escape": ("sys.stdout.flush()", "module attribute outside allowlist"),
        "reflective attribute": ("x.__dict__", "reflective or inexact attribute"),
        "inexact stat attribute": ("x.st_mtime", "reflective or inexact attribute"),
        "blocked method": ("x.__float__()", "reflective or inexact attribute"),
        "blocked parameter": ("def f(exec):\n    pass", "blocked identifier"),
        "missing JSON hooks": ("json.loads('1')", "requires both exact hooks"),
        "missing constant hook": ("json.loads('1', parse_float=reject)", "requires both exact hooks"),
        "missing fraction hook": ("json.loads('1', parse_constant=reject)", "requires both exact hooks"),
        "keyword expansion": ("json.loads('1', **kwargs)", "requires both exact hooks"),
        "JSON load variant": ("json.load(stream)", "module attribute"),
        "JSON decoder variant": ("json.JSONDecoder()", "module attribute"),
        "aliased JSON reader": ("reader = json.loads", "called directly"),
        "different hook names": ("json.loads('1', parse_float=a, parse_constant=b)", "named rejecting function"),
        "nonrejecting hooks": (
            "def reject(x):\n    return int(x)\njson.loads('1', parse_float=reject, parse_constant=reject)",
            "must raise unconditionally"),
        "rebound hooks": (
            "def reject(x):\n    raise BundleError('token')\nreject = int\n"
            "json.loads('1', parse_float=reject, parse_constant=reject)", "protected binding"),
        "wrong hook exception": (
            "def reject(x):\n    raise TypeError('token')\n"
            "json.loads('1', parse_float=reject, parse_constant=reject)", "must raise a certificate or bundle error"),
        "invalid source": ("if :", "invalid syntax"),
    }
    accepted = ("from math import isqrt, gcd, lcm, comb, perm, factorial\n"
                "import json\n"
                "def reject(token):\n    raise BundleError('inexact')\n"
                "json.loads('1', parse_float=reject, parse_constant=reject)\n"
                "x = 1 << 3\n")
    scan_exactness(accepted, "allowed.py")
    for label, (source, reason) in cases.items():
        try:
            scan_exactness(source, "control.py")
        except GuardError as error:
            require(reason in str(error), f"AST control {label} rejected incorrectly: {error}")
        else:
            raise BundleError(f"AST control accepted: {label}")
    return sorted(cases)


def child_command(program, root, arguments):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-" + "O" * sys.flags.optimize)
    for warning in sys.warnoptions:
        flags.extend(("-W", warning))
    return [sys.executable, *flags, str(program), "--root", os.fspath(root), *arguments]


def subprocess_check(program, root, args, env=None, timeout=300):
    try:
        return subprocess.run(child_command(program, root, args), capture_output=True,
                              check=False, env=env, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        # subprocess.run kills and reaps the child before re-raising.
        raise BundleTimeout(f"{program.name} exceeded {timeout} seconds") from error


def guard_trial(program, root, arguments, reason, env=None):
    result = subprocess_check(program, root, arguments, env, timeout=30)
    expected = b"GUARD_REJECT: "
    require(result.returncode == 22 and not result.stderr and result.stdout.startswith(expected)
            and reason in result.stdout.decode(), f"live guard control failed for {program.name}: {reason}")


def path_controls(root, temporary, clean_env):
    good = temporary.joinpath("regular")
    good.mkdir()
    for name in COVERED:
        if (root.joinpath(name)).exists():
            shutil.copyfile(root.joinpath(name), good.joinpath(name))
        else:
            (good.joinpath(name)).write_bytes(b"{}\n")
    (good.joinpath(MANIFEST)).write_bytes(manifest_content(good))
    root_link = temporary.joinpath("root-link")
    root_link.symlink_to(good, target_is_directory=True)
    nested = temporary.joinpath("nested")
    nested.mkdir()
    ancestor_link = nested.joinpath("ancestor")
    ancestor_link.symlink_to(temporary, target_is_directory=True)
    dirty = temporary.joinpath("linked-file")
    dirty.mkdir()
    for name in FILES - {"README.md"}:
        shutil.copyfile(good.joinpath(name), dirty.joinpath(name))
    (dirty.joinpath("README.md")).symlink_to(good.joinpath("README.md"))

    def signature():
        return ((good.lstat().st_mtime_ns, good.lstat().st_ctime_ns),
                [(file.name, file.lstat().st_mtime_ns, file.lstat().st_ctime_ns, digest(file.read_bytes()))
                 for file in sorted(good.iterdir())])

    original = signature()
    labels = []
    for filename in SOURCES:
        invoke = root.joinpath(filename)
        flags = ["--pure-math", "--probes"] if filename in ENGINES else ["--check"] if filename == ENTRYPOINT else []
        linked_script = temporary.joinpath("link-" + filename)
        linked_script.symlink_to(invoke)
        for label, program, target in (
            ("symlinked root", invoke, root_link),
            ("symlinked ancestor", invoke, ancestor_link.joinpath(good.name)),
            ("symlink before parent component", invoke, str(ancestor_link) + "/../regular"),
            ("symlinked public file", invoke, dirty),
            ("symlinked entrypoint", linked_script, good),
        ):
            guard_trial(program, target, flags, "symlink component", clean_env)
            labels.append(f"{filename}: {label}")
        for variable in TEMP_KEYS:
            env = {**clean_env, variable: str(good)}
            guard_trial(invoke, good, flags, "temporary directory inside root", env)
            labels.append(f"{filename}: {variable} inside root")
        guard_trial(invoke, good, flags, "symlink component", {**clean_env, "TMPDIR": str(root_link)})
        labels.append(f"{filename}: symlinked temporary directory")
    require(signature() == original, "a path control modified its root")
    return good, labels


def manifest_controls(program, fixture, env):
    manifest = fixture.joinpath(MANIFEST)
    clean = manifest.read_bytes()
    lines = clean.splitlines(keepends=True)
    cases = {
        "CRLF": (clean.replace(b"\n", b"\r\n"), "LF line endings"),
        "stray CR": (b"\r" + clean, "LF line endings"),
        "duplicate": (b"".join(lines[:-1] + [lines[0]]), "duplicate manifest entry"),
        "missing": (b"".join(lines[:-1]), "manifest entry coverage"),
        "extra": (clean + b"0" * 64 + b"  unlisted.txt\n", "manifest entry coverage"),
        "digest": (b"0" * 64 + clean[64:], "manifest digest mismatch"),
        "malformed": (b"?" + clean[1:], "malformed manifest record"),
        "no terminal LF": (clean[:-1], "terminal LF"),
    }
    for tampered, reason in cases.values():
        manifest.write_bytes(tampered)
        guard_trial(program, fixture, ["--check"], reason, env)
    manifest.write_bytes(clean)
    unexpected = fixture.joinpath("unlisted.txt")
    unexpected.write_bytes(b"")
    guard_trial(program, fixture, ["--check"], "release file coverage", env)
    unexpected.unlink()
    return sorted([*cases, "extra public file"])


def in_release_ast_controls(fixture, env):
    for name in SOURCES:
        path = fixture.joinpath(name)
        source = path.read_bytes()
        path.write_bytes(source + b"\nprobe_value = 1.0\n")
        (fixture.joinpath(MANIFEST)).write_bytes(manifest_content(fixture))
        # The unchanged verifier performs each check, including the check of its copy.
        guard_trial(Path(__file__), fixture, ["--check"], f"AST exactness {name}:", env)
        path.write_bytes(source)
    (fixture.joinpath(MANIFEST)).write_bytes(manifest_content(fixture))
    return list(SOURCES)


def optimization_controls(root, env):
    """Run both engines under each optimization level and compare output."""
    labels = []
    for name in ENGINES:
        program = root.joinpath(name)
        outputs = []
        for level, flags in (("plain", []), ("-O", ["-O"]), ("-OO", ["-OO"])):
            command = [sys.executable, "-I", "-B", *flags, str(program),
                       "--root", os.fspath(root), "--pure-math"]
            try:
                result = subprocess.run(command, capture_output=True, check=False,
                                        env=env, timeout=240)
            except subprocess.TimeoutExpired as error:
                raise BundleTimeout(f"optimization control timed out for {name} {level}") from error
            require(result.returncode == 0 and not result.stderr,
                    f"optimization control failed for {name} {level}: "
                    f"{result.stderr.decode()[-400:]}")
            outputs.append(result.stdout)
            labels.append(f"{name}: {level} output parity")
        require(outputs[0] == outputs[1] == outputs[2],
                f"optimization level changed the output of {name}")
    return labels


def all_guards(root, scratch):
    ast_cases = ast_controls()
    environment = {key: value for key, value in os.environ.items() if key not in TEMP_KEYS}
    with tempfile.TemporaryDirectory(prefix="matroid-guards-", dir=scratch) as area:
        directory = safe_path(area, directory=True)
        fixture, path_cases = path_controls(root, directory, environment)
        manifest_cases = manifest_controls(root.joinpath(ENTRYPOINT), fixture, environment)
        release_cases = in_release_ast_controls(fixture, environment)
        optimization_cases = optimization_controls(root, environment)
    cases = dict(path=path_cases, manifest=manifest_cases, ast=ast_cases,
                 ast_in_release=release_cases, ast_positive=["allowed integer math and exact JSON"],
                 optimization=optimization_cases)
    counts = {category: len(labels) for category, labels in cases.items()}
    require(counts == EXPECTED_GUARDS, f"guard coverage changed: {counts}")
    return dict(counts=counts, cases=cases)


def token_error(text):
    raise BundleError("noninteger JSON number")


def decode(content):
    return json.loads(content, parse_float=token_error, parse_constant=token_error)


def canonical(report):
    return (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")


def engine_evidence(root):
    tasks = {name: subprocess.Popen(
        child_command(root.joinpath(name), root, ["--pure-math"]), stdout=subprocess.PIPE, stderr=subprocess.PIPE
    ) for name in ENGINES}
    reports = {}
    for name, task in tasks.items():
        try:
            raw, error = task.communicate(timeout=240)
        except subprocess.TimeoutExpired as error:
            task.kill()
            task.communicate()
            raise BundleTimeout(f"engine {name} exceeded its timeout") from error
        require(task.returncode == 0 and not error, f"exact computation failed for {name}: {error.decode()[-800:]}")
        reports[name] = raw
    primary, oracle = (reports[name] for name in ENGINES)
    require(primary == oracle and canonical(decode(primary)) == primary, "independent evidence differs")
    return primary


def coverage(certificate):
    data = decode(certificate)
    ranks = data["exhaustive"]
    witnesses = data["witnesses"]
    named = list(witnesses.values())
    balanced = data["balanced_four"]
    require([row["rank"] for row in ranks] == [2, 3, 4], "exhaustive rank range")
    require(balanced == [[2, 12, 4, 4, 4, 8, 455]], "balanced rank-four filtration")
    values = dict(
        concrete_by_rank=[row["configurations"] for row in ranks],
        orbits_by_rank=[row["orbits"] for row in ranks],
        direct_by_rank=[row["direct"] for row in ranks],
        exhaustive_long_circuits=[row["long_circuits"] for row in ranks],
        exhaustive_two_deletions=[row["two_deletions"] for row in ranks],
        balanced_rank_four=sum(row[-1] for row in balanced),
        balanced_four_long_circuits=data["balanced_splits"]["long_circuits"],
        balanced_four_two_deletions=data["balanced_splits"]["two_deletions"],
        named_by_rank=dict(Counter(str(row["rank"]) for row in named)),
        named_count=len(named),
        named_at_least_three_times_rank=sum(row["rank"] >= 4 and row["size"] >= 3 * row["rank"] for row in named),
        named_long_circuits=sum(row["long_circuits"] for row in named),
        named_split_representatives=sum(row["split_representatives"] for row in named),
        named_two_deletions=sum(row["two_deletions"] for row in named),
        other_fields=len(data["nonbinary"]),
        prescribed_chord_patterns=data["chord_patterns"],
    )
    require(values == EXPECTED_MATH, f"mathematical coverage changed: {values}")
    return values


def check_prose_and_leaks(root):
    host_paths = ("/" + "home/", "/" + "Users/")
    for filename in sorted(FILES):
        path = root.joinpath(filename)
        if not path.exists():
            continue
        source = path.read_text(encoding="utf-8")
        require(not any(pattern in source for pattern in host_paths)
                and not re.search(r"[A-Za-z]:\\[\w]", source),
                f"absolute host path in {filename}")
        require(chr(0x2013) not in source and chr(0x2014) not in source, f"non-ASCII dash in {filename}")
        if path.suffix == ".md":
            sections = source.split("```")
            require(all(not re.search(r"\s--\s", prose) for prose in sections[::2]),
                    f"spaced double hyphen in {filename}")


def root_signature(root):
    """Timestamps and digests of every release file, to prove the check writes nothing."""
    rows = [("root", root.lstat().st_mtime_ns, root.lstat().st_ctime_ns)]
    for name in sorted(FILES):
        path = root.joinpath(name)
        if path.exists():
            info = path.lstat()
            rows.append((name, info.st_mtime_ns, info.st_ctime_ns, info.st_size,
                         digest(path.read_bytes())))
    return rows


def cache_entries(root):
    """Count bytecode cache artifacts under the root, measured live."""
    return sum(1 for path in root.rglob("*")
               if path.name == "__pycache__" or path.suffix == ".pyc")


def read_only_control(root, scratch, stdout):
    """Re-run the full check from a read-only copy and compare the output."""
    if os.environ.get("MATROID_BUNDLE_RO_CHILD"):
        return
    environment = {key: value for key, value in os.environ.items() if key not in TEMP_KEYS}
    with tempfile.TemporaryDirectory(prefix="matroid-ro-", dir=scratch) as area:
        copy = safe_path(area, directory=True).joinpath("bundle")
        copy.mkdir()
        for name in sorted(FILES):
            shutil.copyfile(root.joinpath(name), copy.joinpath(name))
        for path in sorted(copy.rglob("*")):
            path.chmod(0o444 if path.is_file() else 0o555)
        copy.chmod(0o555)
        command = child_command(copy.joinpath(ENTRYPOINT), copy, ["--check"])
        child_env = {**environment, "TMPDIR": os.fspath(scratch), "MATROID_BUNDLE_RO_CHILD": "1"}
        try:
            try:
                result = subprocess.run(command, capture_output=True, check=False,
                                        env=child_env, timeout=900)
            except subprocess.TimeoutExpired as error:
                raise BundleTimeout("read-only child exceeded its timeout") from error
        finally:
            for path in sorted(copy.rglob("*")):
                path.chmod(0o644 if path.is_file() else 0o755)
            copy.chmod(0o755)
        require(result.returncode == 0 and not result.stderr and result.stdout == stdout,
                f"read-only copy check differed: {result.stdout.decode()[-400:]} "
                f"{result.stderr.decode()[-400:]}")


def announce(math_counts, mutations, guards):
    counts = mutations["counts"]
    lines = [
        "PASS binary circuit splitting and filtration inequality",
        f"Spanning subsets in ranks 2, 3, 4: {math_counts['concrete_by_rank']}",
        f"Coordinate orbits: {math_counts['orbits_by_rank']}",
        f"Balanced rank-four subsets: {math_counts['balanced_rank_four']}",
        f"Named configurations: {math_counts['named_count']}",
        f"Prescribed chord patterns: {math_counts['prescribed_chord_patterns']}",
        f"Semantic mutations killed: {counts['semantic_kills']}/{counts['semantic_mutants']}",
        f"Certificate refusals: {counts['certificate_rejections']} in {counts['certificate_cases']} paired cases",
        f"Crash controls: {counts['math_crash_controls'] + counts['certificate_crash_controls']}, "
        f"crash_as_kill={counts['crash_as_kill']}",
        f"Guard controls: {guards['counts']['path']} path, {guards['counts']['manifest']} manifest, "
        f"{guards['counts']['ast'] + guards['counts']['ast_in_release']} AST negative, "
        f"{guards['counts']['optimization']} optimization",
        "Manifest: 8/8",
    ]
    return ("\n".join(lines) + "\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--root")
    args = parser.parse_args()
    try:
        root, scratch = release_locations(args.root, args.write)
        if args.check:
            read_manifest(root)
            signature = root_signature(root)
        for filename in SOURCES:
            scan_exactness((root.joinpath(filename)).read_text(encoding="utf-8"), filename)
        check_prose_and_leaks(root)
        guards = all_guards(root, scratch)
        certificate_path = root.joinpath(CERTIFICATE)
        if args.write:
            raw = engine_evidence(root)
            certificate_path.write_bytes(raw)
        else:
            raw = certificate_path.read_bytes()
        math_counts = coverage(raw)
        run = subprocess_check(root.joinpath(MUTATOR), root, [], timeout=600)
        require(run.returncode == 0 and not run.stderr, f"mutation replay failed: "
                f"{run.stdout.decode()[-2500:]} {run.stderr.decode()[-1000:]}")
        mutations = decode(run.stdout)
        require(mutations["counts"] == EXPECTED_MUTATIONS, f"mutation coverage changed: {mutations['counts']}")
        stdout = announce(math_counts, mutations, guards)
        receipt = dict(schema=1, mathematics=math_counts, mutation_replay=mutations, guards=guards,
                       manifest_entries=len(COVERED), python_cache_entries=cache_entries(root),
                       stdout_sha256=digest(stdout))
        receipt_bytes = canonical(receipt)
        if args.write:
            (root.joinpath(RECEIPT)).write_bytes(receipt_bytes)
            (root.joinpath(MANIFEST)).write_bytes(manifest_content(root))
        else:
            require((root.joinpath(RECEIPT)).read_bytes() == receipt_bytes, "live receipt differs from release receipt")
            read_only_control(root, scratch, stdout)
        check_files(root)
        require(read_manifest(root) == 8, "manifest must cover eight files")
        check_prose_and_leaks(root)
        if args.check:
            require(root_signature(root) == signature, "the check modified the release root")
        sys.stdout.buffer.write(stdout)
        return 0
    except BundleTimeout as error:
        print(f"TIMEOUT: {error}")
        return 25
    except GuardError as error:
        print(f"GUARD_REJECT: {error}")
        return 22
    except BundleError as error:
        print(f"BUNDLE_REJECT: {error}")
        return 24


if __name__ == "__main__":
    sys.exit(main())
