"""Check the exact-arithmetic bundle and its reproducible manifest."""

import argparse
import ast
import json
import os
import stat
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from re import fullmatch
from tempfile import TemporaryDirectory


SOURCES = ("verify_hypergraph_bounds.py", "independent_oracle.py",
           "mutate_hypergraph_bounds.py", "verify_bundle.py")
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
CERT = "CERTIFICATES.json"
PAYLOAD = frozenset((*SOURCES, "README.md", "MANUSCRIPT.md", CERT, RECEIPT))
ALL_FILES = PAYLOAD | {MANIFEST}
ENTRY_FILES = ALL_FILES - {RECEIPT, MANIFEST}
EXPECTED_TRIALS = {
    "paired_mechanisms": 26, "source_mutations": 52, "source_kills": 52,
    "source_survivors": 0, "certificate_cases": 19, "certificate_rejections": 38,
    "round_trip_acceptances": 2, "math_crashes": 12, "certificate_crashes": 12,
    "crash_as_kill": 0, "optimize_parity": 4,
}
EXPECTED_COVERAGE = {
    "witnesses": 4, "local_patterns": 11, "finite_bound_rows": 62,
    "flag_denominators": 6, "mixed_assignments": 30, "explicit_recursive_graphs": 7,
    "convergents": 12, "source_files": 4, "manifest_entries": 8,
}
AST_NEGATIVE_FLOOR = 93
GUARD_NEGATIVE_FLOOR = 54
CHILD_TIMEOUT = 60
SUITE_TIMEOUT = 900
POWER_EXPONENT_LIMIT = 1024

ALLOWED_IMPORTS = {
    "argparse": {"ArgumentParser"},
    "ast": {"parse", "walk", "iter_child_nodes", "Attribute", "Call", "Constant", "ExceptHandler",
            "FunctionDef", "Import", "ImportFrom", "Load", "Name", "Raise", "arg", "Assign",
            "AugAssign", "BinOp", "Pow", "Sub", "USub", "UnaryOp", "Return", "For", "With",
            "withitem", "comprehension", "Tuple", "List", "Set", "Dict", "IfExp"},
    "json": {"dumps", "loads"},
    "os": {"environ", "lstat", "path", "open", "fdopen", "O_WRONLY", "O_CREAT", "O_TRUNC",
           "O_NOFOLLOW", "access", "W_OK"},
    "stat": {"S_ISLNK", "S_ISREG"},
    "subprocess": {"run", "TimeoutExpired"},
    "sys": {"executable", "flags", "warnoptions"},
}
ALLOWED_FROM = {
    "concurrent.futures": {"ThreadPoolExecutor"},
    "copy": {"deepcopy"},
    "fractions": {"Fraction"},
    "hashlib": {"sha256"},
    "itertools": {"combinations", "permutations", "product"},
    "math": {"isqrt", "gcd", "lcm", "comb", "perm", "factorial"},
    "pathlib": {"Path"},
    "re": {"fullmatch"},
    "tempfile": {"TemporaryDirectory"},
}
BLOCKED = frozenset((
    "float", "complex", "eval", "exec", "compile", "getattr", "setattr", "__import__",
    "importlib", "builtins", "vars", "globals", "locals", "__float__", "numpy", "scipy",
    "sympy", "decimal", "statistics", "pow", "truediv",
))
ALLOWED_SYNTAX = frozenset((
    "Module", "Expr", "Constant", "Name", "List", "Tuple", "Set", "Dict", "Subscript", "Slice",
    "Attribute", "Load", "Store", "Starred", "Assign", "AugAssign", "Return", "Raise", "Yield",
    "Import", "ImportFrom", "alias", "FunctionDef", "ClassDef", "arguments", "arg", "Call", "keyword",
    "If", "IfExp", "For", "While", "Try", "ExceptHandler", "With", "withitem", "Break", "Continue", "Pass",
    "ListComp", "SetComp", "DictComp", "GeneratorExp", "comprehension", "JoinedStr", "FormattedValue",
    "BinOp", "BoolOp", "UnaryOp", "Compare", "Add", "Sub", "Mult", "FloorDiv", "Mod", "Pow",
    "BitAnd", "BitOr", "BitXor", "LShift", "RShift", "And", "Or", "Not", "USub", "UAdd",
    "Eq", "NotEq", "Lt", "LtE", "Gt", "GtE", "Is", "IsNot", "In", "NotIn",
))
SPECIAL = frozenset(("__file__", "__name__", "__doc__"))
GUARDED_NAMES = frozenset((*ALLOWED_IMPORTS, "reject_number", "unique_object", "ValueError"))
ALLOWED_CHAINS = frozenset(
    (module, attribute)
    for module, attributes in ALLOWED_IMPORTS.items()
    for attribute in attributes
) | frozenset((("os", "path", "join"), ("sys", "flags", "optimize")))
MODULE_VALUED_CHAINS = frozenset((("os", "path"),))
LABEL_CODES = {"MATH-REJECT": 2, "CERTIFICATE-REJECT": 3, "GUARD-REJECT": 4, "TIMEOUT": 5}


class GuardFailure(Exception):
    pass


class ChildFailure(Exception):
    pass


def check(condition, reason):
    if not condition:
        raise GuardFailure(reason)


def attribute_chain(node):
    attrs = []
    current = node
    while isinstance(current, ast.Attribute):
        attrs.append(current.attr)
        current = current.value
    root = current.id if isinstance(current, ast.Name) else None
    return root, tuple(reversed(attrs))


def module_valued(expr):
    if isinstance(expr, ast.Attribute):
        root, attrs = attribute_chain(expr)
        return root is not None and (root, *attrs) in MODULE_VALUED_CHAINS
    if isinstance(expr, (ast.List, ast.Tuple, ast.Set)):
        return any(module_valued(item) for item in expr.elts)
    if isinstance(expr, ast.Dict):
        return any(module_valued(value) for value in expr.values)
    if isinstance(expr, ast.BinOp):
        return module_valued(expr.left) or module_valued(expr.right)
    if isinstance(expr, ast.UnaryOp):
        return module_valued(expr.operand)
    if isinstance(expr, ast.IfExp):
        return module_valued(expr.body) or module_valued(expr.orelse)
    return False


def child_failure(result, name):
    token = result.stdout.split(" ", 1)[0] if result.stdout else ""
    if token in LABEL_CODES and result.returncode == LABEL_CODES[token] and not result.stderr:
        return ChildFailure(result.stdout.strip())
    return ChildFailure("GUARD-REJECT unexpected child result from " + name)


def inspect_path(path):
    original = Path(path)
    if not original.is_absolute():
        original = Path.cwd().joinpath(original)
    current = Path(original.anchor)
    check(not stat.S_ISLNK(os.lstat(current).st_mode), "symlink component")
    for part in original.parts[1:]:
        current = current.joinpath(part)
        check(not stat.S_ISLNK(os.lstat(current).st_mode), "symlink component")
    return original, original.resolve(strict=True)


def valid_temp_parent(raw_root, root):
    preferred = []
    for key in ("TMPDIR", "TEMP", "TMP"):
        if key in os.environ:
            requested, actual = inspect_path(os.environ[key])
            check(not requested.is_relative_to(raw_root) and not requested.is_relative_to(root)
                  and not actual.is_relative_to(root), "temporary path inside root")
            check(actual.is_dir(), "temporary path must be a directory")
            preferred.append(actual)
    if preferred:
        return preferred[0]
    for location in ("/dev/shm", "/tmp", "/var/tmp"):
        try:
            raw, actual = inspect_path(location)
        except (GuardFailure, OSError, RuntimeError):
            continue
        if raw.is_relative_to(raw_root) or actual.is_relative_to(root):
            continue
        if actual.is_dir() and os.access(actual, os.W_OK):
            return actual
    raise GuardFailure("no temporary directory outside root")


def inventory(root, writing):
    names = {file.name for file in root.iterdir()}
    check(ENTRY_FILES <= names <= ALL_FILES if writing else names == ALL_FILES, "bundle file coverage")
    for name in names:
        _, actual = inspect_path(root.joinpath(name))
        check(stat.S_ISREG(os.lstat(actual).st_mode), "expected a regular file")


def reject_number(token):
    raise ValueError("noninteger JSON number")


def unique_object(pairs):
    data = {}
    for key, value in pairs:
        check(key not in data, "duplicate JSON key")
        data[key] = value
    return data


def exact_json(payload):
    return json.loads(payload, parse_float=reject_number, parse_constant=reject_number,
                      object_pairs_hook=unique_object)


def stable_json(value):
    return json.dumps(value, sort_keys=True, indent=2) + "\n"


def identifier(name):
    check(name not in BLOCKED, "blocked name")
    check(not name.startswith("__") or name in SPECIAL, "private name")


def exact_ast(source):
    tree = ast.parse(source)
    parent = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
    functions = {}
    decoder_calls = []
    for node in ast.walk(tree):
        syntax = type(node).__name__
        check(syntax in ALLOWED_SYNTAX, "syntax " + syntax)
        if isinstance(node, ast.Constant):
            check(type(node.value) in (int, bool, type(None), str, bytes), "inexact literal")
        if isinstance(node, ast.Import):
            for binding in node.names:
                check(binding.name in ALLOWED_IMPORTS and binding.asname is None, "module import")
        if isinstance(node, ast.ImportFrom):
            check(node.level == 0 and node.module in ALLOWED_FROM, "from import")
            for binding in node.names:
                check(binding.name in ALLOWED_FROM[node.module] and binding.asname is None,
                      "imported name")
        if isinstance(node, ast.FunctionDef):
            identifier(node.name)
            for default in node.args.defaults:
                check(not module_valued(default), "module alias")
            if node.name in GUARDED_NAMES:
                check(node.name in {"reject_number", "unique_object"} and parent[node] is tree
                      and node.name not in functions, "guard binding")
                functions[node.name] = node
        if isinstance(node, ast.arg):
            identifier(node.arg)
            check(node.arg not in GUARDED_NAMES, "guard binding")
        if isinstance(node, ast.ExceptHandler) and node.name is not None:
            identifier(node.name)
            check(node.name not in GUARDED_NAMES, "guard binding")
        if syntax == "ClassDef":
            identifier(node.name)
            check(node.name not in GUARDED_NAMES, "guard binding")
        if isinstance(node, ast.Name):
            identifier(node.id)
            if not isinstance(node.ctx, ast.Load):
                check(node.id not in GUARDED_NAMES, "guard binding")
            if node.id in ALLOWED_IMPORTS:
                check(isinstance(parent[node], ast.Attribute), "module access")
        if isinstance(node, ast.Attribute):
            identifier(node.attr)
            check(node.attr not in SPECIAL or
                  (node.attr == "__name__" and isinstance(node.value, ast.Call)
                   and isinstance(node.value.func, ast.Name) and node.value.func.id == "type"),
                  "special attribute")
            root, attrs = attribute_chain(node)
            if root in ALLOWED_IMPORTS:
                check((root, *attrs) in ALLOWED_CHAINS and isinstance(node.ctx, ast.Load),
                      "module attribute")
                if root == "json":
                    call = parent[node]
                    check(isinstance(call, ast.Call) and call.func is node, "indirect JSON")
                    if attrs == ("loads",):
                        decoder_calls.append(call)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            for part in ast.walk(node.right):
                check(not (isinstance(part, ast.UnaryOp) and isinstance(part.op, ast.USub))
                      and not (isinstance(part, ast.BinOp)
                               and isinstance(part.op, (ast.Sub, ast.Pow))), "power exponent")
                if isinstance(part, ast.Constant):
                    check(type(part.value) is int and 0 <= part.value <= POWER_EXPONENT_LIMIT,
                          "power exponent")
        if isinstance(node, (ast.Assign, ast.AugAssign)) and module_valued(node.value):
            check(False, "module alias")
        if isinstance(node, ast.Return) and node.value is not None and module_valued(node.value):
            check(False, "module alias")
        if isinstance(node, (ast.For, ast.comprehension)) and module_valued(node.iter):
            check(False, "module alias")
        if isinstance(node, ast.With):
            for item in node.items:
                check(not module_valued(item.context_expr), "module alias")
        if isinstance(node, ast.Call):
            for arg in node.args:
                check(not module_valued(arg), "module alias")
            for keyword in node.keywords:
                check(not module_valued(keyword.value), "module alias")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            check(node.func.id not in BLOCKED, "blocked call")
    for call in decoder_calls:
        hooks = {keyword.arg: keyword.value for keyword in call.keywords}
        expected = {"parse_float": "reject_number", "parse_constant": "reject_number",
                    "object_pairs_hook": "unique_object"}
        check(len(call.args) == 1 and type(call.args[0]).__name__ != "Starred"
              and len(call.keywords) == len(expected) and set(hooks) == set(expected), "JSON hooks")
        check(all(isinstance(hooks[k], ast.Name) and hooks[k].id == name
                  for k, name in expected.items()), "JSON hook targets")
        check(set(expected.values()) <= functions.keys(), "JSON hook definitions")
        rejecting = functions["reject_number"].body
        check(len(rejecting) == 1 and isinstance(rejecting[0], ast.Raise)
              and rejecting[0].cause is None and isinstance(rejecting[0].exc, ast.Call)
              and isinstance(rejecting[0].exc.func, ast.Name)
              and rejecting[0].exc.func.id == "ValueError", "JSON number rejection")


def ast_controls():
    hooks = ('import json\ndef reject_number(x):\n    raise ValueError("number")\n'
             'def unique_object(x):\n    return dict(x)\n')
    correct = ("json.loads(payload, parse_float=reject_number, parse_constant=reject_number,"
               " object_pairs_hook=unique_object)")
    exact_ast(hooks + correct)
    exact_ast("from math import isqrt, gcd, lcm, comb, perm, factorial")
    cases = [(name + "(0)", "blocked") for name in sorted(BLOCKED)]
    cases += [("item." + name, "blocked") for name in sorted(BLOCKED)]
    cases += [
        ("import " + name, "module import")
        for name in ("math", "builtins", "importlib", "numpy", "scipy", "sympy", "decimal", "statistics")
    ]
    cases += [
        ("x = 1.0", "inexact literal"), ("x = 1e3", "inexact literal"),
        ("x = 1j", "inexact literal"), ("x = 1 / 2", "syntax Div"),
        ("assert False", "syntax Assert"), ("import json as codec", "module import"),
        ("from math import *", "imported name"), ("from math import sqrt", "imported name"),
        ("from math import gcd as g", "imported name"), ("from math import isqrt, sqrt", "imported name"),
        ("from .math import comb", "from import"), ("from json import loads", "from import"),
        ("import json\njson.load(payload)", "module attribute"),
        ("import json\njson.JSONDecoder()", "module attribute"),
        ("import json\nalias = json.loads", "indirect JSON"),
        ("import json\nalias = json", "module access"),
        ("import json\njson.loads = alias", "module attribute"),
        ("import json\njson = alias", "guard binding"),
        ("import json\ndef proxy(json):\n    return json.loads(payload)", "guard binding"),
        (hooks + "json.loads(payload)", "JSON hooks"),
        (hooks + correct.replace("parse_float=reject_number, ", ""), "JSON hooks"),
        (hooks + correct.replace("parse_constant=reject_number, ", ""), "JSON hooks"),
        (hooks + correct.replace(", object_pairs_hook=unique_object", ""), "JSON hooks"),
        (hooks + correct.replace("parse_float=reject_number", "parse_float=int"), "JSON hook targets"),
        (hooks + correct.replace("parse_constant=reject_number", "parse_constant=int"), "JSON hook targets"),
        (hooks + correct.replace("object_pairs_hook=unique_object", "object_pairs_hook=dict"), "JSON hook targets"),
        (hooks + correct.replace("payload, ", "*payload, "), "JSON hooks"),
        ("import json\n" + correct, "JSON hook definitions"),
        (hooks.replace('raise ValueError("number")', "return x") + correct, "JSON number rejection"),
        (hooks + "reject_number = int\n" + correct, "guard binding"),
        ("async def unexpected():\n    return 1", "syntax AsyncFunctionDef"),
        ("2 ** -1", "power exponent"),
        ("2 ** (0 - 1)", "power exponent"),
        ("2 ** 3 ** 2", "power exponent"),
        ("2 ** 1025", "power exponent"),
        ("import os\nos.path.os.sys.modules", "module attribute"),
        ("import os\nalias = os.path", "module alias"),
        ("import os\ndef proxy(x):\n    return x\nproxy(os.path)", "module alias"),
        ("import os\ndef f(x=os.path):\n    return x", "module alias"),
        ("import os\nfor item in [os.path]:\n    pass", "module alias"),
        ("import operator", "module import"),
        ("import fractions", "module import"),
        ("from fractions import gcd", "imported name"),
    ]
    rejected = 0
    for source, reason in cases:
        try:
            exact_ast(source)
        except GuardFailure as error:
            check(str(error).startswith(reason), "unexpected AST rejection")
            rejected += 1
        else:
            raise GuardFailure("AST negative control accepted")
    return rejected


def manifest_entries(raw):
    check(b"\r" not in raw and raw.endswith(b"\n"), "manifest line endings")
    entries = {}
    for row in raw[:-1].decode("ascii").split("\n"):
        match = fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_.]+)", row)
        check(match is not None, "manifest entry syntax")
        digest, name = match.groups()
        check(name not in entries, "manifest duplicate")
        entries[name] = digest
    check(set(entries) == PAYLOAD and len(entries) == 8, "manifest coverage")
    return entries


def digest(payload):
    return sha256(payload).hexdigest()


def current_hashes(root):
    return {name: digest(root.joinpath(name).read_bytes()) for name in sorted(PAYLOAD)}


def manifest_bytes(hashes):
    return "".join(f"{sha}  {name}\n" for name, sha in sorted(hashes.items())).encode("ascii")


def checked_manifest(root):
    with root.joinpath(MANIFEST).open("rb") as file:
        entries = manifest_entries(file.read())
    check(entries == current_hashes(root), "manifest digest mismatch")


def child_run(script, root, extra=(), env=None, timeout=CHILD_TIMEOUT, optimize=None):
    options = ["-I", "-B", *(["-O"] * (sys.flags.optimize if optimize is None else optimize))]
    for warning in sys.warnoptions:
        options.extend(("-W", warning))
    command = [sys.executable, *options, str(script), "--root", str(root), *extra]
    try:
        return subprocess.run(command, env=env, capture_output=True, text=True,
                              timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        raise ChildFailure("TIMEOUT " + script.name + " exceeded " + str(timeout) + " seconds")


def negative_child(script, target, reason, extra=(), env=None):
    seen = child_run(script, target, extra, env)
    check(seen.returncode == 4 and not seen.stderr and seen.stdout.startswith("GUARD-REJECT ")
          and seen.stdout.rstrip().endswith(reason),
          f"guard control {script.name} {reason} got {seen.returncode} {seen.stdout!r} {seen.stderr!r}")
    return 1


def guard_controls(root, work):
    clone = work.joinpath("plain")
    clone.mkdir()
    for name in sorted(ENTRY_FILES):
        clone.joinpath(name).write_bytes(root.joinpath(name).read_bytes())
    clone.joinpath(RECEIPT).write_bytes(b"{}\n")
    manifest = clone.joinpath(MANIFEST)
    expected = manifest_bytes(current_hashes(clone))
    manifest.write_bytes(expected)
    checked_manifest(clone)

    root_alias = work.joinpath("linked-root")
    root_alias.symlink_to(clone, target_is_directory=True)
    parent_alias = work.joinpath("linked-parent")
    parent_alias.symlink_to(work, target_is_directory=True)
    script_links = work.joinpath("entry-links")
    script_links.mkdir()
    certificate = clone.joinpath(CERT)
    original = work.joinpath("original.json")
    original.write_bytes(certificate.read_bytes())
    count = 0
    for name in SOURCES:
        script = root.joinpath(name)
        extra = ("--check",) if name == SOURCES[-1] else ()
        entry_link = script_links.joinpath(name)
        entry_link.symlink_to(script)
        count += negative_child(script, root_alias, "symlink component", extra)
        count += negative_child(script, parent_alias.joinpath("plain"), "symlink component", extra)
        count += negative_child(script, parent_alias.joinpath("..", work.name, "plain"),
                                "symlink component", extra)
        count += negative_child(entry_link, clone, "symlink component", extra)
        certificate.unlink()
        certificate.symlink_to(original)
        count += negative_child(script, clone, "symlink component", extra)
        certificate.unlink()
        certificate.write_bytes(original.read_bytes())
        for var in ("TMPDIR", "TEMP", "TMP"):
            env = dict(os.environ)
            env[var] = str(clone)
            count += negative_child(script, clone, "temporary path inside root", extra, env)
        env = dict(os.environ)
        env["TMPDIR"] = str(clone.joinpath(".."))
        count += negative_child(script, clone, "temporary path inside root", extra, env)
        env["TMPDIR"] = str(clone.parent.joinpath("plain", "..", "plain"))
        count += negative_child(script, clone, "temporary path inside root", extra, env)
        env["TMPDIR"] = str(work.joinpath("..", work.name, "plain"))
        count += negative_child(script, clone, "temporary path inside root", extra, env)

    bundle = root.joinpath(SOURCES[-1])
    first = expected.splitlines(keepends=True)[0]
    bad_manifests = (
        (expected.replace(b"\n", b"\r\n"), "manifest line endings"),
        (expected + first, "manifest duplicate"),
        (expected[len(first):], "manifest coverage"),
        (expected + b"0" * 64 + b"  extra\n", "manifest coverage"),
        (b"z" + expected[1:], "manifest entry syntax"),
        (b"0" * 64 + expected[64:], "manifest digest mismatch"),
        (expected.rstrip(b"\n"), "manifest line endings"),
        (expected.replace(b"\n", b"\x0b", 1), "manifest entry syntax"),
    )
    for raw, reason in bad_manifests:
        manifest.write_bytes(raw)
        count += negative_child(bundle, clone, reason, ("--check",))
    manifest.write_bytes(expected)
    leaked = clone.joinpath("extra.pyc")
    leaked.touch()
    count += negative_child(bundle, clone, "bundle file coverage", ("--check",))
    leaked.unlink()
    certificate.unlink()
    count += negative_child(bundle, clone, "bundle file coverage", ("--check",))
    certificate.write_bytes(original.read_bytes())
    checked_manifest(clone)
    return count


def audit(root, temp_parent):
    for name in SOURCES:
        exact_ast(root.joinpath(name).read_bytes())
    ast_count = ast_controls()
    check(ast_count == AST_NEGATIVE_FLOOR, "AST control count: " + str(ast_count))
    with TemporaryDirectory(prefix="hypergraph-guards-", dir=temp_parent) as directory:
        guard_count = guard_controls(root, Path(directory))
    check(guard_count == GUARD_NEGATIVE_FLOOR, "guard control count: " + str(guard_count))
    for script, engine in zip(SOURCES, ("primary", "oracle")):
        result = child_run(root.joinpath(script), root)
        expected = (0, "CERTIFICATE-PASS " + engine + "\n", "")
        if (result.returncode, result.stdout, result.stderr) != expected:
            raise child_failure(result, engine)
        for level in (0, 1):
            forced = child_run(root.joinpath(script), root, optimize=level)
            if (forced.returncode, forced.stdout, forced.stderr) != expected:
                raise child_failure(forced, engine + " optimize " + str(level))
    suite = child_run(root.joinpath(SOURCES[2]), root, timeout=SUITE_TIMEOUT)
    if suite.returncode != 0 or suite.stderr:
        raise child_failure(suite, "mutation suite")
    counts = exact_json(suite.stdout)
    check(counts == EXPECTED_TRIALS, "mutation coverage")
    certificate = exact_json(root.joinpath(CERT).read_bytes().decode("utf-8"))
    coverage = {
        "witnesses": len(certificate["witnesses"]),
        "local_patterns": len(certificate["local_patterns"]),
        "finite_bound_rows": len(certificate["edge_bound"]),
        "flag_denominators": len(certificate["flag_samples"][0]),
        "mixed_assignments": certificate["mixed_assignments"],
        "explicit_recursive_graphs": len(certificate["recursive_examples"]),
        "convergents": len(certificate["convergents"]),
        "source_files": len(SOURCES),
        "manifest_entries": len(PAYLOAD),
    }
    check(coverage == EXPECTED_COVERAGE, "mathematical coverage")
    return {
        "manuscript_claims": {
            "status": "stated in MANUSCRIPT.md; not derived by this receipt",
            "three_edges_on_four_vertices": {
                "finite_upper_bound": "floor(n^2(n-1)/18)", "turan_upper_bound": "1/3",
            },
            "tight_five_cycle": {
                "recursive_optimum": "2*sqrt(3)-3", "recursive_weight": "(sqrt(3)-1)/2",
            },
        },
        "coverage": coverage,
        "trials": counts,
        "guards": {"ast_negative_controls": ast_count, "path_and_manifest_negative_controls": guard_count},
    }


def recording(root, filename, content):
    target = root.joinpath(filename)
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW
    with os.fdopen(os.open(target, flags, 0o644), "wb") as handle:
        handle.write(content)


def run(writing, root, parent):
    inventory(root, writing)
    if not writing:
        checked_manifest(root)
    report = audit(root, parent)
    output = stable_json(report)
    receipt = dict(report)
    receipt["check_stdout_sha256"] = digest(output.encode("utf-8"))
    receipt_bytes = stable_json(receipt).encode("utf-8")
    if writing:
        recording(root, RECEIPT, receipt_bytes)
        recording(root, MANIFEST, manifest_bytes(current_hashes(root)))
        inventory(root, False)
        checked_manifest(root)
    else:
        check(root.joinpath(RECEIPT).read_bytes() == receipt_bytes, "receipt mismatch")
    print(output, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--write", action="store_true")
    args = parser.parse_args()
    try:
        script, _ = inspect_path(__file__)
        raw, root = inspect_path(args.root or script.parent)
        check(root.is_dir(), "root must be a directory")
        parent = valid_temp_parent(raw, root)
        run(args.write, root, parent)
    except ChildFailure as error:
        text = str(error)
        print(text)
        return LABEL_CODES.get(text.split(" ", 1)[0], 4)
    except (GuardFailure, OSError, ValueError) as error:
        message = "path" if isinstance(error, OSError) else str(error)
        print("GUARD-REJECT", message)
        return 4
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
