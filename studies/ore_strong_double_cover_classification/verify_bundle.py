"""Check or seal the self-contained double-cover verification bundle."""

import argparse
import ast
import hashlib
import json
import os
import stat
import subprocess
import sys
from pathlib import Path
from types import ModuleType


MANIFEST = "SHA256SUMS.txt"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
SOURCE_FILES = {"verify_ore_strong.py", "independent_oracle.py", "mutate_ore_strong.py", "verify_bundle.py"}
GENERATED = {CERTIFICATE, RECEIPT, MANIFEST}
INVENTORY = SOURCE_FILES | GENERATED | {"README.md", "MANUSCRIPT.md"}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MODULES = {"argparse", "ast", "collections", "fractions", "functools", "hashlib", "itertools",
           "json", "math", "os", "pathlib", "stat", "subprocess", "sys", "types"}
EXACT_MODULE_APIS = {"math": {"isqrt"}, "fractions": {"Fraction"}}
INEXACT_NAMES = {"float", "complex", "Decimal", "pow", "eval", "__import__", "getattr"}
INEXACT_ATTRIBUTES = INEXACT_NAMES | {"sqrt", "fsum", "hypot", "truediv", "true_divide", "from_float"}
ALLOWED_DUNDER_NAMES = {"__file__", "__name__", "__doc__"}
ALLOWED_DUNDER_ATTRIBUTES = {"__file__", "__name__"}


class BundleRejection(Exception):
    """The package layout, exactness, evidence or manifest failed verification."""


def require(condition, message):
    if not condition:
        raise BundleRejection(message)


def root_directory(argument):
    requested = Path(argument)
    current = Path(requested.anchor) if requested.is_absolute() else Path.cwd()
    parts = requested.parts[1:] if requested.is_absolute() else requested.parts
    for component in parts:
        candidate = current.joinpath(component)
        kind = os.lstat(candidate).st_mode
        require(not stat.S_ISLNK(kind), f"symlinked root path: {candidate}")
        require(stat.S_ISDIR(kind), f"root path is not a directory: {candidate}")
        current = candidate
    # Resolve only after lstat has ruled out symlinks, including those followed by '..'.
    root = current.resolve(strict=True)
    for variable in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(variable)
        if value:
            temp_root = Path(value).resolve()
            require(not temp_root.is_relative_to(root), f"{variable} points inside the bundle")
    return root


def check_inventory(root, writing):
    names = set()
    for entry in root.iterdir():
        name = entry.name
        kind = os.lstat(entry).st_mode
        require(name in INVENTORY, f"unlisted bundle entry: {name}")
        require(stat.S_ISREG(kind), f"bundle entry is not a regular file: {name}")
        names.add(name)
    required = INVENTORY - GENERATED if writing else INVENTORY
    missing = required - names
    require(not missing, f"missing bundle files: {', '.join(sorted(missing))}")


def scan_source(source, name):
    tree = ast.parse(source, filename=name)
    module_aliases = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for module in node.names:
                require(module.name in MODULES, f"disallowed import: {name}:{node.lineno}: {module.name}")
                if module.name in EXACT_MODULE_APIS:
                    module_aliases[module.asname or module.name] = module.name
        elif isinstance(node, ast.ImportFrom):
            require(node.level == 0 and node.module in MODULES,
                    f"disallowed import: {name}:{node.lineno}: {node.module}")
            if node.module in EXACT_MODULE_APIS:
                require(all(item.name in EXACT_MODULE_APIS[node.module] for item in node.names),
                        f"disallowed numeric import: {name}:{node.lineno}")
            require(all(item.name != "*" for item in node.names),
                    f"wildcard import: {name}:{node.lineno}")
    for node in ast.walk(tree):
        line = getattr_line(node)
        address = f"{name}:{line}"
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, bool, type(None), str, bytes, type(Ellipsis)),
                    f"inexact numeric literal: {address}")
        elif isinstance(node, ast.Name):
            require(node.id not in INEXACT_NAMES, f"disallowed numeric or dynamic API: {address}: {node.id}")
            if node.id.startswith("__") and node.id.endswith("__"):
                require(node.id in ALLOWED_DUNDER_NAMES, f"disallowed dunder name: {address}: {node.id}")
        elif isinstance(node, ast.Attribute):
            require(node.attr not in INEXACT_ATTRIBUTES, f"disallowed numeric API: {address}: {node.attr}")
            if node.attr.startswith("__") and node.attr.endswith("__"):
                require(node.attr in ALLOWED_DUNDER_ATTRIBUTES,
                        f"disallowed dunder attribute: {address}: {node.attr}")
            if isinstance(node.value, ast.Name) and node.value.id in module_aliases:
                api = EXACT_MODULE_APIS[module_aliases[node.value.id]]
                require(node.attr in api, f"disallowed numeric module API: {address}: {node.attr}")
        elif isinstance(node, ast.Call):
            # Dynamic execution is allowed only through the compiled-source loader pattern.
            if isinstance(node.func, ast.Name) and node.func.id == "exec":
                require(bool(node.args) and isinstance(node.args[0], ast.Call)
                        and isinstance(node.args[0].func, ast.Name)
                        and node.args[0].func.id == "compile",
                        f"exec without compiled source: {address}")
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            require(not isinstance(node.op, ast.Div), f"true division: {address}")
            if isinstance(node.op, ast.Pow):
                exponent = node.right if isinstance(node, ast.BinOp) else node.value
                require(isinstance(exponent, ast.Constant) and type(exponent.value) is int
                        and exponent.value >= 0, f"unchecked exponent: {address}")
        elif isinstance(node, ast.Assert):
            raise BundleRejection(f"assert is elided under optimization: {address}")


def getattr_line(node):
    # Operator and context nodes have no source position.
    return vars(node).get("lineno", 0)


def exactness_controls():
    rejected = 0
    cases = ("x = 0.5", "x = 1j", "x = float(3)", "x = 3 / 2", "x = 3; x /= 2",
             "x = 3 ** -1", "x = 3; x **= -1", "x = 3 ** exponent",
             "import math as m; x = m.sqrt(4)", "from math import sqrt as root",
             "from math import sin", "from decimal import Decimal", "assert 1 == 1",
             "x = eval('1')", "x = exec('y = 1')", "x = (3).__truediv__(2)",
             "x = (3).__pow__(2)", "x = __truediv__(3, 2)")
    for source in cases:
        try:
            scan_source(source, "<exactness control>")
        except BundleRejection:
            rejected += 1
        else:
            raise BundleRejection(f"exactness control survived: {source}")
    scan_source("from fractions import Fraction\nfrom math import isqrt\nx = Fraction(isqrt(9), 2)\n"
                "y = 3 ** 2\nexec(compile('z = 1', '<control>', 'exec'), {})\nw = __file__\n",
                "<exactness positive control>")
    return rejected


def sha256(contents):
    return hashlib.sha256(contents).hexdigest()


def manifest_bytes(root):
    return "".join(f"{sha256((root.joinpath(name)).read_bytes())}  {name}\n"
                   for name in sorted(INVENTORY - {MANIFEST})).encode()


def manifest_matches(root):
    return (root.joinpath(MANIFEST)).read_bytes() == manifest_bytes(root)


def expect_rejection(label, function, *args):
    try:
        function(*args)
    except BundleRejection:
        return
    raise BundleRejection(f"guard control survived: {label}")


def remove_tree(root):
    for directory, subdirs, files in os.walk(root, topdown=False):
        for name in files:
            os.unlink(os.path.join(directory, name))
        for name in subdirs:
            candidate = os.path.join(directory, name)
            if os.path.islink(candidate):
                os.unlink(candidate)
            else:
                os.rmdir(candidate)
    os.rmdir(root)


def guard_controls(root):
    # Negative self-tests for the root, inventory and manifest guards, run in a
    # temporary directory outside the bundle.
    base = Path(os.environ.get("TMPDIR") or "/tmp").joinpath(f"ore_guard_controls_{os.getpid()}")
    if base.exists() or base.is_symlink():
        remove_tree(base)
    base.mkdir()
    try:
        real = base.joinpath("real")
        real.mkdir()
        os.symlink(real, base.joinpath("link"))
        expect_rejection("symlinked root", root_directory, base.joinpath("link"))
        plain = base.joinpath("plain")
        plain.write_bytes(b"")
        expect_rejection("non-directory root", root_directory, plain)
        for variable in ("TMPDIR", "TEMP", "TMP"):
            saved = os.environ.get(variable)
            os.environ[variable] = str(real)
            try:
                expect_rejection(f"{variable} inside root", root_directory, real)
            finally:
                if saved is None:
                    del os.environ[variable]
                else:
                    os.environ[variable] = saved
        inventory = base.joinpath("inventory")
        inventory.mkdir()
        expect_rejection("missing inventory", check_inventory, inventory, False)
        extra = inventory.joinpath("extra.txt")
        extra.write_bytes(b"")
        expect_rejection("unlisted entry", check_inventory, inventory, False)
        extra.unlink()
        os.symlink(plain, inventory.joinpath("README.md"))
        expect_rejection("non-regular entry", check_inventory, inventory, False)
        copy = base.joinpath("copy")
        copy.mkdir()
        for name in sorted(INVENTORY):
            copy.joinpath(name).write_bytes(root.joinpath(name).read_bytes())
        require(manifest_matches(copy), "manifest control copy mismatch")
        manifest = copy.joinpath(MANIFEST)
        manifest.write_bytes(manifest.read_bytes().replace(b"\n", b"\r\n"))
        expect_rejection("CRLF manifest", require, manifest_matches(copy),
                         "binary SHA-256 manifest mismatch")
    finally:
        remove_tree(base)


def canonical(document):
    return (json.dumps(document, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def load_audit(root):
    path = root.joinpath("mutate_ore_strong.py")
    module = ModuleType(path.stem)
    module.__file__ = str(path)
    exec(compile(path.read_bytes(), str(path), "exec"), vars(module))
    return module


def replay(root, supplied):
    mutator = load_audit(root)
    primary = mutator.load_module(root.joinpath(mutator.PRIMARY))
    oracle = mutator.load_module(root.joinpath(mutator.ORACLE))
    try:
        document, primary_counts = primary.verify()
        independent_cases, oracle_counts = oracle.verify()
        keys = ("matrices", "rank_at_most_one", "rank_at_least_two", "structured", "switching_lifts",
                "odd_cycle_checks", "colorings", "same_color_pairs")
        require(all(primary_counts[key] == oracle_counts[key] for key in keys),
                "independent verification counts disagree")
        contents = primary.encode(document)
        if supplied is not None:
            primary.check_certificate(contents, supplied)
            contents = supplied
        oracle_certificate = oracle.audit_certificate(contents, independent_cases)
        mutations = mutator.audit(root, primary, oracle, contents, independent_cases)
    except (primary.MathRejection, primary.CertificateRejection, oracle.MathRejection,
            oracle.CertificateRejection, mutator.AuditFailure) as error:
        raise BundleRejection(str(error)) from error
    return {"certificate": document, "primary": primary_counts, "oracle": oracle_counts,
            "oracle_certificate": oracle_certificate, "mutations": mutations}


def run_modes(root, supplied, writing):
    outputs = []
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    for mode in MODES:
        operation = "--replay-for-write" if writing else "--replay"
        command = (sys.executable, *mode, str(root.joinpath("verify_bundle.py")), operation, "--root", str(root))
        result = subprocess.run(command, input=supplied, capture_output=True, check=False, env=env)
        require(result.returncode == 0,
                f"replay failed ({' '.join(mode)}): {result.stderr.decode('utf-8', errors='replace').strip()}")
        require(not result.stderr and bool(result.stdout), f"unexpected replay streams: {' '.join(mode)}")
        outputs.append(result.stdout)
    require(outputs[0] == outputs[1] == outputs[2], "interpreter modes produced different stdout")
    return outputs[0]


def check_or_write(root, writing):
    for name in sorted(SOURCE_FILES):
        scan_source((root.joinpath(name)).read_bytes(), name)
    exactness_rejections = exactness_controls()
    if not writing:
        require(manifest_matches(root), "binary SHA-256 manifest mismatch")
    supplied = b"" if writing else (root.joinpath(CERTIFICATE)).read_bytes()
    report_bytes = run_modes(root, supplied, writing)
    report = json.loads(report_bytes)
    certificate = canonical(report.pop("certificate"))
    report["format"] = 1
    report["inventory"] = sorted(INVENTORY)
    report["replay_modes"] = [list(mode) for mode in MODES]
    report["replay_stdout_sha256"] = sha256(report_bytes)
    report["certificate_sha256"] = sha256(certificate)
    report["exactness_controls_rejected"] = exactness_rejections
    mutations = report["mutations"]
    require(mutations["semantic_mutants"] >= 28 and mutations["certificate_mutants"] >= 8
            and mutations["crash_controls"] >= 6,
            "mutation audit coverage")
    receipt = (json.dumps(report, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    if writing:
        for name, contents in ((CERTIFICATE, certificate), (RECEIPT, receipt)):
            (root.joinpath(name)).write_bytes(contents)
        (root.joinpath(MANIFEST)).write_bytes(manifest_bytes(root))
    else:
        require((root.joinpath(RECEIPT)).read_bytes() == receipt, "receipt differs from live replay")
    check_inventory(root, False)
    guard_controls(root)
    primary, oracle = report["primary"], report["oracle"]
    print(f"PASS matrices={primary['matrices']} rank_le_one={primary['rank_at_most_one']} "
          f"rank_ge_two={primary['rank_at_least_two']} structured={primary['structured']} "
          f"primary_checks={primary['checks']} oracle_checks={oracle['checks']} "
          f"oracle_certificate_checks={report['oracle_certificate']['checks']} "
          f"colorings_per_verifier={primary['colorings']} "
          f"semantic_mutants={mutations['semantic_mutants']} "
          f"certificate_mutants={mutations['certificate_mutants']} "
          f"crash_controls={mutations['crash_controls']} crash_injections={mutations['crash_injections']} "
          f"exactness_controls={exactness_rejections} modes={len(MODES)} "
          f"manifest_entries={len(INVENTORY) - 1} PYCACHE=0")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--check", action="store_true", help="verify without writing (default)")
    actions.add_argument("--write", action="store_true", help="recompute and seal the bundle")
    actions.add_argument("--replay", action="store_true", help=argparse.SUPPRESS)
    actions.add_argument("--replay-for-write", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--root", default=str(Path(__file__).parent), help="bundle directory")
    args = parser.parse_args()
    try:
        root = root_directory(args.root)
        check_inventory(root, args.write or args.replay_for_write)
        if args.replay or args.replay_for_write:
            supplied = sys.stdin.buffer.read() if args.replay else None
            sys.stdout.buffer.write(canonical(replay(root, supplied)))
        else:
            check_or_write(root, args.write)
    except (BundleRejection, OSError, SyntaxError, ValueError) as error:
        parser.exit(1, f"bundle rejected: {error}\n")


if __name__ == "__main__":
    main()
