"""Verify the bundle inventory, exact arithmetic, mathematics and audit controls."""

import argparse
import ast
import hashlib
import json
import os
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

FILES = frozenset((
    "README.md", "MANUSCRIPT.md", "verify_weil_purity_hankel.py",
    "independent_oracle.py", "mutate_weil_purity_hankel.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
))


class GuardReject(Exception):
    pass


def walked_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    components = path.parts
    current = Path(components[0])
    positions = (current,) + tuple(Path(*components[:i]) for i in range(2, len(components) + 1))
    for index, current in enumerate(positions):
        mode = os.lstat(current).st_mode
        if stat.S_ISLNK(mode):
            raise GuardReject("symbolic link in path")
        is_directory = directory or index < len(positions) - 1
        if not (stat.S_ISDIR(mode) if is_directory else stat.S_ISREG(mode)):
            raise GuardReject("unexpected path type")
    return current.resolve(strict=True)


def guard(raw):
    try:
        walked_path(__file__, False)
        root = walked_path(raw, True)
        for name in sorted(FILES):
            walked_path(Path(raw).joinpath(name), False)
        locations = [os.environ[key] for key in ("TMPDIR", "TEMP", "TMP")
                     if key in os.environ]
        if not locations:
            locations.append("/tmp")
        for raw_temp in locations:
            if not raw_temp:
                raise GuardReject("empty temporary directory")
            location = walked_path(raw_temp, True)
            if location == root or root in location.parents:
                raise GuardReject("temporary directory is inside bundle")
        if {entry.name for entry in root.iterdir()} != FILES:
            raise GuardReject("expected exactly nine bundle files")
        return root, walked_path(locations[0], True)
    except (OSError, RuntimeError, ValueError) as error:
        raise GuardReject("unusable bundle or temporary path") from error


PRIMARY = "verify_weil_purity_hankel.py"
ORACLE = "independent_oracle.py"
MUTATOR = "mutate_weil_purity_hankel.py"
RUNNER = "verify_bundle.py"
ENTRYPOINTS = (PRIMARY, ORACLE, MUTATOR, RUNNER)
# The mutation audit runs 86 children at a 10 s child budget; the outer
# wrapper allows 900 s so a loaded machine cannot cause a false timeout.
AUDIT_TIMEOUT = 900


def require(condition, message):
    if not condition:
        raise GuardReject(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify_manifest(root):
    raw = root.joinpath("SHA256SUMS.txt").read_bytes()
    require(b"\r" not in raw, "manifest must use binary LF line endings")
    expected = "".join(f"{sha(root.joinpath(name).read_bytes())}  {name}\n"
                       for name in sorted(FILES - {"SHA256SUMS.txt"}))
    require(raw == expected.encode("ascii"), "expected eight canonical SHA-256 entries")


# A pinned syntax and import allowlist for this bundle's four entrypoints.
SYNTAX = frozenset("""
Module Import ImportFrom alias ClassDef FunctionDef arguments arg Assign AugAssign
Expr Return Raise Try ExceptHandler With withitem If IfExp For While Break Continue
Pass Yield Starred Name Load Store Constant Tuple List Set Dict ListComp DictComp SetComp
GeneratorExp comprehension BinOp UnaryOp BoolOp Compare Attribute Subscript Slice
Call keyword JoinedStr FormattedValue Add Sub Mult FloorDiv Mod Pow UAdd USub Not
And Or BitAnd BitOr Eq NotEq Lt LtE Gt GtE In NotIn Is IsNot
""".split())
BUILTINS = frozenset("""
all any bool bytes dict enumerate frozenset int isinstance len list map max min next
print range reversed set sorted str sum tuple type zip Exception OSError ValueError
TypeError KeyError IndexError RuntimeError SyntaxError SystemExit
""".split())
MODULE_MEMBERS = {
    "argparse": {"ArgumentParser"},
    "ast": {"parse", "walk", "Name", "Attribute", "Call", "ClassDef", "Constant",
            "FunctionDef", "FormattedValue", "Import", "ImportFrom", "Pow", "BinOp", "arg", "Store",
            "Assign", "Mod", "JoinedStr"},
    "hashlib": {"sha256"},
    "json": {"dumps", "loads"},
    "os": {"lstat", "environ", "killpg"},
    "shutil": {"copyfile"},
    "signal": {"SIGKILL"},
    "stat": {"S_ISLNK", "S_ISREG", "S_ISDIR"},
    "subprocess": {"run", "Popen", "PIPE", "TimeoutExpired"},
    "sys": {"executable", "flags", "warnoptions"},
    "tempfile": {"TemporaryDirectory"},
}
FROM_IMPORTS = {
    "fractions": {"Fraction"}, "itertools": {"product"},
    "math": {"comb"}, "pathlib": {"Path"},
}
MEMBERS = frozenset("""
add add_argument append arg args asname attr count cwd decode denominator
encode extend func get hexdigest id is_absolute isdecimal items iterdir join
joinpath left level mkdir module name names op parent parents parse_args parts pop ctx
read_bytes read_text remove rmdir replace resolve returncode returns reverse right root split stage startswith union optimize
st_mode st_mtime_ns stderr stdout strip symlink_to targets unlink value values wait write_bytes
write_text annotation type_comment decorator_list bases keywords format_spec communicate pid
""".split())
SPECIAL_NAMES = {"__file__", "__name__", "__doc__"}
CALLBACKS = {"count"}
FORBIDDEN_NAMES = {"float", "complex", "Decimal", "round", "pow", "eval", "exec", "getattr", "__import__"}


def json_loads(node):
    return (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
            and node.value.id == "json" and node.attr == "loads")


def scan_source(source):
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise GuardReject("exactness syntax error") from error
    imports = set()
    declarations = set()
    names = set()
    json_calls = set()
    for node in ast.walk(tree):
        kind = type(node).__name__
        require(kind in SYNTAX, f"exactness syntax {kind}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                require(alias.asname is None and alias.name in MODULE_MEMBERS, "exactness import")
                imports.add(alias.name)
        if isinstance(node, ast.ImportFrom):
            for alias in node.names:
                require(node.level == 0 and alias.asname is None
                        and alias.name in FROM_IMPORTS.get(node.module, ()), "exactness from import")
                imports.add(alias.name)
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            declarations.add(node.name)
            require(not node.decorator_list, "exactness decorator")
        if isinstance(node, ast.FunctionDef):
            require(node.returns is None and node.type_comment is None, "exactness function annotation")
        if isinstance(node, ast.arg):
            require(node.annotation is None and node.type_comment is None, "exactness argument annotation")
            names.add(node.arg)
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            names.add(node.id)
        if kind == "ExceptHandler" and node.name:
            names.add(node.name)
        if isinstance(node, ast.Call) and json_loads(node.func):
            json_calls.add(node.func)
    protected = BUILTINS | set(MODULE_MEMBERS) | set().union(*FROM_IMPORTS.values()) | SPECIAL_NAMES
    bound = names | declarations
    require(not bound & (protected | FORBIDDEN_NAMES) and all(not name.startswith("_") or name == "_" for name in bound),
            "exactness binding")
    string_names = set()
    module_bases = set()
    for node in ast.walk(tree):
        if (isinstance(node, ast.Assign) and isinstance(node.value, ast.Constant)
                and type(node.value.value) is str):
            for target in node.targets:
                if isinstance(target, ast.Name):
                    string_names.add(target.id)
        if (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
                and node.value.id in MODULE_MEMBERS):
            module_bases.add(node.value)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            require(type(node.value) in (int, str, bytes, bool, type(None)), "exactness literal")
        if isinstance(node, ast.Name):
            require(node.id in bound | imports | BUILTINS | SPECIAL_NAMES, "exactness name")
            if node.id in MODULE_MEMBERS and node not in module_bases:
                raise GuardReject("exactness module alias")
        if isinstance(node, ast.FormattedValue):
            require(node.format_spec is None, "exactness format specification")
        if isinstance(node, ast.Attribute):
            if json_loads(node):
                require(node in json_calls, "exactness indirect JSON call")
            if (node.attr == "__name__" and isinstance(node.value, ast.Call)
                    and isinstance(node.value.func, ast.Name) and node.value.func.id == "type"):
                continue
            if isinstance(node.value, ast.Name) and node.value.id in MODULE_MEMBERS:
                require(node.attr in MODULE_MEMBERS[node.value.id], "exactness module member")
            else:
                require(node.attr in MEMBERS, "exactness object member")
        if isinstance(node, ast.Call):
            callee = node.func
            direct = isinstance(callee, ast.Name) and callee.id in (
                BUILTINS | imports | declarations | CALLBACKS)
            require(direct or isinstance(callee, ast.Attribute), "exactness call target")
            if json_loads(callee):
                hooks = {item.arg: item.value for item in node.keywords}
                require(all(isinstance(hooks.get(key), ast.Name) and hooks[key].id == "reject_noninteger"
                            for key in ("parse_float", "parse_constant")), "exactness JSON number hooks")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            require(isinstance(node.right, ast.Constant) and type(node.right.value) is int
                    and node.right.value >= 0, "exactness exponent")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            left = node.left
            if ((isinstance(left, ast.Constant) and type(left.value) is str)
                    or isinstance(left, ast.JoinedStr)
                    or (isinstance(left, ast.Name) and left.id in string_names)):
                raise GuardReject("exactness string formatting")


SCAN_NEGATIVES = (
    ("real literal", "x = 0.5", "literal"),
    ("imaginary literal", "x = 1j", "literal"),
    ("real constructor", "x = float(2)", "call target"),
    ("complex constructor", "x = complex(2)", "call target"),
    ("annotated variable", "x: float = 1", "syntax AnnAssign"),
    ("argument annotation", 'def f(x: "list[float]"):\n    return x', "argument annotation"),
    ("return annotation", "def f() -> complex:\n    return 1", "function annotation"),
    ("Decimal import", "from decimal import Decimal", "from import"),
    ("Decimal call", "x = Decimal(2)", "call target"),
    ("round", "x = round(2)", "call target"),
    ("math module", "import math\nx = math.sqrt(2)", "import"),
    ("math function", "from math import sqrt", "from import"),
    ("import alias", "from math import comb as c", "from import"),
    ("division", "x = 4 / 2", "syntax Div"),
    ("division in Fraction", "from fractions import Fraction\nx = Fraction(4 / 2)", "syntax Div"),
    ("augmented division", "x = 4\nx /= 2", "syntax Div"),
    ("negative power", "x = 2 ** -1", "exponent"),
    ("rational power", "x = 2 ** 0.5", "exponent"),
    ("computed power", "n = 2\nx = 2 ** n", "exponent"),
    ("boolean power", "x = 2 ** True", "exponent"),
    ("dynamic power", "x = pow(2, -1)", "call target"),
    ("eval", 'x = eval("1")', "call target"),
    ("exec", 'exec("x=1")', "call target"),
    ("getattr", 'x = getattr(int, "bit_length")', "call target"),
    ("import builtin", 'x = __import__("math")', "call target"),
    ("dunder", "x = int.__truediv__", "object member"),
    ("unsafe module member", "import os\nos.system('false')", "module member"),
    ("backdoor alias", "x = float\ny = x(2)", "name"),
    ("call by subscript", "x = [int][0](1)", "call target"),
    ("builtin rebinding", "int = 1", "binding"),
    ("opaque literal", "x = ...", "literal"),
    ("unrestricted JSON", 'import json\nx = json.loads("0.5")', "JSON number hooks"),
    ("indirect JSON parser", 'import json\nx = map(json.loads, ["0.5"])', "indirect JSON call"),
    ("numeric formatting", 'x = f"{1:f}"', "format specification"),
    ("string formatting", 'from fractions import Fraction\nx = Fraction("%.3f" % Fraction(1, 3))',
     "string formatting"),
    ("string formatting name", 'fmt = "%.3f"\nx = fmt % 2', "string formatting"),
    ("string formatting fstring", 'x = f"{1}" % 2', "string formatting"),
    ("module alias", 'import os\no = os\no.remove("x")', "module alias"),
)


def scanner_checks(root):
    for name in ENTRYPOINTS:
        try:
            scan_source(root.joinpath(name).read_text(encoding="utf-8"))
        except GuardReject as error:
            raise GuardReject(f"{name}: {error}") from error
    scan_source("from fractions import Fraction\nx = Fraction(7, 3) ** 2\ny = 8 // 3")
    for label, sample, reason in SCAN_NEGATIVES:
        try:
            scan_source(sample)
        except GuardReject as error:
            require(str(error) == f"exactness {reason}", f"exactness control {label}: {error}")
        else:
            raise GuardReject(f"exactness accepted {label}")
    return len(SCAN_NEGATIVES)


def run_child(script, root, options=(), environment=None, timeout=30):
    flags = ["-I"]
    if sys.flags.optimize:
        flags.append("-O" if sys.flags.optimize == 1 else "-OO")
    flags.append("-B")
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    command = [sys.executable, *flags, str(script), "--root", str(root), *options]
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=environment, start_new_session=True) as process:
        try:
            stdout, stderr = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            # Reap the child and any grandchildren before reporting the timeout.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except OSError:
                pass
            process.wait()
            raise
        return process.returncode, stdout, stderr


def guard_refusal(root, script, environment=None, label=b"GUARD REJECT "):
    code, stdout, stderr = run_child(script, root, environment=environment)
    require(code == 22 and not stderr and stdout.startswith(label),
            f"guard negative control {script.name}: {stdout!r}")


def guard_checks(root, temporary):
    controls = 0
    with tempfile.TemporaryDirectory(dir=temporary, prefix="weil-guard-") as scratch:
        scratch = Path(scratch)
        copy = scratch.joinpath("bundle")
        copy.mkdir()
        for name in FILES:
            shutil.copyfile(root.joinpath(name), copy.joinpath(name))
        nested = copy.joinpath("nested")
        nested.mkdir()
        before = (os.lstat(copy).st_mtime_ns, os.lstat(nested).st_mtime_ns)
        for key in ("TMPDIR", "TEMP", "TMP"):
            for name in ENTRYPOINTS:
                environment = dict(os.environ)
                environment[key] = str(copy)
                guard_refusal(copy, copy.joinpath(name), environment,
                              b"GUARD REJECT temporary directory is inside bundle")
                controls += 1
        for name in ENTRYPOINTS:
            environment = dict(os.environ, TMPDIR=str(nested))
            guard_refusal(copy, copy.joinpath(name), environment,
                          b"GUARD REJECT temporary directory is inside bundle")
            controls += 1
        require({entry.name for entry in copy.iterdir()} == FILES | {"nested"}
                and not list(nested.iterdir())
                and (os.lstat(copy).st_mtime_ns, os.lstat(nested).st_mtime_ns) == before,
                "containment guard wrote to bundle")
        nested.rmdir()
        alias = scratch.joinpath("alias")
        alias.symlink_to(copy, target_is_directory=True)
        for name in ENTRYPOINTS:
            path = scratch.joinpath(name)
            path.symlink_to(root.joinpath(name))
            guard_refusal(root, path, label=b"GUARD REJECT symbolic link")
            controls += 1
            environment = dict(os.environ, TMPDIR=str(alias))
            guard_refusal(copy, copy.joinpath(name), environment, b"GUARD REJECT symbolic link")
            controls += 1
        ancestor = scratch.joinpath("ancestor")
        ancestor.symlink_to(scratch, target_is_directory=True)
        for unresolved in (alias, ancestor.joinpath("bundle"),
                           ancestor.joinpath("..", scratch.name, "bundle")):
            for name in ENTRYPOINTS:
                guard_refusal(unresolved, root.joinpath(name), label=b"GUARD REJECT symbolic link")
                controls += 1
        path = copy.joinpath("MANUSCRIPT.md")
        path.unlink()
        path.symlink_to(root.joinpath(path.name))
        for name in ENTRYPOINTS:
            guard_refusal(copy, copy.joinpath(name), label=b"GUARD REJECT symbolic link")
            controls += 1
        path.unlink()
        shutil.copyfile(root.joinpath(path.name), path)
        inventory_extra = copy.joinpath("extra")
        inventory_extra.write_bytes(b"")
        for name in ENTRYPOINTS:
            guard_refusal(copy, copy.joinpath(name), label=b"GUARD REJECT expected exactly nine")
            controls += 1
        inventory_extra.unlink()
        manifest = copy.joinpath("SHA256SUMS.txt")
        original = manifest.read_bytes()
        manifest.write_bytes(original.replace(b"\n", b"\r\n"))
        guard_refusal(copy, copy.joinpath(RUNNER), label=b"GUARD REJECT manifest must use binary LF")
        controls += 1
        manifest.write_bytes(original)
        path.write_bytes(path.read_bytes() + b"\n")
        guard_refusal(copy, copy.joinpath(RUNNER), label=b"GUARD REJECT expected eight canonical")
        controls += 1
        sleeper = scratch.joinpath("sleeper.py")
        sleeper.write_text("while True:\n    pass\n", encoding="utf-8")
        try:
            run_child(sleeper, root, timeout=0)
        except subprocess.TimeoutExpired:
            controls += 1
        else:
            raise GuardReject("timeout control completed")
        rigged = scratch.joinpath("rigged")
        rigged.mkdir()
        for name in FILES:
            shutil.copyfile(root.joinpath(name), rigged.joinpath(name))
        shutil.copyfile(sleeper, rigged.joinpath(PRIMARY))
        code, stdout, stderr = run_child(root.joinpath(MUTATOR), rigged, timeout=60)
        require(code == 25 and not stderr and stdout.startswith(b"TIMEOUT "),
                f"timeout label control: {code} {stdout!r}")
        controls += 1
    return controls


def checked_output(outcome, source):
    code, stdout, stderr = outcome
    labels = {20: "MATH REJECT", 21: "CERTIFICATE REJECT", 22: "GUARD REJECT",
              23: "CRASH", 24: "AUDIT REJECT", 25: "TIMEOUT", 26: "RECEIPT REJECT"}
    if code == 0 and not stderr:
        return stdout
    label = labels.get(code)
    if label and stdout.startswith((label + " ").encode()) and not stderr:
        raise ChildFailure(code, f"{stdout.decode().strip()} ({source})")
    raise AuditFailure(f"{source} unexpected child exit {code}")


class MathFailure(Exception):
    pass


class CertificateFailure(Exception):
    pass


class ReceiptFailure(Exception):
    pass


class AuditFailure(Exception):
    pass


class ChildFailure(Exception):
    pass


def reject_noninteger(value):
    raise ReceiptFailure("receipt contains a non-integer JSON number")


def verify(root, temporary):
    verify_manifest(root)
    scan_count = scanner_checks(root)
    guard_count = guard_checks(root, temporary)
    lines = [b"BUNDLE PASS files=9 sha256=8/8\n"]
    digests = {}
    for stage in ("math", "certificate"):
        primary = checked_output(run_child(root.joinpath(PRIMARY), root, ("--stage", stage)), PRIMARY)
        oracle = checked_output(run_child(root.joinpath(ORACLE), root, ("--stage", stage)), ORACLE)
        if primary != oracle:
            raise MathFailure(f"{stage} engines disagree")
        label = b"MATH PASS " if stage == "math" else b"CERTIFICATE PASS "
        if not primary.startswith(label) or primary.count(b"\n") != 1:
            raise AuditFailure(f"unrecognised {stage} result")
        digests[stage] = primary[len(label):].strip().decode("ascii")
        if stage == "certificate":
            if primary != label + sha(root.joinpath("CERTIFICATES.json").read_bytes()).encode() + b"\n":
                raise CertificateFailure("certificate digest differs")
        lines.append(primary)
    audit = checked_output(run_child(root.joinpath(MUTATOR), root, timeout=AUDIT_TIMEOUT), MUTATOR)
    parts = audit.decode("ascii").split()
    if (parts[:2] != ["AUDIT", "PASS"] or audit.count(b"\n") != 1
            or any("=" not in item for item in parts[2:])):
        raise AuditFailure("unrecognised audit result")
    counts = dict(item.split("=", 1) for item in parts[2:])
    if set(counts) != {"paired", "math_kills", "tamper_cases", "certificate_refusals",
                       "crash_controls", "crash_as_kill"}:
        raise AuditFailure("unexpected mutation totals")
    if not all(value.isdecimal() for value in counts.values()):
        raise AuditFailure("unexpected mutation totals")
    totals = {key: int(value) for key, value in counts.items()}
    if totals != {"paired": 15, "math_kills": 30, "tamper_cases": 14,
                  "certificate_refusals": 28, "crash_controls": 24, "crash_as_kill": 0}:
        raise AuditFailure("unexpected mutation totals")
    lines.extend((audit, f"GUARD PASS controls={guard_count} exactness_controls={scan_count}\n".encode()))
    report = b"".join(lines)
    try:
        receipt = json.loads(root.joinpath("BUNDLE_RECEIPT.json").read_bytes(),
                             parse_float=reject_noninteger, parse_constant=reject_noninteger)
    except ValueError as error:
        raise ReceiptFailure(f"receipt parse error {error}") from error
    expected = {
        "schema": 1,
        "files": len(FILES),
        "manifest_entries": len(FILES) - 1,
        "python_cache_entries": 0,
        "math_sha256": digests["math"],
        "certificate_sha256": digests["certificate"],
        "paired_mutations": totals["paired"],
        "math_mutation_kills": totals["math_kills"],
        "certificate_tamper_cases": totals["tamper_cases"],
        "certificate_refusals": totals["certificate_refusals"],
        "crash_controls": totals["crash_controls"],
        "crash_as_kill": totals["crash_as_kill"],
        "guard_controls": guard_count,
        "exactness_controls": scan_count,
        "replay_stdout_sha256": sha(report),
    }
    if receipt != expected:
        raise ReceiptFailure("receipt fields differ")
    print(report.decode("ascii"), end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root, temporary = guard(args.root)
        verify(root, temporary)
    except GuardReject as error:
        print(f"GUARD REJECT {error}")
        return 22
    except MathFailure as error:
        print(f"MATH REJECT {error}")
        return 20
    except CertificateFailure as error:
        print(f"CERTIFICATE REJECT {error}")
        return 21
    except ReceiptFailure as error:
        print(f"RECEIPT REJECT {error}")
        return 26
    except ChildFailure as error:
        code, message = error.args
        print(message)
        return code
    except AuditFailure as error:
        print(f"AUDIT REJECT {error}")
        return 24
    except subprocess.TimeoutExpired:
        print("TIMEOUT replay subprocess")
        return 25
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"CRASH replay {type(error).__name__}")
        return 23
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
