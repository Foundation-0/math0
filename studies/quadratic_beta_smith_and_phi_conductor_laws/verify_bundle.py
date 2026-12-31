"""Verify the file seal, exact reports, fault accounting, and runtime guards."""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
import tempfile
from time import monotonic_ns
import unicodedata


ENGINES = ("verify_quadratic_beta_laws.py", "independent_oracle.py")
MUTATOR = "mutate_quadratic_beta_laws.py"
RUNNER = "verify_bundle.py"
SOURCES = (*ENGINES, MUTATOR, RUNNER)
MANIFEST = "SHA256SUMS.txt"
RECEIPT = "BUNDLE_RECEIPT.json"
FILES = frozenset((*SOURCES, "README.md", "MANUSCRIPT.md", "CERTIFICATES.json", RECEIPT, MANIFEST))
SEALED = FILES - {MANIFEST}
LABELS = {1: "RUN-ERROR", 10: "MATH-REJECT", 11: "CERT-REJECT", 12: "GUARD-REJECT", 13: "TIMEOUT"}
CHILD_SECONDS = 60
OUTER_SECONDS = 300
NS_PER_SECOND = 1_000_000_000


class Rejection(Exception):
    def __init__(self, code, message):
        self.code = code
        self.message = message

    def __str__(self):
        return self.message


def need(condition, code, message):
    if not condition:
        raise Rejection(code, message)


def inspect_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    for part in path.parts[1:]:
        need(stat.S_ISDIR(os.lstat(current).st_mode), 12, "nondirectory path component")
        child = current.joinpath(part)
        mode = os.lstat(child).st_mode
        need(not stat.S_ISLNK(mode), 12, "symbolic link in bundle path")
        current = current.parent if part == ".." else child
    mode = os.lstat(current).st_mode
    need((stat.S_ISDIR if directory else stat.S_ISREG)(mode), 12, "wrong bundle path type")
    return current


def inspect_root(root):
    inspect_path(__file__, False)
    folder = inspect_path(root, True)
    for name in sorted(FILES):
        inspect_path(folder.joinpath(name), False)
    need(set(os.listdir(folder)) == FILES, 12, "expected exactly the public files")
    return folder


def scratch_base(root, environment):
    options = [Path(environment[key]) for key in ("TMPDIR", "TEMP", "TMP") if environment.get(key)]
    options.append(Path("/tmp"))
    resolved = []
    for candidate in options:
        nominal = Path(os.path.abspath(candidate))
        actual = candidate.resolve()
        need(not nominal.is_relative_to(root) and not actual.is_relative_to(root),
             12, "temporary directory lies inside the bundle root")
        resolved.append(actual)
    for candidate in resolved:
        if candidate.is_dir():
            return candidate
    raise Rejection(12, "no external temporary directory")


def hygiene(raw, name):
    try:
        decoded = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise Rejection(12, f"{name}: invalid UTF-8") from error
    need(all(ch in "\n\t" or unicodedata.category(ch) not in ("Cc", "Cf") for ch in decoded),
         12, f"{name}: control character")
    home_path = r"(?i)(?:/(?:home|Users|root)/|[a-z]:[\\/]Users[\\/])"
    need(not re.search(home_path, decoded), 12, f"{name}: absolute user-home path")
    return decoded


MODULE_MEMBERS = {
    "argparse": {"ArgumentParser"},
    "ast": {"AsyncFunctionDef", "Attribute", "Call", "Constant", "Del", "Div", "FunctionDef",
            "Import", "ImportFrom", "Name", "Raise", "Store", "arg", "iter_child_nodes", "parse", "walk"},
    "hashlib": {"sha256"},
    "json": {"dumps", "loads"},
    "os": {"environ", "fspath", "getcwd", "killpg", "listdir", "lstat", "path", "sep"},
    "re": {"fullmatch", "search"},
    "signal": {"SIGKILL"},
    "stat": {"S_ISDIR", "S_ISLNK", "S_ISREG"},
    "subprocess": {"PIPE", "Popen", "TimeoutExpired", "run"},
    "sys": {"executable", "exit", "flags", "stdout"},
    "tempfile": {"TemporaryDirectory"},
    "unicodedata": {"category"},
}
OS_PATH_MEMBERS = {"abspath", "dirname", "isabs", "join", "sep"}
ALLOWED_FROM = {
    "concurrent.futures": {"ThreadPoolExecutor"},
    "fractions": {"Fraction"}, "hashlib": {"sha256"}, "math": {"gcd", "isqrt"},
    "pathlib": {"Path"}, "time": {"monotonic_ns"},
}
FORBIDDEN = frozenset({
    "po" + "w", "truediv", "float", "complex", "round", "Decimal", "eval", "exec", "getattr",
    "__import__", "setattr", "delattr", "globals", "locals", "vars", "compile", "builtins",
    "__builtins__", "JSONDecoder", "raw_decode", "load", "true_divide",
    "fractions", "operator", "importlib",
})
EXPONENTIATION = "2 " + "*" * 2 + " 3"
FORBIDDEN_NODES = (type(ast.parse(EXPONENTIATION).body[0].value.op), ast.Div)


def direct_loads(node, parents):
    caller = parents.get(node)
    return isinstance(caller, ast.Call) and caller.func is node


def scan_source(source, name):
    try:
        tree = ast.parse(source, filename=name)
    except SyntaxError as error:
        raise Rejection(12, f"{name}: malformed source") from error
    nodes = list(ast.walk(tree))
    parents = {child: node for node in nodes for child in ast.iter_child_nodes(node)}
    decoders = 0
    for node in nodes:
        issue = None
        if isinstance(node, FORBIDDEN_NODES):
            issue = "inexact or forbidden arithmetic operator"
        elif isinstance(node, ast.Constant) and not isinstance(
                node.value, (str, bytes, int, type(None), type(Ellipsis))):
            issue = "noninteger literal"
        elif isinstance(node, ast.Import):
            if any(alias.name not in MODULE_MEMBERS or alias.asname for alias in node.names):
                issue = "module import"
        elif isinstance(node, ast.ImportFrom):
            if node.level or any(alias.name not in ALLOWED_FROM.get(node.module, ())
                                 or alias.asname for alias in node.names):
                issue = "symbol import"
        elif isinstance(node, ast.Name):
            use = parents.get(node)
            if node.id in FORBIDDEN:
                issue = "forbidden name"
            elif node.id in MODULE_MEMBERS and not (isinstance(use, ast.Attribute) and use.value is node):
                issue = "indirect module access"
            elif node.id == "reject_float" and isinstance(node.ctx, (ast.Store, ast.Del)):
                issue = "rebound JSON number guard"
        elif isinstance(node, ast.arg):
            if node.arg in FORBIDDEN or node.arg in MODULE_MEMBERS or node.arg == "reject_float":
                issue = "shadowed name"
        elif isinstance(node, ast.Attribute):
            if (node.attr in FORBIDDEN or node.attr.startswith("_")
                    or node.attr.startswith("st_") and node.attr != "st_mode"):
                issue = "forbidden attribute"
            elif node.attr == "loads":
                decoders += 1
                if not (isinstance(node.value, ast.Name) and node.value.id == "json"
                        and direct_loads(node, parents)):
                    issue = "indirect JSON decoder"
                else:
                    keywords = {keyword.arg: keyword.value for keyword in parents[node].keywords}
                    if not all(isinstance(keywords.get(argument), ast.Name)
                               and keywords[argument].id == "reject_float"
                               for argument in ("parse_float", "parse_constant")):
                        issue = "unguarded JSON number"
            elif (isinstance(node.value, ast.Name) and node.value.id in MODULE_MEMBERS
                  and node.attr not in MODULE_MEMBERS[node.value.id]):
                issue = "unapproved module member"
            elif (isinstance(node.value, ast.Attribute) and node.value.attr == "path"
                  and isinstance(node.value.value, ast.Name) and node.value.value.id == "os"
                  and node.attr not in OS_PATH_MEMBERS):
                issue = "unapproved path operation"
        need(issue is None, 12, f"{name}: {issue}")
    if decoders:
        guards = [node for node in nodes
                  if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == "reject_float"]
        need(len(guards) == 1, 12, f"{name}: missing JSON number guard")
        body = guards[0].body
        need(len(body) == 1 and isinstance(body[0], ast.Raise)
             and isinstance(body[0].exc, ast.Call) and isinstance(body[0].exc.func, ast.Name)
             and body[0].exc.func.id == "ValueError", 12, f"{name}: invalid JSON number guard")


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def make_manifest(contents):
    return "".join(f"{digest(contents[name])}  {name}\n" for name in sorted(SEALED)).encode("ascii")


def verify_manifest(path, contents):
    raw = path.read_bytes()
    lines = raw.split(b"\n")
    need(len(lines) == len(SEALED) + 1 and lines[-1] == b"", 12, "manifest line count or final LF")
    names = []
    for line in lines[:-1]:
        match = re.fullmatch(rb"([0-9a-f]{64})  ([A-Za-z0-9_.]+)", line)
        need(match is not None, 12, "malformed manifest line")
        name = match[2].decode("ascii")
        need(name in SEALED and name not in names, 12, "manifest name coverage")
        need(match[1].decode("ascii") == digest(contents[name]), 12, "manifest digest mismatch")
        names.append(name)
    need(names == sorted(SEALED), 12, "manifest order or coverage")


def reject_float(token):
    raise ValueError("noninteger JSON number")


def json_data(blob):
    return json.loads(blob.decode("utf-8", errors="strict"), parse_float=reject_float,
                      parse_constant=reject_float)


def json_receipt(record):
    return (json.dumps(record, sort_keys=True, indent=2) + "\n").encode("utf-8")


def fails_with(code, operation, *args):
    try:
        operation(*args)
    except Rejection as error:
        need(error.code == code, 1, f"control expected exit {code}")
        return True
    raise Rejection(1, f"control expected rejection {code}")


def scanner_controls():
    valid = ('import json\n'
             'def reject_float(token):\n    raise ValueError("number")\n'
             'json.loads("1", parse_float=reject_float, parse_constant=reject_float)\n')
    scan_source(valid, "guarded JSON")
    scan_source("from fractions import Fraction\na = Fraction(1, 2)\n", "exact fraction")
    bad = [
        EXPONENTIATION, "po" + "w(2, 3)", "1 / 2", "1.0", "1j",
        "import fractions", "import fractions as exact", "from fractions import math",
        "from fractions import operator", "from fractions import Fraction as F",
        "import operator\noperator.truediv(1, 2)", "value.truediv(1, 2)",
        "json.loads('1.5')", "json.loads('1.5', parse_float=int)",
        "json.loads('1.5', **opts)", "reader = json.loads", "reader = json",
        "json.load(stream)", "json.JSONDecoder()", "from json import loads",
        'def reject_float(token):\n    raise ValueError("number")\n'
        'json.loads("NaN", parse_float=reject_float)\n',
        'def reject_float(token):\n    raise ValueError("number")\n'
        'json.loads("1", parse_constant=reject_float)\n',
        valid.replace('raise ValueError("number")', "return 0"),
        valid + "reject_float = int",
        "os.stat(path).st_mtime", "os.lstat(path).st_atime", "path.stat().st_ctime",
        "stamp = os.stat(path)\nstamp.st_birthtime", "os.fstat(0).st_mtime",
        "Fraction.__mro__", "__import__('operator')", "getattr(obj, field)",
        "float('1')", "complex(1)", "round(x)", "Decimal('1')", "eval(text)", "exec(text)",
        "setattr(obj, key, value)", "delattr(obj, key)", "globals()", "locals()", "vars(obj)",
        "compile(text, source, mode)", "import builtins", "__builtins__",
        "import importlib", "from math import sqrt", "value.true_divide(x)", "value.raw_decode(x)",
        "fractions.math.sqrt(2)", "fractions.operator.truediv(1, 2)",
        "os.times().elapsed", "os.getloadavg()", "subprocess.time.time()", "os.path.time.time()",
    ]
    for i, source in enumerate(bad):
        try:
            fails_with(12, scan_source, source, f"arithmetic control {i + 1}")
        except Rejection as error:
            raise Rejection(1, f"source control {i + 1} survived") from error
    invalid_numbers = (b'{"n":1.5}', b'{"n":1e0}', b'{"n":NaN}', b'{"n":Infinity}')
    for altered in invalid_numbers:
        try:
            json_data(altered)
        except ValueError:
            continue
        raise Rejection(1, "JSON accepted a noninteger number")
    return {"source_rejections": len(bad), "json_rejections": len(invalid_numbers)}


def command(script, root, flag, optimized=False):
    prefix = [sys.executable, "-I", "-B", "-W", "error"]
    if optimized:
        prefix.append("-O")
    return [*prefix, script, "--root", root, flag]


def invoke(argv, deadline, environment=None, limit=CHILD_SECONDS):
    seconds = min(limit, (deadline - monotonic_ns()) // NS_PER_SECOND)
    need(seconds > 0, 13, "outer verification deadline")
    with subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          start_new_session=True, env=environment) as process:
        try:
            stdout, stderr = process.communicate(timeout=seconds)
        except subprocess.TimeoutExpired as error:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.communicate()
            need(process.returncode is not None, 1, "timed-out process was not reaped")
            raise Rejection(13, "child deadline") from error
        return process.returncode, stdout, stderr


def child_success(result):
    code, stdout, stderr = result
    if code:
        if code in LABELS and not stderr and stdout.startswith(LABELS[code].encode() + b": "):
            raise Rejection(code, stdout.decode("utf-8", errors="replace").strip())
        raise Rejection(1, f"child exited with {code}")
    need(not stderr, 1, "unexpected child stderr")
    return stdout


def verify_children(root, deadline, contents):
    modes = (False, True)
    with ThreadPoolExecutor(max_workers=4) as workers:
        runs = [[workers.submit(invoke, command(root.joinpath(script), root, "--check", optimized),
                                deadline, None,
                                OUTER_SECONDS if script == MUTATOR else CHILD_SECONDS)
                 for script in (*ENGINES, MUTATOR)] for optimized in modes]
        ordinary, optimized = [tuple(child_success(run.result()) for run in run_group)
                               for run_group in runs]
    need(ordinary == optimized, 1, "optimized subprocess reports differ")
    need(ordinary[0] == ordinary[1], 10, "independent mathematical reports differ")
    primary, faults = json_data(ordinary[0]), json_data(ordinary[2])
    need(primary["report_sha256"] == digest(contents["CERTIFICATES.json"]), 11, "report hash differs")
    need(faults["semantic_pairs"] >= 14 and faults["semantic_singles"] >= 2
         and faults["semantic_trials"] == 2 * faults["semantic_pairs"] + faults["semantic_singles"]
         and faults["semantic_trials"] == faults["semantic_rejections"]
         and faults["count_trials"] + faults["endpoint_trials"] == faults["semantic_trials"]
         and faults["count_rejections"] == faults["count_trials"]
         and faults["endpoint_rejections"] == faults["endpoint_trials"]
         and faults["count_trials"] >= 18 and faults["endpoint_trials"] >= 12
         and faults["certificate_alterations"] >= 14
         and faults["certificate_trials"] == 2 * faults["certificate_alterations"]
         and faults["certificate_trials"] == faults["certificate_rejections"]
         and faults["full_certificate_rejections"] == len(ENGINES)
         and faults["crash_trials"] >= 24 and faults["observed_crashes"] == faults["crash_trials"]
         and faults["crash_as_kill"] == 0 and faults["bad_scoring_crashes"] > 0, 10,
         "fault or crash accounting differs")
    return dict(primary, faults=faults, interpreter_runs=len(modes), child_reports=len(ordinary))


LINK_MESSAGES = {
    ENGINES[0]: "linked path component",
    ENGINES[1]: "symbolic link",
    MUTATOR: "linked component",
    RUNNER: "symbolic link in bundle path",
}
SCRATCH_MESSAGES = {
    MUTATOR: "temporary directory inside bundle root",
    RUNNER: "temporary directory lies inside the bundle root",
}


def guard_rejection(result, message):
    code, stdout, stderr = result
    expected = b"GUARD-REJECT: " + message.encode("utf-8") + b"\n"
    need(code == 12 and not stderr and stdout == expected, 1,
         "filesystem control was not refused for the intended reason")


def directory_snapshot(root):
    return {p.relative_to(root).as_posix(): (("directory",) if p.is_dir()
            else ("file", digest(p.read_bytes()))) for p in root.rglob("*")}


def filesystem_controls(root, base, contents, deadline):
    with tempfile.TemporaryDirectory(prefix="quadratic-beta-controls-", dir=base) as temp:
        work = Path(temp)
        mirror = work.joinpath("bundle")
        mirror.mkdir()
        for name, raw in contents.items():
            (mirror.joinpath(name)).write_bytes(raw)

        path = mirror.joinpath(MANIFEST)
        valid = make_manifest(contents)
        path.write_bytes(valid)
        verify_manifest(path, contents)
        wrong_digit = b"0" if valid[:1] != b"0" else b"1"
        lines = valid.splitlines(keepends=True)
        malformed = (valid.replace(b"\n", b"\r\n"), wrong_digit + valid[1:],
                     valid.replace(b"  ", b" ", 1), b"".join([lines[0], *lines[:-1]]),
                     valid[:-1])
        for alteration in malformed:
            path.write_bytes(alteration)
            fails_with(12, verify_manifest, path, contents)
        path.write_bytes(valid)

        acceptances = 0
        for script, flag in ((ENGINES[0], "--probe"), (ENGINES[1], "--probe"),
                             (MUTATOR, "--guard"), (RUNNER, "--guard")):
            code, stdout, stderr = invoke(command(root.joinpath(script), mirror, flag), deadline)
            need(code == 0 and not stderr, 1, f"{script} refused the clean mirror")
            acceptances += 1

        root_link = work.joinpath("root-link")
        root_link.symlink_to(mirror, target_is_directory=True)
        through_link = root_link.joinpath("..").joinpath("bundle")
        link_checks = 0
        for script in SOURCES:
            for alternate_root in (root_link, through_link):
                guard_rejection(invoke(command(root.joinpath(script), alternate_root, "--check"),
                                       deadline), LINK_MESSAGES[script])
                link_checks += 1
        for name in sorted(FILES):
            leaf = mirror.joinpath(name)
            parked = work.joinpath(name)
            leaf.rename(parked)
            leaf.symlink_to(parked)
            for script in SOURCES:
                guard_rejection(invoke(command(root.joinpath(script), mirror, "--check"), deadline),
                                LINK_MESSAGES[script])
                link_checks += 1
            leaf.unlink()
            parked.rename(leaf)

        absent = mirror.joinpath("absent-scratch")
        snapshot = directory_snapshot(mirror)
        scratch_checks = 0
        for variable in ("TMPDIR", "TEMP", "TMP"):
            for inside in (absent, root_link.joinpath("absent-scratch")):
                env = dict(os.environ)
                env[variable] = str(inside)
                for script in (RUNNER, MUTATOR):
                    guard_rejection(invoke(command(root.joinpath(script), mirror, "--check"),
                                           deadline, env), SCRATCH_MESSAGES[script])
                    scratch_checks += 1
        after = directory_snapshot(mirror)
        created = set(after) - set(snapshot)
        need(after == snapshot and not absent.exists(), 1,
             "temporary-directory guard created an entry or changed a file")
        hygiene_cases = (b"broken\x00text", b"\xff", ("/" + "home" + "/example").encode(),
                         ("C:" + "\\" + "Users" + "\\" + "example").encode())
        for case in hygiene_cases:
            fails_with(12, hygiene, case, "hygiene control")
    waiting_child = [sys.executable, "-I", "-B", "-c", "from threading import Event\nEvent().wait()"]
    try:
        invoke(waiting_child, deadline, None, 1)
    except Rejection as error:
        need(error.code == 13 and "child deadline" in str(error), 1,
             "timeout control was not reaped at the child deadline")
        reaped = True
    else:
        raise Rejection(1, "timeout control was not reaped")
    return {"manifest_rejections": len(malformed), "link_rejections": link_checks,
            "scratch_rejections": scratch_checks,
            "scratch_entries_created": len(created),
            "hygiene_rejections": len(hygiene_cases), "timeouts_reaped": int(reaped),
            "guard_acceptances": acceptances}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).absolute().parent)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--measure", action="store_true", help="print a candidate receipt before sealing")
    mode.add_argument("--guard", action="store_true",
                     help="run only the path, file, and source checks")
    args = parser.parse_args()
    deadline = monotonic_ns() + OUTER_SECONDS * NS_PER_SECOND
    try:
        root = inspect_root(args.root)
        base = scratch_base(root, os.environ)
        contents = {name: (root.joinpath(name)).read_bytes() for name in sorted(FILES)}
        if not args.measure:
            verify_manifest(root.joinpath(MANIFEST), contents)
        for name, raw in contents.items():
            source = hygiene(raw, name)
            if name in SOURCES:
                scan_source(source, name)
    except Rejection as error:
        print(f"{LABELS[error.code]}: {error}")
        return error.code
    except (OSError, ValueError) as error:
        print(f"GUARD-REJECT: {error}")
        return 12
    if args.guard:
        print(json.dumps({"guard": "passed", "files": len(contents)}, sort_keys=True))
        return 0
    try:
        controls = scanner_controls()
        evidence = verify_children(root, deadline, contents)
        evidence.update(filesystem_controls(root, base, contents, deadline))
        evidence.update(controls)
        evidence["public_files"] = len(contents)
        evidence["bytecode_entries"] = sum(name == "__pycache__" or name.endswith(".pyc")
                                           for name in os.listdir(root))
        receipt = json_receipt(evidence)
        if not args.measure:
            need(contents[RECEIPT] == receipt, 11, "receipt differs from live results")
    except Rejection as error:
        print(f"{LABELS[error.code]}: {error}")
        return error.code
    except (OSError, ValueError, RuntimeError) as error:
        print(f"RUN-ERROR: {error}")
        return 1
    sys.stdout.buffer.write(receipt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
