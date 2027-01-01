"""Check or reseal the exact study and run its live controls."""

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns


FILES = (
    "README.md", "MANUSCRIPT.md", "verify_cubic_brauer_torsion.py", "independent_oracle.py",
    "mutate_cubic_brauer_torsion.py", "verify_bundle.py", "CERTIFICATES.json",
    "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)
ENGINES = FILES[2:4]
SCRIPTS = FILES[2:6]
RECEIPT, MANIFEST = FILES[-2:]
CHILD_SECONDS = 120
OUTER_SECONDS = 600
REJECTION = {10: "MATH-REJECT", 11: "CERT-REJECT", 12: "GUARD-REJECT", 13: "TIMEOUT"}


class Rejected(Exception):
    @property
    def code(self):
        return self.args[0]

    @property
    def message(self):
        return self.args[1]


def check(condition, message, code=12):
    if not condition:
        raise Rejected(code, message)


def inspect(path, directory=False):
    check(".." not in path.parts, "parent traversal")
    path = Path.cwd().joinpath(path)
    try:
        for item in reversed(path.parents):
            check(stat.S_ISDIR(os.lstat(item).st_mode), "ancestor is not a directory")
        kind = os.lstat(path).st_mode
    except OSError as error:
        raise Rejected(12, "path is unavailable") from error
    check(stat.S_ISDIR(kind) if directory else stat.S_ISREG(kind), "unexpected file type")
    return path


def temporary_parent(root, env):
    paths = [Path.cwd().joinpath(Path(env[k])) for k in ("TMPDIR", "TEMP", "TMP") if env.get(k)]
    paths = paths or [Path("/tmp")]
    for path in paths:
        check(".." not in path.parts and not path.is_relative_to(root), "temporary path containment")
        inspect(path, directory=True)
    return paths[0]


def inventory(root, sealing):
    present = {p.name for p in root.iterdir()}
    permitted = set(FILES)
    needed = set(FILES[:-2] if sealing else FILES)
    check(needed <= present <= permitted, "unexpected bundle inventory")
    return {name: inspect(root.joinpath(name)) for name in FILES if name in present}


def hygienic(raw):
    try:
        string = raw.decode("utf-8")
    except UnicodeError as error:
        raise Rejected(12, "file is outside UTF-8") from error
    check(not string.startswith("\ufeff"), "byte order mark")
    check(not any(ord(c) < 32 and c not in "\n\t" or 127 <= ord(c) < 160 for c in string),
          "control byte")
    check(not re.search(r"(?<![\w/])/(?:h[o]me|Users|usr/h[o]me)/[^\s/]+|[A-Za-z]:[\\/]Users[\\/]",
                        string), "absolute user-home path")
    return string


# Module objects can only occur as the receivers of the listed direct attributes.
MODULES = {
    "argparse": {"ArgumentParser"},
    "ast": {"parse", "walk", "iter_child_nodes", "Import", "ImportFrom", "Name", "Attribute",
            "Constant", "Call", "Assert", "Div", "Pow", "Match", "Assign",
            "FunctionDef", "AsyncFunctionDef", "ClassDef", "arg", "ExceptHandler", "Raise", "Store", "Del"},
    "json": {"loads", "dumps", "JSONDecodeError"},
    "os": {"environ", "lstat", "open", "fdopen", "killpg", "chmod",
           "O_WRONLY", "O_CREAT", "O_TRUNC", "O_NOFOLLOW"},
    "re": {"search", "fullmatch"},
    "stat": {"S_ISDIR", "S_ISREG"},
    "signal": {"SIGKILL"},
    "subprocess": {"Popen", "PIPE", "TimeoutExpired"},
    "sys": {"argv", "executable", "flags", "stdout", "exit", "warnoptions"},
}
SYMBOLS = {
    "collections": {"Counter", "defaultdict"},
    "concurrent.futures": {"ThreadPoolExecutor"},
    "fractions": {"Fraction"},
    "hashlib": {"sha256"},
    "itertools": {"combinations", "product"},
    "pathlib": {"Path"},
    "tempfile": {"TemporaryDirectory"},
    "time": {"monotonic_ns"},
}
FORBIDDEN = {
    "pow", "truediv", "float", "complex", "round", "Decimal", "eval", "exec", "getattr",
    "setattr", "delattr", "hasattr", "__import__", "globals", "locals", "vars", "dir",
    "compile", "breakpoint", "memoryview", "help", "input", "builtins", "operator", "importlib",
    "fractions", "from_float", "as_integer_ratio", "timestamp", "total_seconds",
}
DUNDER_NAMES = {"__name__", "__file__"}
PROTECTED = set(MODULES) | {name for names in SYMBOLS.values() for name in names} | {"reject_float"}


def allowable_name(name):
    return name not in FORBIDDEN and (not name.startswith("__") or name in DUNDER_NAMES)


def guarded_json(node):
    kwargs = {item.arg: item.value for item in node.keywords}
    return (len(node.args) == 1 and len(node.keywords) == 2
            and set(kwargs) == {"parse_float", "parse_constant"}
            and all(isinstance(v, ast.Name) and v.id == "reject_float" for v in kwargs.values()))


def exact_source(source):
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise Rejected(12, "invalid source syntax") from error
    nodes = list(ast.walk(tree))
    parent = {child: node for node in nodes for child in ast.iter_child_nodes(node)}
    imports = set()
    float_rejectors = []
    loads_seen = False
    for node in nodes:
        check(not isinstance(node, (ast.Pow, ast.Div, ast.Assert, ast.Match)),
              "prohibited operator, assertion, or match statement")
        if isinstance(node, ast.Constant):
            check(type(node.value) in (int, bool, str, bytes, type(None)), "noninteger literal")
        if isinstance(node, ast.Import):
            for alias in node.names:
                check(alias.asname is None and alias.name in MODULES, "unapproved module import")
                imports.add(alias.name)
        if isinstance(node, ast.ImportFrom):
            for alias in node.names:
                check(node.level == 0 and alias.asname is None
                      and alias.name in SYMBOLS.get(node.module, ()), "unapproved symbol import")
                imports.add(alias.name)
        if isinstance(node, ast.Name):
            check(allowable_name(node.id), "forbidden name")
            if isinstance(node.ctx, (ast.Store, ast.Del)):
                check(node.id not in PROTECTED, "protected name binding")
            if node.id in MODULES:
                owner = parent[node]
                check(isinstance(owner, ast.Attribute) and owner.value is node, "module escape")
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.arg,
                             ast.ExceptHandler)):
            binding = node.arg if isinstance(node, ast.arg) else node.name
            if binding == "reject_float" and isinstance(node, ast.FunctionDef):
                float_rejectors.append(node)
            elif binding:
                check(allowable_name(binding) and binding not in PROTECTED, "unsafe named binding")
        if isinstance(node, ast.Attribute):
            attr = node.attr
            check(allowable_name(attr) and (not attr.startswith("st_") or attr == "st_mode"),
                  "forbidden attribute")
            check(attr != "value" or isinstance(node.value, ast.Name),
                  "value attribute needs a plain name receiver")
            if isinstance(node.value, ast.Name) and node.value.id in MODULES:
                module = node.value.id
                check(module in imports and attr in MODULES[module], "unapproved module attribute")
                if module == "json" and attr == "loads":
                    call = parent[node]
                    check(isinstance(call, ast.Call) and call.func is node and guarded_json(call),
                          "unguarded JSON number parser")
                    loads_seen = True
                if module == "ast" and attr == "parse":
                    call = parent[node]
                    check(isinstance(call, ast.Call) and call.func is node and len(call.args) == 1
                          and not call.keywords and isinstance(call.args[0], ast.Name)
                          and call.args[0].id == "source", "ast.parse call shape")
                    statement = parent.get(call)
                    check(isinstance(statement, ast.Assign) and statement.value is call
                          and len(statement.targets) == 1
                          and isinstance(statement.targets[0], ast.Name), "ast.parse assignment")
                    owner = parent.get(statement)
                    while owner is not None and not isinstance(owner, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        owner = parent.get(owner)
                    check(isinstance(owner, ast.FunctionDef) and owner.name == "exact_source"
                          and len(owner.args.args) == 1 and owner.args.args[0].arg == "source"
                          and parent.get(owner) is tree, "ast.parse call site")
    if loads_seen:
        check(len(float_rejectors) == 1, "JSON number rejector must be unique")
        rejector, = float_rejectors
        check(rejector in tree.body and not rejector.decorator_list and len(rejector.body) == 1
              and isinstance(rejector.body[0], ast.Raise) and rejector.body[0].exc is not None,
              "JSON number rejector must raise")


def json_read(raw):
    try:
        return json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    except (UnicodeError, json.JSONDecodeError) as error:
        raise Rejected(11, "invalid JSON document") from error


def reject_float(token):
    raise Rejected(11, "noninteger JSON number")


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode()


def expect_reject(fn, args, code):
    try:
        fn(*args)
    except Rejected as error:
        check(error.code == code, "negative control reached the wrong check")
        return 1
    raise Rejected(12, "negative control was accepted")


def parser_controls():
    bad_source = (
        "x = 2 ** 3", "x = 4 / 2", "x /= 2", "x = 0.125", "x = 1j", "x = ...",
        "assert False", "from operator import truediv", "import operator",
        "import fractions", "import fractions as f", "from fractions import Fraction as Q",
        "from fractions import Decimal", "from pathlib import *", "from .json import loads",
        "import decimal", "import sys as a", "import time", "from time import time",
        "import os.path", "import importlib", "import builtins",
        "import os\nx = os.stat('x')", "import os\nx = os.lstat('x').st_mtime",
        "import os\nx = os.lstat('x').st_atime", "import os\nx = os.lstat('x').st_ctime",
        "import os\nx = os.lstat('x').st_birthtime",
        "import os\nx = os.sys.modules", "import sys\nx = sys.modules", "import os\nx = os",
        "import ast\nx = ast.sys.modules", "import json\nx = json.decoder.scanner",
        "import json\nx = json.load(stream)", "import json\nx = json.JSONDecoder()",
        "from json import loads", "from json import loads as read",
        "import json\nx = json.loads", "import json\nx = json.loads('0.5')",
        "import json\nx = json.loads('0.5', parse_float=reject_float)",
        "import json\nx = json.loads('0.5', parse_constant=reject_float)",
        "import json\nx = json.loads('0.5', parse_float=int, parse_constant=reject_float)",
        "import json\nx = json.loads('0.5', parse_constant=reject_float, **options)",
        "import json\nx = json.loads('0.5', parse_float=reject_float, parse_constant=reject_float, cls=Other)",
        "import json\nx = json.loads('0.5', parse_float=reject_float, parse_constant=reject_float)",
        "import json\ndef reject_float(x):\n return x\n"
        "json.loads('0.5', parse_float=reject_float, parse_constant=reject_float)",
        "import json\ndef reject_float(x):\n raise ValueError(x)\n"
        "reject_float = int\njson.loads('0.5', parse_float=reject_float, parse_constant=reject_float)",
        "def f(json):\n return json",
        "try:\n raise ValueError()\nexcept ValueError as reject_float:\n pass",
        "match x:\n case {'v': v, **reject_float}: pass",
        "match 1:\n case object(__truediv__=d):\n  x = d(2)",
        "match 1:\n case object(st_mtime=t):\n  x = t",
        "import ast\nx = ast.parse('0.5').body[0].value.value",
        "import ast\ndef exact_source(source):\n tree = ast.parse(source)\n return tree.body[0].value.value",
        "import ast\ndef exact_source(source):\n tree = ast.parse(source)\n e = tree.body[0]\n return e.value.value",
        "import json\njson = foo", "x = y.__class__", "x = __builtins__", "x = y.from_float(0)",
        "if",
    )
    prohibited_calls = ("pow", "truediv", "float", "complex", "round", "Decimal", "eval", "exec",
                        "getattr", "setattr", "delattr", "hasattr", "__import__", "globals", "locals",
                        "vars", "dir", "compile", "breakpoint", "memoryview", "help", "input")
    sources = bad_source + tuple(f"{name}(0)" for name in prohibited_calls)
    source_count = sum(expect_reject(exact_source, (snippet,), 12) for snippet in sources)
    exact_source("import json\nfrom fractions import Fraction\n"
                 "def reject_float(token):\n raise ValueError(token)\n"
                 "json.loads('1', parse_float=reject_float, parse_constant=reject_float)\n"
                 "x = Fraction(1, 3) * (1 << 2)")
    malformed = (b"1.0", b"1e0", b"-0.5", b"NaN", b"Infinity", b"-Infinity",
                 b"[1, 2.5]", b'{"x":3e-1}', b"\xef\xbb\xbf{}", b"\xff")
    json_count = sum(expect_reject(json_read, (item,), 11) for item in malformed)
    check(json_read(b'{"x":[1,-2]}') == {"x": [1, -2]}, "integer JSON positive control")
    return {"ast_rejections": source_count, "json_rejections": json_count}


def manifest_bytes(contents):
    return "".join(f"{sha256(contents[name]).hexdigest()}  {name}\n"
                   for name in sorted(contents)).encode("ascii")


def validate_manifest(raw, contents):
    lines = raw.split(b"\n")
    check(lines[-1] == b"" and len(lines) == len(contents) + 1, "manifest line count")
    entries = {}
    for line in lines[:-1]:
        match = re.fullmatch(rb"([0-9a-f]{64})  ([A-Za-z0-9_.-]+)", line)
        check(match is not None, "malformed manifest line")
        digest, basename = match.groups()
        name = basename.decode("ascii")
        check(name in contents and name not in entries, "manifest filename")
        entries[name] = digest
    check(list(entries) == sorted(contents), "manifest order")
    check(all(entries[name] == sha256(raw_file).hexdigest().encode("ascii")
              for name, raw_file in contents.items()), "manifest digest mismatch")


def manifest_controls(contents):
    valid = manifest_bytes(contents)
    validate_manifest(valid, contents)
    wrong_digest = (b"1" if valid.startswith(b"0") else b"0") + valid[1:]
    lines = valid.splitlines(keepends=True)
    inputs = (valid.replace(b"\n", b"\r\n"), wrong_digest, b"!" + valid[1:], valid[:-1],
              b"".join(reversed(lines)), lines[0] * 2 + b"".join(lines[2:]))
    return sum(expect_reject(validate_manifest, (bad, contents), 12) for bad in inputs)


def launch(script, root, options=(), optimized=False, env=None, timeout=CHILD_SECONDS, deadline=None):
    args = [sys.executable, "-I", "-B"]
    if optimized:
        args.append("-O")
    if "error" in sys.warnoptions:
        args += ["-W", "error"]
    runtime_env = dict(os.environ if env is None else env, PYTHONDONTWRITEBYTECODE="1")
    started = monotonic_ns()
    if deadline is not None:
        remaining = (deadline - started) // 1_000_000_000
        check(remaining > 0, "outer time limit", 13)
        timeout = min(timeout, remaining)
    with subprocess.Popen([*args, str(script), "--root", str(root), *options],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=runtime_env,
                          start_new_session=True) as child:
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            child.communicate()
            raise Rejected(13, "child exceeded its time limit") from None
        return (child.returncode, stdout, stderr), monotonic_ns() - started


def path_controls(root, temp, files, deadline):
    with TemporaryDirectory(dir=temp, prefix="brauer_paths_") as staging:
        area = Path(staging)
        fixture = area.joinpath("fixture")
        fixture.mkdir()
        for name, path in files.items():
            (fixture.joinpath(name)).write_bytes(path.read_bytes())
        boundary = fixture.joinpath("scratch")
        boundary.mkdir()
        before = sorted((p.relative_to(fixture), p.is_dir()) for p in fixture.rglob("*"))
        temp_count = 0
        for variable in ("TMPDIR", "TEMP", "TMP"):
            env = dict(os.environ)
            for key in ("TMPDIR", "TEMP", "TMP"):
                env.pop(key, None)
            env[variable] = str(boundary)
            for name in SCRIPTS[2:]:
                options = ("--seal",) if name == SCRIPTS[-1] else ()
                result, _ = launch(root.joinpath(name), fixture, options, env=env, deadline=deadline)
                check(result[0] == 12 and result[1].startswith(b"GUARD-REJECT ") and not result[2],
                      "live temporary containment rejection")
                temp_count += 1
        after = sorted((p.relative_to(fixture), p.is_dir()) for p in fixture.rglob("*"))
        check(before == after and not list(boundary.iterdir()), "temporary controls created files")
        boundary.rmdir()
        indirect = area.joinpath("indirect")
        indirect.symlink_to(fixture, target_is_directory=True)
        nested = fixture.joinpath("nested")
        nested.mkdir()
        path_count = 0
        for name in SCRIPTS:
            options = ("--math",) if name in ENGINES else (("--seal",) if name == SCRIPTS[-1] else ())
            for target in (indirect, indirect.joinpath(nested.name)):
                result, _ = launch(root.joinpath(name), target, options, deadline=deadline)
                check(result[0] == 12 and result[1].startswith(b"GUARD-REJECT ") and not result[2],
                      "live unresolved symlink rejection")
                path_count += 1
        nested.rmdir()
        regular = fixture.joinpath("CERTIFICATES.json")
        regular.unlink()
        regular.symlink_to(root.joinpath(regular.name))
        for name in SCRIPTS:
            options = ("--math",) if name in ENGINES else (("--seal",) if name == SCRIPTS[-1] else ())
            result, _ = launch(root.joinpath(name), fixture, options, deadline=deadline)
            check(result[0] == 12 and result[1].startswith(b"GUARD-REJECT ") and not result[2],
                  "live file symlink rejection")
            path_count += 1
        regular.unlink()
        regular.write_bytes(b"\xef\xbb\xbf{}\n")
        cert_code_count = 0
        for name in ENGINES:
            result, _ = launch(root.joinpath(name), fixture, deadline=deadline)
            check(result[0] == 11 and result[1].startswith(b"CERT-REJECT ") and not result[2],
                  "single certificate exit status")
            cert_code_count += 1
        blocker = area.joinpath("timeout_control.py")
        blocker.write_text("while True:\n    pass\n", encoding="utf-8")
        timeout_count = expect_reject(launch, (blocker, fixture, (), False, None, 0, deadline), 13)
    return {"timeout_rejections": timeout_count, "temporary_rejections": temp_count, "temporary_files_created": len(set(after) - set(before)),
            "path_rejections": path_count, "certificate_exit_rejections": cert_code_count}


def run_live(root, temp, files, deadline):
    counts = dict(parser_controls())
    counts.update(path_controls(root, temp, files, deadline))
    measures = {}
    certificate = files["CERTIFICATES.json"].read_bytes()
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = {}
        for name in ENGINES:
            for optimized in (False, True):
                jobs[name, optimized, False] = pool.submit(
                    launch, root.joinpath(name), root, optimized=optimized, deadline=deadline)
                jobs[name, optimized, True] = pool.submit(
                    launch, root.joinpath(name), root, ("--emit",), optimized=optimized, deadline=deadline)
        suites = {optimized: pool.submit(launch, root.joinpath(SCRIPTS[2]), root,
                                        optimized=optimized, timeout=OUTER_SECONDS, deadline=deadline)
                  for optimized in (False, True)}
        engine_replays = 0
        for name in ENGINES:
            emitted = {}
            for optimized in (False, True):
                result, elapsed = jobs[name, optimized, False].result()
                if result[0] in REJECTION:
                    raise Rejected(result[0], result[1].decode("utf-8").strip())
                check(result == (0, b"PASS\n", b""), "exact engine replay", 10)
                measures[f"{name}:optimized={int(optimized)}"] = elapsed
                engine_replays += 1
                result, elapsed = jobs[name, optimized, True].result()
                if result[0] in REJECTION:
                    raise Rejected(result[0], result[1].decode("utf-8").strip())
                check(result[0] == 0 and not result[2], "engine emit replay", 10)
                emitted[optimized] = result[1]
                measures[f"{name}:emit:optimized={int(optimized)}"] = elapsed
                engine_replays += 1
            check(emitted[False] == emitted[True] == certificate, "optimized emit parity", 10)
        suite_outputs = {}
        for optimized in (False, True):
            result, elapsed = suites[optimized].result()
            code, stdout, stderr = result
            if code in REJECTION:
                raise Rejected(code, stdout.decode("utf-8").strip())
            check(code == 0 and not stderr, "mutation suite outcome", 10)
            suite_outputs[optimized] = stdout
            measures[f"{SCRIPTS[2]}:optimized={int(optimized)}"] = elapsed
        check(suite_outputs[False] == suite_outputs[True], "optimized mutation parity", 10)
        suite_counts = json_read(suite_outputs[False])
        check(type(suite_counts) is dict and suite_outputs[False] == encode(suite_counts)
              and all(type(v) is int and v >= 0 for v in suite_counts.values())
              and suite_counts.get("crash_as_kill") == 0
              and suite_counts.get("wrongly_scored_crashes", 0) > 0, "mutation suite record", 10)
        counts.update(suite_counts)
    counts["engine_replays"] = engine_replays
    return counts, measures


def write_target(root, name, content):
    # Only the two requested seal targets can be opened for writing.
    check(name in (RECEIPT, MANIFEST), "unexpected seal target")
    flag = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW
    with os.fdopen(os.open(root.joinpath(name), flag, 0o644), "wb") as stream:
        stream.write(content)


def execute(root_arg, sealing):
    begin = monotonic_ns()
    root = inspect(root_arg, directory=True)
    inspect(Path(__file__))
    temp = temporary_parent(root, os.environ)
    files = inventory(root, sealing)
    source_names = FILES[:-2] if sealing else FILES
    contents = {name: files[name].read_bytes() for name in source_names}
    if not sealing:
        validate_manifest(contents.pop(MANIFEST), contents)
    for name, raw in contents.items():
        source = hygienic(raw)
        if name in SCRIPTS:
            exact_source(source)
    stable, measurements = run_live(root, temp, files, begin + OUTER_SECONDS * 1_000_000_000)
    demo = {name: contents[name] for name in FILES[:-2]}
    stable["manifest_rejections"] = manifest_controls(demo)
    measurements["total"] = monotonic_ns() - begin
    check(measurements["total"] < OUTER_SECONDS * 1_000_000_000, "outer time limit", 13)
    if sealing:
        receipt = encode({"counts": stable, "elapsed_ns": measurements})
        write_target(root, RECEIPT, receipt)
        contents[RECEIPT] = receipt
        manifest = manifest_bytes(contents)
        write_target(root, MANIFEST, manifest)
        validate_manifest((root.joinpath(MANIFEST)).read_bytes(), contents)
    else:
        receipt = json_read(contents[RECEIPT])
        check(type(receipt) is dict and contents[RECEIPT] == encode(receipt) and set(receipt) == {"counts", "elapsed_ns"}
              and encode(receipt["counts"]) == encode(stable), "sealed receipt counters", 11)
        previous = receipt["elapsed_ns"]
        check(type(previous) is dict and previous.keys() == measurements.keys()
              and all(type(v) is int and 0 < v <= previous["total"] for v in previous.values()),
              "sealed elapsed measurements", 11)
    sys.stdout.buffer.write(encode({"status": "PASS", "counts": stable}))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--seal", action="store_true")
    args = parser.parse_args()
    try:
        execute(args.root, args.seal)
    except Rejected as error:
        print(REJECTION[error.code], error.message)
        return error.code
    except OSError:
        print("GUARD-REJECT unavailable bundle file")
        return 12
    return 0


if __name__ == "__main__":
    sys.exit(main())
