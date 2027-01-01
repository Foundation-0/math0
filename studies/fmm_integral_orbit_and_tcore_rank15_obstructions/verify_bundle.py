"""Verify the nine-file release and replay its live controls."""

import argparse
import ast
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


CHECKERS = ("verify_fmm_obstructions.py", "independent_oracle.py")
MUTATOR = "mutate_fmm_obstructions.py"
PROGRAM = "verify_bundle.py"
SOURCES = (*CHECKERS, MUTATOR, PROGRAM)
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
COVERED = tuple(sorted(("README.md", "MANUSCRIPT.md", "CERTIFICATES.json", RECEIPT, *SOURCES)))
FILES = {*COVERED, MANIFEST}
EXPECTED_CONTROLS = dict(
    semantic_pairs=14, semantic_mutants=28, semantic_kills=28, semantic_survivors=0,
    semantic_crashes=0, certificate_cases=14, certificate_rejections=28,
    math_crash_controls=12, certificate_crash_controls=12, certificate_stage_bypasses=2,
    crash_as_kill=0, crash_selfcheck=2,
)
EXPECTED_GUARDS = dict(path=36, manifest=9, ast=23)
EXACT_MATH = {"isqrt", "gcd", "lcm", "comb", "perm", "factorial"}
BLOCKED_NAMES = {
    "float", "complex", "Float", "Decimal", "eval", "exec", "compile", "getattr",
    "setattr", "delattr", "hasattr", "__import__", "importlib", "builtins", "vars",
    "globals", "locals", "__float__", "__complex__", "__builtins__", "__getattribute__",
    "numpy", "scipy", "sympy", "decimal", "statistics", "pow", "round",
}
MODULES = {
    "argparse", "ast", "collections", "functools", "hashlib", "itertools", "json", "math",
    "os", "pathlib", "re", "shutil", "stat", "subprocess", "sys", "tempfile",
}
# Attributes on specific modules that can produce floats or enable dynamic dispatch.
BLOCKED_MODULE_ATTRS = {
    "sys": {"float_info", "float_repr_style", "modules", "_getframe", "getframe",
            "settrace", "setprofile", "_current_frames", "set_asyncgen_hooks",
            "get_asyncgen_hooks", "unraisablehook", "displayhook", "excepthook",
            "addaudithook", "audit"},
    "os": {"stat", "system", "popen", "execv", "execve", "execl", "execlp", "execvp",
           "execlpe", "execvpe", "spawnl", "spawnle", "spawnlp", "spawnlpe", "spawnv",
           "spawnve", "spawnvp", "spawnvpe", "fork", "forkpty", "kill", "killpg",
           "abort", "posix_spawn", "posix_spawnp", "wait", "waitpid", "waitid",
           "wait3", "wait4", "openpty", "login_tty", "tcgetpgrp", "tcsetpgrp",
           "putenv", "unsetenv", "getloadavg", "sched_yield", "sched_get_priority_max",
           "sched_get_priority_min", "sched_rr_get_interval", "sched_setaffinity",
           "sched_getaffinity", "sched_param", "sched_setscheduler", "sched_getscheduler"},
    "subprocess": {"getoutput", "getstatusoutput"},
    "pathlib": set(),
    "json": set(),
    "math": set(),
    "stat": set(),
    "re": set(),
    "shutil": set(),
    "tempfile": set(),
    "argparse": set(),
    "ast": set(),
    "hashlib": set(),
    "itertools": set(),
    "collections": set(),
    "functools": set(),
}
# Attribute names that return floats on common stdlib result objects.
FLOAT_ATTRS = {"st_mtime", "st_atime", "st_ctime", "st_birthtime", "real", "imag"}
RECORD = rb"([0-9a-f]{64})  ([A-Za-z0-9_.]+)"


class GuardError(Exception):
    pass


class ReplayError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def safe_path(raw, *, directory=False, optional=False):
    raw = os.fspath(raw)
    absolute = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    parts = [component for component in absolute.split(os.sep) if component]
    path = os.sep
    try:
        mode = os.lstat(path).st_mode
        for i, component in enumerate(parts):
            path = os.path.join(path, component)
            try:
                mode = os.lstat(path).st_mode
            except FileNotFoundError:
                if optional and i == len(parts) - 1:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise GuardError("symlink path component")
            if i < len(parts) - 1 and not stat.S_ISDIR(mode):
                raise GuardError("path ancestor must be a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("unexpected path type")
        return Path(absolute).resolve(strict=True)
    except OSError as issue:
        raise GuardError("unavailable path") from issue


def validate_locations(raw, writing):
    own_file = safe_path(__file__)
    if raw is None:
        raw = own_file.parent
    root = safe_path(raw, directory=True)
    raw_absolute = Path(os.path.abspath(raw))
    configured = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(name)
        if not value:
            continue
        if Path(os.path.abspath(value)).is_relative_to(raw_absolute):
            raise GuardError("temp path inside root")
        record = safe_path(value, directory=True)
        if record.is_relative_to(root):
            raise GuardError("temp path inside root")
        configured.append(record)

    optional = {RECEIPT, MANIFEST} if writing else set()
    for name in sorted(FILES):
        safe_path(root.joinpath(name), optional=True)
    present = {item.name for item in root.iterdir()}
    if not FILES - optional <= present <= FILES:
        raise GuardError("bundle file coverage")

    if configured:
        return root, configured[0]
    for location in ("/dev/shm", "/tmp"):
        try:
            candidate = safe_path(location, directory=True)
        except GuardError:
            continue
        if not candidate.is_relative_to(root):
            return root, candidate
    raise GuardError("no verified temporary directory outside root")


def read_manifest(root):
    with root.joinpath(MANIFEST).open("rb") as stream:
        data = stream.read()
    if b"\r" in data:
        raise GuardError("manifest requires LF line endings")
    if not data.endswith(b"\n"):
        raise GuardError("manifest requires terminal LF")
    records = {}
    for line in data[:-1].split(b"\n"):
        record = re.fullmatch(RECORD, line)
        if not record:
            raise GuardError("malformed manifest record")
        digest, filename = (x.decode("ascii") for x in record.groups())
        if filename in records:
            raise GuardError("duplicate manifest entry")
        records[filename] = digest
    if records.keys() != set(COVERED) or len(records) != 8:
        raise GuardError("manifest entry coverage")
    for filename, wanted in records.items():
        actual = hashlib.sha256(root.joinpath(filename).read_bytes()).hexdigest()
        if actual != wanted:
            raise GuardError("manifest digest mismatch")


def scan_source(source, filename):
    def reject(node, message):
        line = 0 if isinstance(node, ast.Div) else node.lineno
        raise GuardError(f"AST exactness {filename}:{line} {message}")

    try:
        tree = ast.parse(source, filename=filename)
    except SyntaxError as issue:
        raise GuardError(f"AST exactness {filename} invalid syntax") from issue
    parents = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
    module_aliases = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for item in node.names:
                if item.name not in MODULES:
                    reject(node, "import outside the standard-library allowlist")
                module_aliases[item.asname or item.name] = item.name
        if isinstance(node, ast.ImportFrom):
            if node.level or node.module not in MODULES or any(x.name == "*" for x in node.names):
                reject(node, "unsupported import")
            if node.module == "math" and any(x.name not in EXACT_MATH for x in node.names):
                reject(node, "inexact math import")
            for item in node.names:
                module_aliases[item.asname or item.name] = None

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) not in (
                int, bool, str, bytes, type(None), type(Ellipsis)):
            reject(node, "inexact numeric literal")
        if isinstance(node, (ast.Assert, ast.Div, ast.Global, ast.Nonlocal)):
            reject(node, "unsupported assertion, division or binding")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            exponent = node.right
            if not (isinstance(exponent, ast.Constant) and type(exponent.value) is int
                    and exponent.value >= 0):
                reject(node, "inexact exponentiation")
        if isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
                base = module_aliases.get(func.value.id)
                if base == "json" and func.attr in ("loads", "load"):
                    if not any(kw.arg == "parse_float" for kw in node.keywords):
                        reject(node, "json parse without parse_float rejection")
        names = ()
        if isinstance(node, ast.Name):
            names = (node.id,)
            if node.id in module_aliases and module_aliases[node.id] is not None:
                parent = parents.get(node)
                if not isinstance(parent, ast.Attribute) or parent.value is not node:
                    reject(node, "module alias escape")
                base = module_aliases[node.id]
                if parent.attr in BLOCKED_MODULE_ATTRS.get(base, set()):
                    reject(node, "blocked module attribute")
                if base == "math" and parent.attr not in EXACT_MATH:
                    reject(node, "inexact math attribute or module alias escape")
        elif isinstance(node, ast.Attribute):
            names = (node.attr,)
            if node.attr.startswith("__") or node.attr in {
                    "modules", "f_globals", "f_locals", "f_builtins", "gi_frame", "cr_frame",
            }:
                reject(node, "reflective attribute")
            if node.attr in FLOAT_ATTRS:
                reject(node, "float-producing attribute")
        elif isinstance(node, ast.alias):
            names = (*node.name.split("."), node.asname)
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef,
                               ast.ExceptHandler, ast.MatchAs, ast.MatchStar)):
            names = (node.name,)
        elif isinstance(node, ast.arg):
            names = (node.arg,)
        elif isinstance(node, ast.MatchMapping):
            names = (node.rest,)
        if any(name in BLOCKED_NAMES for name in names):
            reject(node, "forbidden identifier")


def manifest_bytes(directory):
    lines = []
    for name in COVERED:
        digest = hashlib.sha256(directory.joinpath(name).read_bytes()).hexdigest()
        lines.append(f"{digest}  {name}\n")
    return "".join(lines).encode("ascii")


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("ascii")


def reject_json_float(token):
    raise ReplayError("non-integer JSON number")


def child(script, root, args=(), env=None):
    optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
    return subprocess.run(
        [sys.executable, "-I", *optimize, "-B", "-W", "error", os.fspath(script),
         "--root", os.fspath(root), *args],
        capture_output=True, check=False, timeout=60, env=env,
    )


def guard_replays(root, work):
    fixture = work.joinpath("fixture")
    fixture.mkdir()
    for name in COVERED:
        source = root.joinpath(name)
        destination = fixture.joinpath(name)
        if name == RECEIPT and not source.exists():
            destination.write_bytes(b"{}\n")
        else:
            shutil.copyfile(source, destination)
    manifest = fixture.joinpath(MANIFEST)
    clean = manifest_bytes(fixture)
    manifest.write_bytes(clean)
    receipts = dict(path=0, manifest=0, ast=0)
    temp_keys = ("TMPDIR", "TEMP", "TMP")
    environment = {key: value for key, value in os.environ.items() if key not in temp_keys}
    environment["PYTHONDONTWRITEBYTECODE"] = "1"

    def rejected(kind, script, where, message, env=environment):
        options = ("--check",) if script.name == PROGRAM else ()
        result = child(script, where, options, env)
        expected = ("GUARD_FAILURE " + message).encode("ascii")
        require(result.returncode == 4 and not result.stdout and
                result.stderr.startswith(expected) and len(result.stderr.splitlines()) == 1,
                f"{kind} guard control {script.name}: {message}: {result.returncode} {result.stderr!r}")
        receipts[kind] += 1

    root_link = work.joinpath("linked-root")
    root_link.symlink_to(fixture, target_is_directory=True)
    ancestor = work.joinpath("linked-parent")
    ancestor.symlink_to(work, target_is_directory=True)
    readme = fixture.joinpath("README.md")
    original_readme = work.joinpath("original-readme")
    readme.rename(original_readme)
    readme.symlink_to(original_readme)
    for name in SOURCES:
        rejected("path", root.joinpath(name), fixture, "symlink path component")
    readme.unlink()
    original_readme.rename(readme)

    own_links = work.joinpath("linked-programs")
    own_links.mkdir()
    for name in SOURCES:
        script = root.joinpath(name)
        rejected("path", script, root_link, "symlink path component")
        rejected("path", script, ancestor.joinpath(fixture.name), "symlink path component")
        rejected("path", script, root_link.joinpath("..", fixture.name), "symlink path component")
        rejected("path", script, fixture, "symlink path component",
                 {**environment, "TMPDIR": str(root_link)})
        for i, key in enumerate(temp_keys):
            set_before = {earlier: str(work) for earlier in temp_keys[:i]}
            rejected("path", script, fixture, "temp path inside root",
                     {**environment, **set_before, key: str(fixture)})
        symlink_program = own_links.joinpath(name)
        symlink_program.symlink_to(script)
        rejected("path", symlink_program, fixture, "symlink path component")

    script = root.joinpath(PROGRAM)
    lines = clean.splitlines(keepends=True)
    bad_manifests = (
        (clean.replace(b"\n", b"\r\n"), "manifest requires LF line endings"),
        (lines[0] + b"".join(lines[:-1]), "duplicate manifest entry"),
        (clean + b"0" * 64 + b"  extra.txt\n", "manifest entry coverage"),
        (b"".join(lines[:-1]), "manifest entry coverage"),
        (b"!" + clean[1:], "malformed manifest record"),
        ((b"1" if clean.startswith(b"0") else b"0") + clean[1:], "manifest digest mismatch"),
    )
    for contents, error in bad_manifests:
        manifest.write_bytes(contents)
        rejected("manifest", script, fixture, error)
    manifest.write_bytes(clean)
    extra = fixture.joinpath("extra.txt")
    extra.touch()
    rejected("manifest", script, fixture, "bundle file coverage")
    extra.unlink()
    readme.rename(original_readme)
    rejected("manifest", script, fixture, "bundle file coverage")
    original_readme.rename(readme)
    bytecode = fixture.joinpath("__pycache__")
    bytecode.mkdir()
    rejected("manifest", script, fixture, "bundle file coverage")
    bytecode.rmdir()

    bad_sources = (
        "n = 0.5", "eval('1')", "import math as m\nm.sqrt(4)", "getattr(None, 'x')",
        "from math import sqrt as s\ns(4)", "import builtins as b\nb.eval('1')",
        "from os import path as globals", "n = 2j", "n = 7 / 2",
        "import math as m\nother = m", "import decimal as d", "vars(None)",
        "class Float:\n    pass",
        "n = 2 ** -1", "n = 2 ** x", "n = pow(2, 3)", "n = round(3)",
        "n = Decimal('1')", "import sys\nn = sys.float_info.epsilon",
        "import os\nn = os.stat('.').st_mtime", "import os\nn = os.lstat('.').st_mtime",
        "import json\nn = json.loads('1.2')", "def f(x: float):\n    return x",
    )
    for i, source in enumerate(bad_sources):
        target = fixture.joinpath(SOURCES[i % len(SOURCES)])
        contents = target.read_bytes()
        target.write_bytes(contents + b"\n" + source.encode("ascii") + b"\n")
        manifest.write_bytes(manifest_bytes(fixture))
        rejected("ast", script, fixture, "AST exactness")
        target.write_bytes(contents)
    manifest.write_bytes(clean)
    return receipts


def replay(root, outside):
    for filename in SOURCES:
        scan_source(root.joinpath(filename).read_bytes(), filename)
    results = []
    for name in CHECKERS:
        result = child(root.joinpath(name), root)
        require(result.returncode == 0 and not result.stderr, f"{name}: {result.stderr!r}")
        results.append(result.stdout)
    require(results[0] == results[1], "independent mathematics disagreement")
    mathematics = json.loads(results[0], parse_float=reject_json_float)
    result = child(root.joinpath(MUTATOR), root)
    require(result.returncode == 0 and not result.stderr, f"mutation suite: {result.stderr!r}")
    controls = json.loads(result.stdout, parse_float=reject_json_float)
    require(controls == EXPECTED_CONTROLS, "mutation, tamper or crash control coverage")
    with tempfile.TemporaryDirectory(prefix="fmm-guards-", dir=outside) as directory:
        guards = guard_replays(root, Path(directory))
    require(guards == EXPECTED_GUARDS, "guard control coverage")

    core, orbit = mathematics["core"], mathematics["orbit"]
    message = (
        f"PASS mixed rational-gauge orbit cap {orbit['mixed_cap']} over Z\n"
        "PASS each component: 384 AAB, 256 ABB forbidden triples; 576 words of each type\n"
        f"PASS Tcore rank >= {core['lower_bound']} over F_2 and Z; "
        f"{len(core['passing'])} first factors, {core['triples']} candidate terms\n"
        f"PASS {controls['semantic_kills']}/{controls['semantic_mutants']} semantic mutations; "
        f"{controls['certificate_rejections']}/{2 * controls['certificate_cases']} certificate refusals\n"
        f"PASS {controls['math_crash_controls'] + controls['certificate_crash_controls']} crash controls; "
        f"crash_as_kill={controls['crash_as_kill']}; {sum(guards.values())} guard controls\n"
        "PASS 8/8 SHA-256 entries; PYCACHE=0\n"
    ).encode("ascii")
    receipt = dict(
        schema=1, manifest_entries=len(COVERED), pycache=0,
        check_stdout_sha256=hashlib.sha256(message).hexdigest(),
        certificate_sha256=hashlib.sha256(results[0]).hexdigest(),
        orbit=dict(mixed_cap=orbit["mixed_cap"], pair_witnesses=orbit["pair_witnesses"],
                   components=[dict(forbidden=c["forbidden"], words=c["noninteger_words"],
                                    a_maxima=c["a_maxima"]) for c in orbit["components"]]),
        core=dict(lower_bound=core["lower_bound"], rings=["F_2", "Z"], target=core["target"],
                  invertible_slices=len(core["invertible"]), tight_slices=len(core["tight"]),
                  spaces=len(core["spaces"]), eligible_first_factors=len(core["eligible_a"]),
                  passing_first_factors=len(core["passing"]), survivor_rank=core["survivor_rank"],
                  triples=core["triples"], annihilator=core["annihilator"]),
        controls=controls, guards=guards,
    )
    return canonical(receipt), message


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        root, outside = validate_locations(args.root, args.write)
        if args.check:
            read_manifest(root)
        receipt, output = replay(root, outside)
        if args.write:
            root.joinpath(RECEIPT).write_bytes(receipt)
            root.joinpath(MANIFEST).write_bytes(manifest_bytes(root))
            read_manifest(root)
        else:
            require(root.joinpath(RECEIPT).read_bytes() == receipt, "bundle receipt mismatch")
        require({p.name for p in root.iterdir()} == FILES, "final nine-file inventory")
    except GuardError as error:
        print("GUARD_FAILURE", error, file=sys.stderr)
        return 4
    except ReplayError as error:
        print("REPLAY_FAILURE", error, file=sys.stderr)
        return 5
    sys.stdout.buffer.write(output)
    return 0


if __name__ == "__main__":
    sys.exit(main())
