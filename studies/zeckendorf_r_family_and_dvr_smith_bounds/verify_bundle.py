"""Check inventory, exact arithmetic, independent evidence and the sealed receipt."""

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time

ENGINES = ("verify_zeckendorf_smith.py", "independent_oracle.py")
SOURCES = (*ENGINES, "mutate_zeckendorf_smith.py", "verify_bundle.py")
MANIFEST = "SHA256SUMS.txt"
PAYLOAD = (*SOURCES, "README.md", "MANUSCRIPT.md", "CERTIFICATES.json", "BUNDLE_RECEIPT.json")
FILES = (*PAYLOAD, MANIFEST)
MODES = ((), ("-O",), ("-W", "error"))
FROM_IMPORTS = {
    "concurrent.futures": {"ThreadPoolExecutor"}, "fractions": {"Fraction"},
    "itertools": {"combinations", "product"}, "math": {"gcd"}, "pathlib": {"Path"},
}
MODULE_MEMBERS = {
    "argparse": {"ArgumentParser", "SUPPRESS"},
    "ast": {"Attribute", "BinOp", "Call", "ClassDef", "Constant", "Del", "FormattedValue",
            "FunctionDef", "Import", "ImportFrom", "JoinedStr", "Mod", "Name", "Raise",
            "Store", "arg", "iter_child_nodes", "parse", "walk"},
    "hashlib": {"sha256"},
    "itertools": {"product"},
    "json": {"dumps", "loads", "JSONDecodeError"},
    "os": {"environ", "kill", "killpg", "listdir", "lstat", "path", "sep", "symlink"},
    "re": {"compile"},
    "shutil": {"copyfile"},
    "signal": {"SIGKILL"},
    "stat": {"S_ISDIR", "S_ISREG"},
    "subprocess": {"PIPE", "Popen", "TimeoutExpired", "run"},
    "sys": {"executable", "exit", "flags", "stderr", "stdout", "warnoptions"},
    "tempfile": {"TemporaryDirectory"},
    "time": {"monotonic", "sleep"},
}
BANNED = frozenset((
    "p" "ow", "truediv", "__truediv__", "itruediv", "__itruediv__", "float", "complex",
    "round", "Decimal", "eval", "exec", "getattr", "__import__", "vars", "globals", "locals",
    "literal_eval", "load", "JSONDecoder", "raw_decode", "format", "format_map",
    "st_atime", "st_mtime", "st_ctime", "st_birthtime",
))
HOST_PATH = re.compile(rb"(?:/ho" rb"me/|/Us" rb"ers/|[A-Za-z]:[\\/]Users[\\/])")
MANIFEST_LINE = re.compile(rb"([0-9a-f]{64})  ([A-Za-z_.]+)")


class GuardReject(Exception):
    pass


class MathReject(Exception):
    pass


class CertReject(Exception):
    pass


class ControlReject(Exception):
    pass


class ChildCrash(Exception):
    pass


class HarnessError(Exception):
    pass


class TimedOut(Exception):
    pass


def guard(condition, message):
    if not condition:
        raise GuardReject(message)


def check_components(value, directory):
    path = Path.cwd().joinpath(value)
    prefixes = [*reversed(path.parents), path]
    for index, prefix in enumerate(prefixes):
        mode = os.lstat(prefix).st_mode
        test = stat.S_ISDIR if directory or index < len(prefixes) - 1 else stat.S_ISREG
        guard(test(mode), "unsafe path component")
    return path


def inspect_root(value):
    check_components(__file__, False)
    root = check_components(value, True)
    guard(set(os.listdir(root)) == set(FILES), "wrong file inventory")
    for name in FILES:
        check_components(root.joinpath(name), False)
    return root


def select_temp_base(root):
    bundle = Path(os.path.realpath(root))
    candidates = [Path(os.path.realpath(os.environ[key])) for key in ("TMPDIR", "TEMP", "TMP")
                  if os.environ.get(key)]
    candidates.append(Path(os.path.realpath(Path(os.sep).joinpath("tmp"))))
    for candidate in candidates:
        guard(candidate != bundle and bundle not in candidate.parents, "temporary path inside root")
    return check_components(candidates[0], True)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def dump(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def reject_float(token):
    raise GuardReject("noninteger JSON token")


def manifest_records(raw):
    guard(raw.endswith(b"\n") and b"\r" not in raw, "manifest line endings")
    recorded = {}
    for line in raw[:-1].split(b"\n"):
        fields = MANIFEST_LINE.fullmatch(line)
        guard(fields is not None, "malformed manifest line")
        sha, filename = fields.groups()
        name = filename.decode("ascii")
        guard(name not in recorded, "duplicate manifest name")
        recorded[name] = sha.decode("ascii")
    guard(set(recorded) == set(PAYLOAD), "wrong manifest inventory")
    return recorded


def check_manifest(raw, contents):
    recorded = manifest_records(raw)
    for name in PAYLOAD:
        guard(recorded[name] == digest(contents[name]), "manifest digest mismatch")


def math_syntax(source):
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError) as error:
        raise GuardReject("invalid source syntax") from error
    parent = {child: node for node in ast.walk(tree) for child in ast.iter_child_nodes(node)}
    json_readers = []
    rejectors = []
    for node in ast.walk(tree):
        guard(type(node).__name__ not in {"P" "ow", "Div"}, "inexact arithmetic operator")
        if isinstance(node, ast.Constant):
            guard(type(node.value).__name__ not in {"float", "complex"}, "inexact literal")
        if isinstance(node, ast.Import):
            guard(all(alias.name in MODULE_MEMBERS and alias.asname is None for alias in node.names),
                  "unapproved module import")
        if isinstance(node, ast.ImportFrom):
            guard(node.level == 0 and all(alias.name in FROM_IMPORTS.get(node.module, ())
                                          and alias.asname is None for alias in node.names),
                  "unapproved imported name")
        if isinstance(node, ast.Name):
            guard(node.id not in BANNED, "unapproved name")
            if node.id in MODULE_MEMBERS:
                guard(isinstance(parent[node], ast.Attribute) and parent[node].value is node,
                      "indirect module access")
        if isinstance(node, ast.Attribute):
            guard(node.attr not in BANNED and (not node.attr.startswith("__") or node.attr == "__name__"),
                  "unapproved attribute")
            if isinstance(node.value, ast.Name) and node.value.id in MODULE_MEMBERS:
                guard(node.attr in MODULE_MEMBERS[node.value.id], "unapproved module attribute")
                if node.value.id == "os" and node.attr == "path":
                    guard(isinstance(parent[node], ast.Attribute) and parent[node].attr == "realpath",
                          "unapproved path module attribute")
            if node.attr == "loads":
                call = parent[node]
                guard(isinstance(node.value, ast.Name) and node.value.id == "json"
                      and isinstance(call, ast.Call) and call.func is node, "indirect JSON reader")
                json_readers.append(call)
        if isinstance(node, ast.FormattedValue):
            spec = node.format_spec
            guard(spec is None or (isinstance(spec, ast.JoinedStr) and not spec.values),
                  "inexact format specification")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            guard(not (isinstance(node.left, ast.Constant) and isinstance(node.left.value, str)),
                  "string formatting operator")
        if isinstance(node, ast.arg):
            guard(node.arg != "reject_float", "shadowed JSON rejection")
        if isinstance(node, ast.ClassDef):
            guard(node.name != "reject_float", "shadowed JSON rejection")
        if isinstance(node, ast.FunctionDef) and node.name == "reject_float":
            guard(not node.decorator_list, "decorated JSON rejection")
            rejectors.append(node)
    for call in json_readers:
        keywords = {field.arg: field.value for field in call.keywords}
        guard(None not in keywords and all(isinstance(keywords.get(name), ast.Name)
              and keywords[name].id == "reject_float" for name in ("parse_float", "parse_constant")),
              "inexact JSON parser")
    if json_readers:
        guard(len(rejectors) == 1 and rejectors[0] in tree.body
              and len(rejectors[0].body) == 1 and isinstance(rejectors[0].body[0], ast.Raise)
              and rejectors[0].body[0].exc is not None, "ineffective JSON rejection")
        guard(all(not (isinstance(node, ast.Name) and node.id == "reject_float"
                       and isinstance(node.ctx, (ast.Store, ast.Del))) for node in ast.walk(tree)),
              "reassigned JSON rejection")


def check_hygiene(contents):
    for name, raw in contents.items():
        guard(raw and raw.endswith(b"\n") and all(byte == 10 or 32 <= byte <= 126 for byte in raw),
              f"non-ASCII or control bytes in {name}")
        guard(not HOST_PATH.search(raw), f"host user path in {name}")
    guard_controls = {}
    for name in SOURCES:
        math_syntax(contents[name].decode("ascii"))
        guard_controls[name] = digest(contents[name])
    return guard_controls


def rejected(action, reason):
    try:
        action()
    except GuardReject as error:
        guard(str(error) == reason, f"wrong rejection for control: {error}")
    else:
        raise GuardReject(f"negative control escaped: {reason}")
    return 1


def scanner_controls():
    prefix = "import json\ndef reject_float(token):\n    raise ValueError(token)\n"
    controls = (
        ("x = 1 ** 2", "inexact arithmetic operator"),
        ("x = 1 / 2", "inexact arithmetic operator"),
        ("x = p" "ow(2, 3)", "unapproved name"),
        ("import fractions", "unapproved module import"),
        ("from fractions import math", "unapproved imported name"),
        ("import operator", "unapproved module import"),
        ("import math", "unapproved module import"),
        ("from math import sin", "unapproved imported name"),
        ("x = fractions.operator.truediv(1, 2)", "unapproved attribute"),
        ("x = operator.itruediv(1, 2)", "unapproved attribute"),
        ("x = item.__truediv__(2)", "unapproved attribute"),
        ("x = item.__itruediv__(2)", "unapproved attribute"),
        ("x = 1.25", "inexact literal"),
        ("x = 1j", "inexact literal"),
        ("x = float(1)", "unapproved name"),
        ("x = complex(1)", "unapproved name"),
        ("x = round(1)", "unapproved name"),
        ("x = Decimal(1)", "unapproved name"),
        ("x = eval('1')", "unapproved name"),
        ("exec('x = 1')", "unapproved name"),
        ("x = getattr(obj, 'field')", "unapproved name"),
        ("x = __import__('operator')", "unapproved name"),
        ("x = globals()", "unapproved name"),
        ("x = locals()", "unapproved name"),
        ("x = vars(obj)", "unapproved name"),
        ("x = ast.literal_eval('1.5')", "unapproved attribute"),
        ("x = obj.__class__.__dict__", "unapproved attribute"),
        ("x = '{0.st_mtime}'.format(info)", "unapproved attribute"),
        ("x = '{stamp.st_mtime}'.format_map(vals)", "unapproved attribute"),
        ("x = os.lstat('x').st_mtime", "unapproved attribute"),
        ("x = os.lstat('x').st_atime", "unapproved attribute"),
        ("x = os.lstat('x').st_ctime", "unapproved attribute"),
        ("x = os.lstat('x').st_birthtime", "unapproved attribute"),
        ("x = os.stat('x').st_mtime", "unapproved attribute"),
        ("x = os.getloadavg()", "unapproved module attribute"),
        ("x = sys.float_info", "unapproved module attribute"),
        ("x = sys; stamp = x.float_info", "indirect module access"),
        ("x = os.path.os.times()", "unapproved path module attribute"),
        (prefix + "json.loads('1.5')", "inexact JSON parser"),
        (prefix + "json.loads('1.5', parse_float=reject_float)", "inexact JSON parser"),
        (prefix + "json.loads('1.5', parse_float=int, parse_constant=reject_float)", "inexact JSON parser"),
        (prefix + "reader = json.loads", "indirect JSON reader"),
        (prefix + "json.load(io)", "unapproved attribute"),
        (prefix + "json.JSONDecoder()", "unapproved attribute"),
        (prefix + "decoder.raw_decode('1.5')", "unapproved attribute"),
        (prefix + "from json import loads", "unapproved imported name"),
        (prefix.replace("raise ValueError(token)", "return 0")
         + "json.loads('1.5', parse_float=reject_float, parse_constant=reject_float)",
         "ineffective JSON rejection"),
        (prefix + "reject_float = int\n"
         + "json.loads('1.5', parse_float=reject_float, parse_constant=reject_float)",
         "reassigned JSON rejection"),
        (prefix + "x = f'{1:.2f}'", "inexact format specification"),
        (prefix + "x = '%d' % 1", "string formatting operator"),
        (prefix + "def helper(reject_float):\n    return reject_float\n",
         "shadowed JSON rejection"),
        (prefix + "class reject_float:\n    pass\n", "shadowed JSON rejection"),
        (prefix.replace("def reject_float", "@staticmethod\ndef reject_float"),
         "decorated JSON rejection"),
    )
    positive = prefix + "json.loads('1', parse_float=reject_float, parse_constant=reject_float)"
    math_syntax("from fractions import Fraction\nx = Fraction(1, 2)")
    math_syntax(positive)
    total = sum(rejected(lambda: math_syntax(source), reason) for source, reason in controls)
    total += rejected(lambda: json.loads("1.5", parse_float=reject_float, parse_constant=reject_float),
                      "noninteger JSON token")
    return total


def manifest_controls(contents):
    raw = contents[MANIFEST]
    first, rest = raw.split(b"\n", 1)
    alternative = b"1" if first[:1] == b"0" else b"0"
    cases = (
        (raw.replace(b"\n", b"\r\n"), "manifest line endings"),
        (alternative + raw[1:], "manifest digest mismatch"),
        (b"invalid\n" + rest, "malformed manifest line"),
        (first + b"\n" + raw, "duplicate manifest name"),
        (rest, "wrong manifest inventory"),
        (raw[:-1], "manifest line endings"),
    )
    return sum(rejected(lambda: check_manifest(damaged, contents), reason) for damaged, reason in cases)


def inherited_mode():
    return (("-O",) if sys.flags.optimize else ()) + tuple(
        flag for warning in sys.warnoptions for flag in ("-W", warning))


def await_file(path):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        if path.exists():
            return
        time.sleep(0)
    raise ChildCrash("ready file did not appear")


def process_alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def process_gone(pid):
    deadline = time.monotonic() + 10
    while time.monotonic() < deadline:
        if not process_alive(pid):
            return True
        time.sleep(0)
    return False


def launch(script, args, mode, timeout=60, env=None, group=False, ready=None):
    command = [sys.executable, "-I", "-B", *mode, str(script), *args]
    child = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             env=env, start_new_session=group)
    try:
        if ready is not None:
            await_file(ready)
        stdout, stderr = child.communicate(timeout=timeout)
    except subprocess.TimeoutExpired as error:
        raise TimedOut("verification child exceeded its time limit") from error
    finally:
        if child.returncode is None:
            if group:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            else:
                try:
                    child.kill()
                except ProcessLookupError:
                    pass
            child.communicate()
        guard(child.returncode is not None, "timeout child was not reaped")
    if child.returncode == 13 and stderr.startswith(b"TIMEOUT "):
        raise TimedOut(stderr.decode("ascii").strip())
    return child.returncode, stdout, stderr


def require_exit(outcome, label, message=None):
    status, stdout, stderr = outcome
    guard(status == 12 and stdout == b"" and stderr.startswith(label)
          and (message is None or message in stderr), "guard control returned the wrong result")
    return 1


def snapshot(root):
    return {path.relative_to(root).as_posix(): (path.read_bytes() if path.is_file() else None)
            for path in root.rglob("*")}


def filesystem_controls(root, base):
    with tempfile.TemporaryDirectory(dir=base) as directory:
        outside = Path(directory)
        local = outside.joinpath("bundle")
        local.mkdir()
        for name in FILES:
            shutil.copyfile(root.joinpath(name), local.joinpath(name))
        alias = outside.joinpath("linked")
        os.symlink(local, alias, target_is_directory=True)
        original = snapshot(local)
        temp_controls = 0
        for key in ("TMPDIR", "TEMP", "TMP"):
            for target in (local.joinpath("uncreated", "nested"), alias):
                env = os.environ.copy()
                env[key] = str(target)
                for name in SOURCES[2:]:
                    args = ("--root", str(local), "--check") if name == SOURCES[-1] else ("--root", str(local))
                    temp_controls += require_exit(launch(local.joinpath(name), args, (), env=env),
                                                  b"GUARD-REJECT ", b"temporary path inside")
                after = snapshot(local)
                guard(after == original, "temporary guard created an entry or changed a file")

        path_controls = 0
        for name in SOURCES:
            command = ("--check",) if name == SOURCES[-1] else ()
            for path in (alias, alias.joinpath("..", local.name)):
                path_controls += require_exit(
                    launch(local.joinpath(name), ("--root", str(path), *command), ()), b"GUARD-REJECT ")
            path_controls += require_exit(
                launch(alias.joinpath(name), ("--root", str(local), *command), ()), b"GUARD-REJECT ")

        for filename in ("CERTIFICATES.json", "README.md"):
            real_file = outside.joinpath(filename)
            (local.joinpath(filename)).rename(real_file)
            os.symlink(real_file, local.joinpath(filename))
            for name in SOURCES:
                command = ("--check",) if name == SOURCES[-1] else ()
                path_controls += require_exit(
                    launch(local.joinpath(name), ("--root", str(local), *command), ()), b"GUARD-REJECT ")
            (local.joinpath(filename)).unlink()
            real_file.rename(local.joinpath(filename))

        sleeper = outside.joinpath("timeout_control.py")
        sleeper.write_text(
            "import signal\n"
            "import subprocess\n"
            "import sys\n"
            "child = subprocess.Popen([sys.executable, \"-I\", \"-B\", \"-c\",\n"
            "                         \"import signal; signal.pause()\"],\n"
            "                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
            "with open(sys.argv[1], \"w\") as handle:\n"
            "    handle.write(str(child.pid))\n"
            "signal.pause()\n", encoding="ascii")
        timeout_controls = 0
        for group in (False, True):
            pidfile = outside.joinpath("descendant.pid")
            if pidfile.exists():
                pidfile.unlink()
            try:
                launch(sleeper, (str(pidfile),), (), timeout=0, group=group, ready=pidfile)
            except TimedOut:
                timeout_controls += 1
            else:
                raise GuardReject("timeout control unexpectedly completed")
            descendant = int(pidfile.read_text(encoding="ascii"))
            if group:
                guard(process_gone(descendant), "timeout descendant survived the group kill")
                timeout_controls += 1
            else:
                guard(process_alive(descendant),
                      "timeout control cannot distinguish a group kill from a single kill")
                os.kill(descendant, signal.SIGKILL)
                guard(process_gone(descendant), "timeout descendant was not reaped")
                timeout_controls += 1
    return {"path_rejections": path_controls, "temp_rejections": temp_controls,
            "timeout_reaped": timeout_controls}


def successful(outcome):
    status, stdout, stderr = outcome
    if status == 10 and stderr.startswith(b"MATH-REJECT "):
        raise MathReject(stderr.decode("ascii").strip())
    if status == 11 and stderr.startswith(b"CERT-REJECT "):
        raise CertReject(stderr.decode("ascii").strip())
    if status == 12 and stderr.startswith(b"GUARD-REJECT "):
        raise GuardReject(stderr.decode("ascii").strip())
    if status == 14 and stderr.startswith(b"CONTROL-REJECT "):
        raise ControlReject(stderr.decode("ascii").strip())
    if status == 15 and stderr.startswith(b"CHILD-CRASH "):
        raise ChildCrash(stderr.decode("ascii").strip())
    if status == 16 and stderr.startswith(b"HARNESS-ERROR "):
        raise HarnessError(stderr.decode("ascii").strip())
    if status != 0 or stderr:
        raise ChildCrash(f"unexpected child result, exit {status}")
    return stdout


def measure(root, base):
    contents = {name: (root.joinpath(name)).read_bytes() for name in FILES}
    check_manifest(contents[MANIFEST], contents)
    fingerprints = check_hygiene(contents)
    scans = scanner_controls()
    manifests = manifest_controls(contents)
    paths = filesystem_controls(root, base)

    parity = []
    for mode in MODES:
        outputs = [successful(launch(root.joinpath(engine), ("--root", str(root)), mode)) for engine in ENGINES]
        guard(all(output == contents["CERTIFICATES.json"] for output in outputs), "engine parity")
        parity.append({"flags": ["-I", "-B", *mode], "engines": len(outputs),
                       "stdout_sha256": digest(outputs[0])})

    mutations = []
    for mode in ((), ("-O",)):
        outcome = successful(launch(root.joinpath(SOURCES[2]), ("--root", str(root)), mode,
                                    timeout=240))
        mutations.append(json.loads(outcome, parse_float=reject_float,
                                    parse_constant=reject_float))
    guard(mutations[0] == mutations[1], "mutation suite parity")
    faults = mutations[0]
    evidence = json.loads(contents["CERTIFICATES.json"], parse_float=reject_float,
                          parse_constant=reject_float)
    windows = evidence["zeckendorf"]
    return dump({
        "files": len(contents),
        "python_sources": fingerprints,
        "math": {"size_regions": len(windows["regions"]),
                 "prefix_cutoffs": sum(row[3] - row[2] + 1 for row in windows["maxima"]),
                 "smith_cases": sum(row[2] for row in evidence["smith"]),
                 "smith_within_capacity": sum(row[3] for row in evidence["smith"]),
                 "smith_above_capacity": sum(row[4] for row in evidence["smith"])},
        "parity": parity,
        "mutation_parity": {"flags": [["-I", "-B"], ["-I", "-B", "-O"]],
                            "runs": len(mutations), "matched": mutations[0] == mutations[1]},
        "controls": {"scanner_rejections": scans, "manifest_rejections": manifests, **paths, **faults},
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--check", action="store_true")
    choice.add_argument("--measure", action="store_true")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    options = parser.parse_args()
    try:
        root = inspect_root(options.root)
        base = select_temp_base(root)
        if options.worker:
            report = measure(root, base)
            if options.check:
                if report != (root.joinpath("BUNDLE_RECEIPT.json")).read_bytes():
                    raise CertReject("receipt differs from live measurements")
        else:
            mode = "--check" if options.check else "--measure"
            report = successful(launch(Path(__file__).absolute(), ("--root", str(root), mode, "--worker"),
                                       inherited_mode(), timeout=900, group=True))
        sys.stdout.buffer.write(report)
        return 0
    except MathReject as error:
        return report_error(10, "MATH-REJECT", error)
    except CertReject as error:
        return report_error(11, "CERT-REJECT", error)
    except GuardReject as error:
        return report_error(12, "GUARD-REJECT", error)
    except TimedOut as error:
        return report_error(13, "TIMEOUT", error)
    except ControlReject as error:
        return report_error(14, "CONTROL-REJECT", error)
    except ChildCrash as error:
        return report_error(15, "CHILD-CRASH", error)
    except (HarnessError, OSError) as error:
        return report_error(16, "HARNESS-ERROR", error)


def report_error(code, label, error):
    detail = str(error)
    print(detail if detail.startswith(label + " ") else f"{label} {detail}", file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())
