"""Check inventory, manifest, hygiene, engine parity and the sealed receipt.

Runs both exact engines in three interpreter modes, runs the mutation
suite in two modes, and compares the assembled receipt with
BUNDLE_RECEIPT.json under --check. All child processes run with -I -B;
nothing is written inside the root, so read-only copies verify identically.
"""

import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys

ENGINES = ("verify_shtuka_bridge.py", "independent_oracle.py")
SOURCES = ("verify_shtuka_bridge.py", "independent_oracle.py",
           "mutate_shtuka_bridge.py", "verify_bundle.py")
MANIFEST = "SHA256SUMS.txt"
PAYLOAD = ("README.md", "MANUSCRIPT.md", "verify_shtuka_bridge.py",
           "independent_oracle.py", "mutate_shtuka_bridge.py", "verify_bundle.py",
           "CERTIFICATES.json", "BUNDLE_RECEIPT.json")
FILES = PAYLOAD + (MANIFEST,)
MODES = ((), ("-O",), ("-W", "error"))
ALLOWED_IMPORTS = frozenset((
    "argparse", "ast", "concurrent.futures", "hashlib", "itertools", "json",
    "math", "os", "pathlib", "re", "shutil", "stat", "subprocess", "sys",
    "tempfile",
))
ALLOWED_FROM = {"pathlib": frozenset(("Path",)),
                "concurrent.futures": frozenset(("ThreadPoolExecutor",))}
BANNED_NAMES = frozenset((
    "eval", "exec", "float", "complex", "round", "getattr", "setattr",
    "delattr", "__import__", "vars", "globals", "locals", "open", "input",
    "compile", "hash", "id", "breakpoint", "memoryview",
))
ALLOWED_DUNDER = frozenset(("__file__", "__name__"))
HOST_PATH = re.compile(rb"(?:/ho" rb"me/|/Us" rb"ers/|[A-Za-z]:[\\/]Users[\\/])")
MANIFEST_LINE = re.compile(rb"([0-9a-f]{64})  ([A-Za-z_.]+)")


class GuardReject(RuntimeError):
    pass


class CertReject(RuntimeError):
    pass


class ControlReject(RuntimeError):
    pass


class ChildCrash(RuntimeError):
    pass


class HarnessError(RuntimeError):
    pass


class TimedOut(RuntimeError):
    pass


def guard(condition, message):
    if not condition:
        raise GuardReject(message)


def inspect_path(value, directory):
    path = Path(value)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    guard(stat.S_ISDIR(os.lstat(current).st_mode), "invalid anchor")
    for position, component in enumerate(path.parts[1:], 2):
        current = current.joinpath(component)
        mode = os.lstat(current).st_mode
        want_dir = position < len(path.parts) or directory
        guard(stat.S_ISDIR(mode) if want_dir else stat.S_ISREG(mode),
              "invalid path component")
    return path


def inspect_root(value):
    inspect_path(__file__, False)
    root = inspect_path(value, True)
    guard(set(os.listdir(root)) == set(FILES), "wrong file inventory")
    for name in FILES:
        inspect_path(root.joinpath(name), False)
    return root


def temporary_base(root):
    resolved = Path(os.path.realpath(root))
    candidates = [Path(os.path.realpath(os.environ[key]))
                  for key in ("TMPDIR", "TEMP", "TMP") if os.environ.get(key)]
    candidates.append(Path(os.path.realpath(Path(os.sep).joinpath("tmp"))))
    for candidate in candidates:
        guard(candidate != resolved and resolved not in candidate.parents,
              "temporary path inside root")
    return inspect_path(candidates[0], True)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def dump(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def reject_float(token):
    raise GuardReject("noninteger JSON token")


def parse_json(raw):
    return json.loads(raw.decode("utf-8", errors="strict"),
                      parse_float=reject_float, parse_constant=reject_float)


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


def scan_source(source):
    try:
        tree = ast.parse(source)
    except (SyntaxError, ValueError) as error:
        raise GuardReject("invalid source syntax") from error
    for node in ast.walk(tree):
        kind = type(node).__name__
        guard(kind != "Assert", "bare assert statement")
        if isinstance(node, ast.Constant):
            guard(type(node.value).__name__ not in ("float", "complex"),
                  "inexact literal")
        if isinstance(node, ast.BinOp):
            guard(type(node.op).__name__ != "Div", "inexact division")
            if type(node.op).__name__ == "Mod":
                guard(not (isinstance(node.left, ast.Constant)
                           and isinstance(node.left.value, str)),
                      "string formatting")
        if isinstance(node, ast.Name):
            guard(node.id not in BANNED_NAMES, "unapproved name")
        if isinstance(node, ast.Attribute):
            guard(not node.attr.startswith("__") or node.attr in ALLOWED_DUNDER,
                  "unapproved attribute")
        if isinstance(node, ast.Import):
            for alias in node.names:
                guard(alias.name in ALLOWED_IMPORTS and alias.asname is None,
                      "unapproved import")
        if isinstance(node, ast.ImportFrom):
            guard(node.level == 0 and node.module in ALLOWED_FROM
                  and all(alias.name in ALLOWED_FROM[node.module]
                          and alias.asname is None for alias in node.names),
                  "unapproved import")
        if isinstance(node, ast.FormattedValue):
            spec = node.format_spec
            guard(spec is None or (isinstance(spec, ast.JoinedStr)
                                   and not spec.values),
                  "inexact format specification")


def scanner_controls():
    controls = (
        ("x = 1.5", "inexact literal"),
        ("x = 1.0j", "inexact literal"),
        ("x = 1 / 2", "inexact division"),
        ("assert x", "bare assert statement"),
        ("x = eval('1')", "unapproved name"),
        ("x = open('f')", "unapproved name"),
        ("x = hash(1)", "unapproved name"),
        ("x = 'a' % 1", "string formatting"),
        ("import socket", "unapproved import"),
        ("from os import system", "unapproved import"),
        ("x = obj.__class__", "unapproved attribute"),
        ("x = f'{1:.2f}'", "inexact format specification"),
    )
    total = 0
    for source, reason in controls:
        try:
            scan_source(source)
        except GuardReject as error:
            guard(str(error) == reason, "wrong scanner rejection: " + str(error))
            total += 1
        else:
            raise GuardReject("scanner control escaped: " + reason)
    scan_source("import json\nx = json.loads('1')\n")
    return total


def manifest_controls(raw, contents):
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
    total = 0
    for damaged, reason in cases:
        try:
            check_manifest(damaged, contents)
        except GuardReject as error:
            guard(str(error) == reason, "wrong manifest rejection: " + str(error))
            total += 1
        else:
            raise GuardReject("manifest control escaped: " + reason)
    return total


def launch(script, args, mode, root, timeout=300):
    command = [sys.executable, "-I", "-B", *mode, str(script), *args]
    try:
        outcome = subprocess.run(command, cwd=root, capture_output=True,
                                 timeout=timeout, check=False)
    except subprocess.TimeoutExpired as error:
        raise TimedOut("child exceeded its time limit") from error
    return outcome.returncode, outcome.stdout, outcome.stderr


def successful(outcome, label):
    status, stdout, stderr = outcome
    if status != 0 or stderr != b"":
        raise ChildCrash(label + " returned exit " + str(status))
    return stdout


def measure(root, base):
    contents = {name: root.joinpath(name).read_bytes() for name in FILES}
    check_manifest(contents[MANIFEST], contents)
    for name, raw in contents.items():
        guard(raw.endswith(b"\n"), "missing terminator in " + name)
        guard(all(byte == 10 or 32 <= byte <= 126 for byte in raw),
              "non-ASCII byte in " + name)
        guard(not HOST_PATH.search(raw), "host path in " + name)
    fingerprints = {}
    for name in SOURCES:
        scan_source(contents[name].decode("ascii"))
        fingerprints[name] = digest(contents[name])
    scans = scanner_controls()
    manifests = manifest_controls(contents[MANIFEST], contents)

    certificate = contents["CERTIFICATES.json"]
    parity = []
    for mode in MODES:
        outputs = []
        for engine in ENGINES:
            outcome = launch(root.joinpath(engine), ("--root", str(root)), mode, root)
            outputs.append(successful(outcome, engine))
        guard(all(output == certificate for output in outputs), "engine parity")
        parity.append({"engines": len(outputs),
                       "flags": ["-I", "-B", *mode],
                       "stdout_sha256": digest(outputs[0])})

    mutations = []
    for mode in ((), ("-O",)):
        outcome = launch(root.joinpath("mutate_shtuka_bridge.py"),
                         ("--root", str(root)), mode, root, timeout=600)
        raw = successful(outcome, "mutate_shtuka_bridge.py")
        mutations.append(parse_json(raw))
    guard(mutations[0] == mutations[1], "mutation suite parity")
    faults = mutations[0]
    guard(faults.get("crash_as_kill") == 0, "crash classified as kill")
    guard(faults.get("passed") is True, "mutation suite failed")

    evidence = parse_json(certificate)
    math = {
        "leg_sequences": len(evidence["legs"]) - 1,
        "flag_instances": len(evidence["flags"]),
        "frobenius_elements": len(evidence["frobenius"]),
        "formula_inputs": {
            "dim2": evidence["formulas"]["dim2"]["quad"][0],
            "dim4": evidence["formulas"]["dim4"][1],
            "crt": evidence["formulas"]["crt"][0],
        },
        "schedule_rows": len(evidence["schedule"]["rows"]),
        "tensor_powers": len(evidence["tensor"]["counts"]),
    }
    return dump({
        "controls": {
            "manifest_rejections": manifests,
            "mutation": faults,
            "scanner_rejections": scans,
        },
        "files": len(contents),
        "math": math,
        "mutation_parity": {
            "flags": [["-I", "-B"], ["-I", "-B", "-O"]],
            "matched": mutations[0] == mutations[1],
            "runs": len(mutations),
        },
        "parity": parity,
        "python_sources": fingerprints,
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--check", action="store_true")
    choice.add_argument("--measure", action="store_true")
    options = parser.parse_args()
    try:
        root = inspect_root(options.root)
        base = temporary_base(root)
        report = measure(root, base)
        if options.check:
            sealed = root.joinpath("BUNDLE_RECEIPT.json").read_bytes()
            if report != sealed:
                raise CertReject("receipt differs from live measurements")
        sys.stdout.buffer.write(report)
        return 0
    except CertReject as error:
        print("CERT-REJECT " + str(error), file=sys.stderr)
        return 11
    except GuardReject as error:
        print("GUARD-REJECT " + str(error), file=sys.stderr)
        return 12
    except TimedOut as error:
        print("TIMEOUT " + str(error), file=sys.stderr)
        return 13
    except ControlReject as error:
        print("CONTROL-REJECT " + str(error), file=sys.stderr)
        return 14
    except ChildCrash as error:
        print("CHILD-CRASH " + str(error), file=sys.stderr)
        return 15
    except (HarnessError, OSError) as error:
        print("HARNESS-ERROR " + str(error), file=sys.stderr)
        return 16


if __name__ == "__main__":
    sys.exit(main())
