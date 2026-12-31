#!/usr/bin/env python3
"""Check or seal the complete group-core study."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from math import prod
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns, sleep
import unicodedata

ENGINES = ("verify_butson_nonabelian.py", "independent_oracle.py")
MUTATOR = "mutate_butson_nonabelian.py"
ENTRYPOINT = "verify_bundle.py"
CERTIFICATE = "CERTIFICATES.json"
RECEIPT = "BUNDLE_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
COVERED = tuple(sorted((*ENGINES, MUTATOR, ENTRYPOINT, CERTIFICATE, RECEIPT, "README.md", "MANUSCRIPT.md")))
FILES = tuple(sorted((*COVERED, MANIFEST)))
CHILD_TIMEOUT = 900
OUTER_TIMEOUT = 1800


class Rejection(Exception):
    def __init__(self, code, reason):
        self.code = code
        self.args = (reason,)


class RuleError(Exception):
    pass


def check(condition, reason, code=12):
    if not condition:
        raise Rejection(code, reason)


def reject_float(token):
    raise ValueError("non-integer JSON number")


def render(value):
    return (json.dumps(value, ensure_ascii=True, indent=2, sort_keys=True) + "\n").encode("utf-8")


def parse_record(raw):
    try:
        doc = json.loads(raw.decode("utf-8"), parse_float=reject_float, parse_constant=reject_float)
    except (ValueError, UnicodeError) as error:
        raise Rejection(11, "invalid JSON record") from error
    check(raw == render(doc), "noncanonical JSON record", 11)
    return doc


def inspect_path(name, mode_expected, allow_missing=False):
    path = Path(name).absolute()
    try:
        for node in reversed((path, *path.parents)):
            try:
                mode = os.lstat(node).st_mode
            except FileNotFoundError:
                if node == path and allow_missing:
                    break
                raise
            check((mode_expected if node == path else stat.S_ISDIR)(mode), "unsafe path component")
    except OSError as error:
        raise Rejection(12, "cannot inspect path component") from error
    # This normalization happens only after the original components were checked.
    components = []
    for part in path.parts[1:]:
        if part == "..":
            if components:
                components.pop()
        else:
            components.append(part)
    return Path(path.anchor, *components)


def bundle_paths(argument, sealing):
    root = inspect_path(argument, stat.S_ISDIR)
    inspect_path(__file__, stat.S_ISREG)
    present = {p.name for p in root.iterdir()}
    needed = set(FILES) - ({MANIFEST, RECEIPT} if sealing else set())
    check(needed <= present <= set(FILES), "unexpected bundle entries")
    for name in FILES:
        inspect_path(root.joinpath(name), stat.S_ISREG, allow_missing=name not in needed)
    return root


def scratch_parent(root, environment):
    requested = [environment[key] for key in ("TMPDIR", "TEMP", "TMP") if environment.get(key)]
    parents = [inspect_path(path, stat.S_ISDIR) for path in (requested or ["/tmp"])]
    check(all(path != root and root not in path.parents for path in parents),
          "temporary directory lies inside bundle")
    return parents[0]


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def manifest_bytes(records):
    return "".join(f"{digest(records[name])}  {name}\n" for name in COVERED).encode("ascii")


def inspect_manifest(raw, records):
    check(b"\r" not in raw and raw.endswith(b"\n"), "manifest requires LF line endings")
    lines = raw[:-1].split(b"\n")
    check(len(lines) == len(COVERED), "manifest line count")
    for line, name in zip(lines, COVERED):
        match = re.fullmatch(rb"([0-9a-f]{64})  ([A-Za-z0-9_.]+)", line)
        check(match is not None and match[2] == name.encode("ascii"), "malformed manifest line")
        check(match[1].decode("ascii") == digest(records[name]), "manifest digest mismatch")


def hygiene(raw):
    try:
        source = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise Rejection(12, "bundle text is not UTF-8") from error
    check(not any(unicodedata.category(c) in ("Cc", "Cf") and c not in "\t\n" for c in source),
          "control character in bundle text")
    check(re.search(r"(?:/(?:home|Users)/[^/\s]+/|/" + r"root/|[A-Za-z]:[\\/](?:Users|Documents and Settings)[\\/])",
                    source) is None, "host user directory in bundle text")
    return source


MODULES = {
    "argparse": {"ArgumentParser", "SUPPRESS"},
    "ast": {"AsyncFunctionDef", "Assign", "Attribute", "BinOp", "Call", "ClassDef", "Constant",
            "ExceptHandler", "FormattedValue", "FunctionDef", "Import", "ImportFrom",
            "MatchAs", "MatchMapping", "MatchStar", "Mod", "Name", "Raise", "Store", "arg",
            "iter_child_nodes", "parse", "walk"},
    "hashlib": {"sha256"},
    "json": {"JSONDecodeError", "dumps", "loads"},
    "os": {"environ", "killpg", "lstat"},
    "re": {"fullmatch", "search"},
    "signal": {"SIGKILL"},
    "stat": {"S_ISDIR", "S_ISREG", "S_ISLNK"},
    "subprocess": {"PIPE", "Popen", "TimeoutExpired"},
    "sys": {"executable", "exit", "flags", "stdin", "stdout", "stderr", "warnoptions"},
    "unicodedata": {"category"},
}
FROM = {
    "collections": {"Counter", "defaultdict"},
    "concurrent.futures": {"ThreadPoolExecutor"},
    "copy": {"deepcopy"},
    "fractions": {"Fraction"},
    "itertools": {"combinations_with_replacement", "permutations", "product"},
    "math": {"factorial", "prod"},
    "pathlib": {"Path"},
    "tempfile": {"TemporaryDirectory"},
    "time": {"perf_counter_ns", "sleep"},
}
FORBIDDEN = {
    "__import__", "breakpoint", "compile", "complex", "Decimal", "delattr", "eval", "exec",
    "float", "format", "fromhex", "getattr", "globals", "hasattr", "help", "locals",
    "memoryview", "pow", "round", "setattr", "truediv", "vars",
    "st_atime", "st_mtime", "st_ctime", "st_birthtime", "timestamp", "total_seconds",
}


def contains_string(node):
    return any(isinstance(inner, ast.Constant) and isinstance(inner.value, (str, bytes))
               for inner in ast.walk(node))


def ordinary_identifier(name):
    return name not in FORBIDDEN and (not name.startswith("__") or
                                      name in {"__name__", "__file__", "__doc__"})


def json_loader(node, parent):
    if node.attr != "loads":
        return
    if not (isinstance(parent, ast.Call) and parent.func is node and len(parent.args) == 1):
        raise RuleError("JSON loader must be called directly")
    keywords = {k.arg: k.value for k in parent.keywords}
    if (len(parent.keywords) != 2 or set(keywords) != {"parse_float", "parse_constant"} or
            any(not isinstance(v, ast.Name) or v.id != "reject_float" for v in keywords.values())):
        raise RuleError("JSON loader must reject non-integer numbers")


def scan(source):
    try:
        tree = ast.parse(source)
    except SyntaxError as error:
        raise RuleError("invalid source") from error
    parents = {child: node for node in ast.walk(tree)
               for child in ast.iter_child_nodes(node)}
    loaders = [node for node in ast.walk(tree)
               if isinstance(node, ast.Attribute) and node.attr == "loads"]
    hooks = [node for node in ast.walk(tree)
             if isinstance(node, ast.FunctionDef) and node.name == "reject_float"]
    if loaders and hooks:
        if (len(hooks) != 1 or hooks[0] not in tree.body or hooks[0].decorator_list or
                len(hooks[0].body) != 1 or not isinstance(hooks[0].body[0], ast.Raise)):
            raise RuleError("JSON rejection hook must raise unconditionally")
    string_names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and contains_string(node.value):
            for target in node.targets:
                if isinstance(target, ast.Name):
                    string_names.add(target.id)
    for node in ast.walk(tree):
        parent = parents.get(node)
        if type(node).__name__ in {"Pow", "Div", "Assert"}:
            raise RuleError("disallowed operator or assertion")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
            raise RuleError("inexact numeric literal")
        if isinstance(node, ast.FormattedValue) and node.format_spec is not None:
            raise RuleError("numeric format conversion")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
            if contains_string(node.left) or (isinstance(node.left, ast.Name)
                                             and node.left.id in string_names):
                raise RuleError("string format conversion")
        if isinstance(node, ast.Import):
            if any(alias.name not in MODULES or alias.asname for alias in node.names):
                raise RuleError("module import outside the allowlist")
        if isinstance(node, ast.ImportFrom):
            permitted = FROM.get(node.module, ())
            if node.level or any(a.name not in permitted or a.asname for a in node.names):
                raise RuleError("symbol import outside the allowlist")
        binding = None
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            binding = node.id
        elif isinstance(node, ast.arg):
            binding = node.arg
        elif isinstance(node, (ast.AsyncFunctionDef, ast.ClassDef, ast.ExceptHandler, ast.MatchAs, ast.MatchStar)):
            binding = node.name
        elif isinstance(node, ast.MatchMapping):
            binding = node.rest
        if binding == "reject_float":
            raise RuleError("JSON rejection hook cannot be rebound")
        if isinstance(node, ast.FunctionDef) and node.name != "__init__" and not ordinary_identifier(node.name):
            raise RuleError("disallowed definition")
        if isinstance(node, ast.arg) and not ordinary_identifier(node.arg):
            raise RuleError("disallowed parameter")
        if isinstance(node, ast.Name):
            if not ordinary_identifier(node.id):
                raise RuleError("disallowed name")
            if node.id in MODULES and not (isinstance(parent, ast.Attribute) and parent.value is node):
                raise RuleError("indirect module access")
        if isinstance(node, ast.Attribute):
            if not ordinary_identifier(node.attr) or node.attr in {"load", "load_module", "format_map"}:
                raise RuleError("disallowed attribute")
            if isinstance(node.value, ast.Name) and node.value.id in MODULES:
                if node.attr not in MODULES[node.value.id]:
                    raise RuleError("module attribute outside the allowlist")
                if node.value.id == "json":
                    json_loader(node, parent)
            elif node.attr == "loads":
                raise RuleError("indirect JSON loader")
    if loaders and not hooks:
        raise RuleError("JSON rejection hook missing")


def rejected(function, argument, failure, message=None):
    try:
        function(argument)
    except failure as error:
        check(message is None or str(error) == message, "negative control failed for the wrong reason")
        return
    raise Rejection(12, "negative control unexpectedly accepted")


def scanner_controls():
    examples = (
        ("x = 2 ** 8", "disallowed operator or assertion"),
        ("x **= 2", "disallowed operator or assertion"),
        ("x = 3 / 2", "disallowed operator or assertion"),
        ("x /= 2", "disallowed operator or assertion"),
        ("assert ready", "disallowed operator or assertion"),
        ("x = 1.25", "inexact numeric literal"),
        ("x = 1j", "inexact numeric literal"),
        ('x = f"{n:f}"', "numeric format conversion"),
        ('x = "%f" % n', "string format conversion"),
        ('x = ("%" + "f") % n', "string format conversion"),
        ('fmt = "%f"\nx = fmt % n', "string format conversion"),
        ('x = "{v:f}".format_map(d)', "disallowed attribute"),
        ("import fractions", "module import outside the allowlist"),
        ("from fractions import Fraction as F", "symbol import outside the allowlist"),
        ("from builtins import float as F", "symbol import outside the allowlist"),
        ("from operator import truediv", "symbol import outside the allowlist"),
        ("from os import path", "symbol import outside the allowlist"),
        ("import os.path as p", "module import outside the allowlist"),
        ("import json as j", "module import outside the allowlist"),
        ("import struct", "module import outside the allowlist"),
        ("import math", "module import outside the allowlist"),
        ("import os\nx = os.path.getmtime(p)", "module attribute outside the allowlist"),
        ("import os\nx = os.lstat(p).st_mtime", "disallowed attribute"),
        ("import sys\nx = sys.modules['builtins']", "module attribute outside the allowlist"),
        ("import os\nother = os", "indirect module access"),
        ("import ast\nx = ast.literal_eval(s)", "module attribute outside the allowlist"),
        ("import json\nx = json.load(file)", "disallowed attribute"),
        ("import json\nx = json.decoder.JSONDecoder()", "module attribute outside the allowlist"),
        ("from json import loads", "symbol import outside the allowlist"),
        ("import json\nx = json.loads(s)", "JSON loader must reject non-integer numbers"),
        ("import json\nx = json.loads(s, parse_float=reject_float)", "JSON loader must reject non-integer numbers"),
        ("import json\nx = json.loads(s, parse_float=int, parse_constant=reject_float)",
         "JSON loader must reject non-integer numbers"),
        ("import json\nx = json.loads(s, parse_float=reject_float, parse_constant=int)",
         "JSON loader must reject non-integer numbers"),
        ("import json\nx = json.loads(s, **options)", "JSON loader must reject non-integer numbers"),
        ("import json\nx = json.loads(s, parse_int=int, parse_float=reject_float, parse_constant=reject_float)",
         "JSON loader must reject non-integer numbers"),
        ("import json\nloader = json.loads", "JSON loader must be called directly"),
        ("x = decoder.loads(s)", "indirect JSON loader"),
        ("import json\nx = json.loads(s, parse_float=reject_float, parse_constant=reject_float)",
         "JSON rejection hook missing"),
        ("reject_float = int", "JSON rejection hook cannot be rebound"),
        ("def g(reject_float): pass", "JSON rejection hook cannot be rebound"),
        ("async def reject_float(x): return x", "JSON rejection hook cannot be rebound"),
        ("class reject_float(str): pass", "JSON rejection hook cannot be rebound"),
        ("try: test()\nexcept ValueError as reject_float: pass", "JSON rejection hook cannot be rebound"),
        ("match x:\n case reject_float: pass", "JSON rejection hook cannot be rebound"),
        ("match x:\n case [*reject_float]: pass", "JSON rejection hook cannot be rebound"),
        ("match x:\n case {**reject_float}: pass", "JSON rejection hook cannot be rebound"),
        ("import json\ndef reject_float(x): return x\nx = json.loads(s, parse_float=reject_float, parse_constant=reject_float)",
         "JSON rejection hook must raise unconditionally"),
        ("x = value.__truediv__(two)", "disallowed attribute"),
        ("def pow(x): return x", "disallowed definition"),
        ("def f(float): pass", "disallowed parameter"),
        ("x = 1 +", "invalid source"),
    )
    count = 0
    for source, message in examples:
        rejected(scan, source, RuleError, message)
        count += 1
    for name in sorted(FORBIDDEN):
        rejected(scan, f"x = {name}(v)", RuleError, "disallowed name")
        rejected(scan, f"x = v.{name}", RuleError, "disallowed attribute")
        count += 2
    scan("from fractions import Fraction\nimport json\ndef reject_float(x): raise ValueError(x)\n"
         "x = json.loads(raw, parse_float=reject_float, parse_constant=reject_float)")
    return count


def format_controls(records):
    good = manifest_bytes(records)
    inspect_manifest(good, records)
    adjusted = b"1" if good.startswith(b"0") else b"0"
    tests = (
        (good.replace(b"\n", b"\r\n"), "manifest requires LF line endings"),
        (adjusted + good[1:], "manifest digest mismatch"),
        (b"!" + good[1:], "malformed manifest line"),
        (good[:-1], "manifest requires LF line endings"),
        (good + good.splitlines(keepends=True)[0], "manifest line count"),
    )
    for raw, reason in tests:
        rejected(lambda value: inspect_manifest(value, records), raw, Rejection, reason)
    bad_json = (b'{"a": 1.5}\n', b'{"a": NaN}\n', b'{"a": Infinity}\n',
                b'{"a": -Infinity}\n', b'\xef\xbb\xbf{}\n')
    for raw in bad_json:
        rejected(parse_record, raw, Rejection, "invalid JSON record")
    bad_chars = (b"a\0b", b"a\x1fb", b"a\x7fb")
    for raw in bad_chars:
        rejected(hygiene, raw, Rejection, "control character in bundle text")
    host_paths = ("/" + "home/", "/Users/", "/" + "root/")
    for prefix in host_paths:
        rejected(hygiene, (prefix + "local/private").encode(), Rejection, "host user directory in bundle text")
    return {"manifest": len(tests), "json": len(bad_json), "hygiene": len(bad_chars) + len(host_paths)}


def child(script, root, *args, opt=False, environment=None, data=b"", outer=False,
          timeout=CHILD_TIMEOUT):
    command = [sys.executable, "-I", "-B"]
    if opt:
        command.append("-O")
    if "error" in sys.warnoptions:
        command.extend(("-W", "error"))
    command.extend((str(script), "--root", str(root), *args))
    env = dict(os.environ if environment is None else environment, PYTHONDONTWRITEBYTECODE="1")
    start = perf_counter_ns()
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, env=env, start_new_session=True) as task:
        try:
            out, err = task.communicate(data, timeout=OUTER_TIMEOUT if outer else timeout)
        except subprocess.TimeoutExpired as error:
            os.killpg(task.pid, signal.SIGKILL)
            task.communicate()
            raise Rejection(13, "replay exceeded its time limit") from error
        return task.returncode, out, err, perf_counter_ns() - start


LABELS = {10: b"MATH-REJECT", 11: b"CERT-REJECT", 12: b"GUARD-REJECT", 13: b"TIMEOUT"}


def child_output(run):
    code, out, err, _ = run
    if code in LABELS and out.startswith(LABELS[code] + b" ") and not err:
        raise Rejection(code, out.rstrip().decode("utf-8"))
    if code or err:
        raise RuntimeError(f"child returned {code}, stderr {err!r}")
    return out


def guard_controls(scratch, records):
    fixture = scratch.joinpath("fixture")
    fixture.mkdir()
    for name in FILES:
        (fixture.joinpath(name)).write_bytes(records.get(name, b""))
    environment = dict(os.environ)
    for key in ("TMPDIR", "TEMP", "TMP"):
        environment.pop(key, None)
    contained = fixture.joinpath("inner")
    contained.mkdir()
    original = tuple(sorted(p.relative_to(fixture) for p in fixture.rglob("*")))
    controls = 0
    lexical = str(scratch.joinpath("fixture", "..", "fixture", "inner"))
    for key in ("TMPDIR", "TEMP", "TMP"):
        env = dict(environment, **{key: lexical})
        rc, out, err, _ = child(fixture.joinpath(ENTRYPOINT), fixture, "--check", environment=env)
        check(rc == 12 and out == b"GUARD-REJECT temporary directory lies inside bundle\n"
              and not err, "temporary containment control")
        check(tuple(sorted(p.relative_to(fixture) for p in fixture.rglob("*"))) == original
              and all((fixture.joinpath(name)).read_bytes() == records.get(name, b"") for name in FILES),
              "temporary control changed bundle entries")
        controls += 1
    contained.rmdir()
    link = scratch.joinpath("linked")
    link.symlink_to(fixture, target_is_directory=True)
    ancestor = scratch.joinpath("ancestor")
    ancestor.symlink_to(scratch, target_is_directory=True)
    certificate_link = fixture.joinpath(CERTIFICATE)
    elsewhere = scratch.joinpath(CERTIFICATE)
    for script in (*ENGINES, MUTATOR, ENTRYPOINT):
        args = ("--check",) if script == ENTRYPOINT else ()
        for root in (link, ancestor.joinpath("fixture"), ancestor.joinpath("..", scratch.name, "fixture")):
            rc, out, err, _ = child(fixture.joinpath(script), root, *args)
            check(rc == 12 and out.startswith(b"GUARD-REJECT ") and not err, "symlink path control")
            controls += 1
        certificate_link.rename(elsewhere)
        certificate_link.symlink_to(elsewhere)
        rc, out, err, _ = child(fixture.joinpath(script), fixture, *args)
        check(rc == 12 and out.startswith(b"GUARD-REJECT ") and not err, "symlink member control")
        certificate_link.unlink()
        elsewhere.rename(certificate_link)
        controls += 1
        script_link = scratch.joinpath(script)
        script_link.symlink_to(fixture.joinpath(script))
        rc, out, err, _ = child(script_link, fixture, *args)
        check(rc == 12 and out.startswith(b"GUARD-REJECT ") and not err, "symlink entrypoint control")
        controls += 1
    return controls


def timeout_control(scratch, root):
    marker = scratch.joinpath("timeout_marker")
    grandchild = ("import time; time.sleep(2); open(" + repr(str(marker)) + ", 'w').write('x')")
    script = scratch.joinpath("timeout_probe.py")
    script.write_text("import subprocess, sys, time\n"
                      "subprocess.Popen([sys.executable, '-c', " + repr(grandchild) + "])\n"
                      "time.sleep(30)\n", encoding="utf-8")
    try:
        child(script, root, timeout=1)
    except Rejection as error:
        check(error.code == 13, "timeout control failed for the wrong reason")
        sleep(2)
        check(not marker.exists(), "timeout left an orphaned grandchild")
        return int(error.code == 13)
    raise Rejection(12, "timeout control did not stop its child")


def replay_engines(root):
    variants = [(engine, opt) for engine in ENGINES for opt in (False, True)]
    with ThreadPoolExecutor(max_workers=len(variants)) as workers:
        jobs = [workers.submit(child, root.joinpath(name), root, "--emit", opt=opt) for name, opt in variants]
        runs = [job.result() for job in jobs]
    certificates = [child_output(run) for run in runs]
    exact = (root.joinpath(CERTIFICATE)).read_bytes()
    check(all(raw == exact for raw in certificates), "engine or optimization parity", 11)
    return certificates, {name: {"standard_ns": regular[3], "optimized_ns": optimized[3]}
                          for name, regular, optimized in zip(ENGINES, runs[::2], runs[1::2])}


def replay_mutations(root, certificates):
    data = certificates[0] + b"\0" + certificates[2]
    modes = (False, True)
    with ThreadPoolExecutor(max_workers=len(modes)) as workers:
        jobs = [workers.submit(child, root.joinpath(MUTATOR), root, "--replayed", opt=opt, data=data) for opt in modes]
        runs = [job.result() for job in jobs]
    outputs = [child_output(run) for run in runs]
    check(outputs[0] == outputs[1], "mutation optimization parity", 10)
    return parse_record(outputs[0]), {"standard_ns": runs[0][3], "optimized_ns": runs[1][3]}


def observations(cert, mutations, controls, records):
    cases = []
    by_order = {}
    for case in cert["cases"]:
        cases.append({"order": case["order"], "moduli": case["moduli"],
                      "ordered_halves": case["ordered_halves"], "normalized_halves": case["normalized_halves"],
                      "automorphisms": len(case["actions"]), "candidate_pairs": case["candidate_pairs"],
                      "hits": len(case["hits"])})
    for shape, _, _, idx in cert["coverage"]:
        by_order.setdefault(str(2 * prod(shape)), set()).add(idx)
    return {"cases": cases, "extension_triples": len(cert["coverage"]),
            "groups_by_order": {n: len(classes) for n, classes in by_order.items()},
            "witness_entries": sum(map(len, cert["witness"])), "controls": controls,
            "engines": mutations, "manifest_entries": len(records.keys() & set(COVERED) | {RECEIPT}),
            "certificate_sha256": digest(records[CERTIFICATE])}


def validate_receipt(raw, observed):
    receipt = parse_record(raw)
    check(isinstance(receipt, dict) and set(receipt) == {"observed", "elapsed_ns", "engine_ns", "mutation_ns"},
          "receipt fields", 11)
    check(render(receipt["observed"]) == render(observed), "receipt observation mismatch", 11)
    check(type(receipt["elapsed_ns"]) is int and receipt["elapsed_ns"] > 0, "receipt total time", 11)
    timings = receipt["engine_ns"]
    check(isinstance(timings, dict) and set(timings) == set(ENGINES), "receipt engine timing fields", 11)
    for timing in (*timings.values(), receipt["mutation_ns"]):
        check(isinstance(timing, dict) and set(timing) == {"standard_ns", "optimized_ns"}
              and all(type(t) is int and 0 < t <= receipt["elapsed_ns"] for t in timing.values()),
              "receipt stage times", 11)


def write_seal(root, receipt, manifest, original):
    updates = ((RECEIPT, receipt), (MANIFEST, manifest))
    for name, _ in updates:
        inspect_path(root.joinpath(name), stat.S_ISREG, allow_missing=True)
    written = []
    try:
        for name, raw in updates:
            written.append(name)
            root.joinpath(name).write_bytes(raw)
    except OSError:
        for name in reversed(written):
            target = root.joinpath(name)
            if name in original:
                if target.read_bytes() != original[name]:
                    target.write_bytes(original[name])
            else:
                target.unlink(missing_ok=True)
        raise


def work(root, scratch_base, sealing):
    start = perf_counter_ns()
    records = {name: (root.joinpath(name)).read_bytes() for name in FILES if (root.joinpath(name)).is_file()}
    if not sealing:
        inspect_manifest(records[MANIFEST], records)
    count = 0
    for name, raw in records.items():
        if sealing and name in (RECEIPT, MANIFEST):
            continue
        source = hygiene(raw)
        if name.endswith(".py"):
            try:
                scan(source)
            except RuleError as error:
                raise Rejection(12, f"{name}: {error}") from error
            count += 1
    cert = parse_record(records[CERTIFICATE])
    with TemporaryDirectory(prefix="group-core-check-", dir=scratch_base) as location:
        scratch = Path(location)
        audit_root = root
        if sealing:
            audit_root = scratch.joinpath("unsealed")
            audit_root.mkdir()
            for name in FILES:
                (audit_root.joinpath(name)).write_bytes(records.get(name, b""))
        controls = format_controls({name: records.get(name, b"") for name in COVERED})
        controls["ast_negative"] = scanner_controls()
        controls["source_files"] = count
        controls["path_negative"] = guard_controls(scratch, records)
        controls["timeout_negative"] = timeout_control(scratch, root)
        certificates, engine_ns = replay_engines(audit_root)
        mutations, mutation_ns = replay_mutations(audit_root, certificates)
    observed = observations(cert, mutations, controls, records)
    if sealing:
        receipt = render(dict(observed=observed, elapsed_ns=perf_counter_ns() - start,
                              engine_ns=engine_ns, mutation_ns=mutation_ns))
        validate_receipt(receipt, observed)
        sealed = dict(records, **{RECEIPT: receipt})
        manifest = manifest_bytes(sealed)
        inspect_manifest(manifest, sealed)
        write_seal(root, receipt, manifest, records)
    else:
        validate_receipt(records[RECEIPT], observed)
    print(f"PASS cases={len(observed['cases'])} groups={observed['groups_by_order']} "
          f"triples={observed['extension_triples']} witness_entries={observed['witness_entries']}")
    print(f"PASS math_mutations={sum(row['math_kills'] for row in mutations)} "
          f"certificate_tampers={sum(row['certificate_kills'] for row in mutations)} "
          f"crash_controls={sum(len(row['crashes']) for row in mutations)} "
          f"crash_as_kill={sum(row['crash_as_kill'] for row in mutations)}")
    print(f"PASS manifest_entries={observed['manifest_entries']} controls={controls} "
          f"certificate_sha256={observed['certificate_sha256']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--seal", action="store_true")
    parser.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    try:
        root = inspect_path(args.root, stat.S_ISDIR)
        temp = scratch_parent(root, os.environ)
        root = bundle_paths(root, args.seal)
        if args.worker:
            work(root, temp, args.seal)
        else:
            result = child(inspect_path(__file__, stat.S_ISREG), root,
                           "--seal" if args.seal else "--check", "--worker",
                           outer=True, opt=bool(sys.flags.optimize))
            code, out, err, _ = result
            sys.stdout.buffer.write(out)
            sys.stderr.buffer.write(err)
            return code
        return 0
    except Rejection as error:
        label = LABELS[error.code].decode()
        message = str(error)
        print(message if message.startswith(label + " ") else f"{label} {message}")
        return error.code
    except (OSError, RuntimeError) as error:
        print("CRASH", type(error).__name__, str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
