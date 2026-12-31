#!/usr/bin/env python3
"""Measure mathematical detections, seal refusals and exception controls."""

import argparse
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

CERT = "hg_r4_certificates.json"
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
PRODUCTS = (CERT, RECEIPT, MANIFEST)
PYTHON = ("-I", "-B")
TRACEBACK = "Traceback (most recent call last):"

# Every replacement changes a defining expression evaluated by the verifier.
# A generator result is tested by the checker. Checker mutants see the seal.
LOGIC = [
    ("1", "verify_hg_r4.py", "triangle_coefficient = 12", "triangle_coefficient = 6"),
    ("1", "verify_hg_r4.py", "acc = acc + k * coeffs[k]", "acc = acc + (k + 1) * coeffs[k]"),
    ("1", "verify_hg_r4.py", "total = total - term", "total = total + term"),
    ("2", "verify_hg_r4.py", "comb(i + j + 2, i + 1)", "comb(i + j + 2, i)"),
    ("2", "verify_hg_r4.py", "entry(a) * entry(b) - entry(c) * entry(d)",
     "entry(a) * entry(b) + entry(c) * entry(d)"),
    ("2", "independent_checks.py", "p = a4 - Q(a2 ** 2, 3)", "p = a4 + Q(a2 ** 2, 3)"),
    ("2", "independent_checks.py", "a * b - c * d, u * b", "a * b + c * d, u * b"),
    ("3", "verify_hg_r4.py", "return Fraction(dot(change_point(oct_mul(oct_mul(x, y), z)",
     "return -Fraction(dot(change_point(oct_mul(oct_mul(x, y), z)"),
    ("3", "verify_hg_r4.py", "6 * a * b, 3 * b * b", "3 * a * b, 3 * b * b"),
    ("3", "independent_checks.py", "diagonal + 2 * triple", "diagonal - 2 * triple"),
    ("3", "independent_checks.py", "2 * len(weights)", "2 * len(weights) + 2"),
]


def canon(value):
    return json.dumps(value, indent=2, sort_keys=True) + "\n"


def reject_constant(token):
    raise ValueError("inexact JSON number " + token)


def loads(data):
    return json.loads(data, parse_float=reject_constant, parse_constant=reject_constant)


def load(path):
    return loads(path.read_bytes())


def dump(path, value):
    path.write_text(canon(value), encoding="ascii")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def execute(root, name, *args, cwd=None, env=None):
    before = snapshot(root)
    process = subprocess.run([sys.executable, *PYTHON, str(root.joinpath(name)), *map(str, args)],
                             cwd=cwd or root, text=True, capture_output=True, encoding="utf-8",
                             errors="replace", timeout=300, env=env)
    if before != snapshot(root):
        raise ValueError("probe changed bundle state")
    return process


def parse_refusal(process):
    """Return (stage, crash). Unexpected errors always set the crash flag."""
    combined = process.stdout + process.stderr
    if TRACEBACK in combined or process.stderr or process.returncode not in (0, 1):
        return None, True
    if process.returncode == 0:
        return None, False
    prefix = "R4 REFUSE "
    if process.stdout.startswith(prefix):
        try:
            value = loads(process.stdout[len(prefix):])
            if (type(value) is dict and set(value) == {"stage", "detail", "crash"}
                    and type(value["stage"]) is str and type(value["detail"]) is str
                    and type(value["crash"]) is bool):
                return value["stage"], value["crash"]
        except ValueError:
            return None, True
    prefix = "MATH REFUSE "
    if process.stdout.startswith(prefix):
        try:
            if type(loads(process.stdout[len(prefix):])) is str:
                return "math", False
        except ValueError:
            return None, True
    return None, True


def replacement(path, old, new):
    data = path.read_text(encoding="ascii")
    if data.count(old) != 1:
        raise ValueError("mutation needs exactly one source anchor in " + path.name + ": " + old)
    path.write_text(data.replace(old, new, 1), encoding="ascii")


def rehash(root, receipt):
    """Move a probe past digest checks so a semantic layer must detect it."""
    names = [line.split()[1] for line in (root.joinpath(MANIFEST)).read_text(encoding="ascii").splitlines()]
    if receipt:
        value = load(root.joinpath(RECEIPT))
        value["files"] = {name: sha(root.joinpath(name)) for name in names if name != RECEIPT}
        dump(root.joinpath(RECEIPT), value)
    (root.joinpath(MANIFEST)).write_text("".join(sha(root.joinpath(name)) + "  " + name + "\n" for name in names),
                                 encoding="ascii")


def snapshot(root):
    directory = root.stat()
    result = {".": (directory.st_mode, directory.st_mtime_ns, directory.st_size, "")}
    for path in root.iterdir():
        info = path.lstat()
        value = sha(path) if stat.S_ISREG(info.st_mode) else os.readlink(path) if path.is_symlink() else ""
        result[path.name] = (info.st_mode, info.st_mtime_ns, info.st_size, value)
    return result


def read_only(root):
    for path in root.iterdir():
        path.chmod(0o444)
    root.chmod(0o555)


def restore_writes(root):
    root.chmod(0o755)
    for path in root.iterdir():
        path.chmod(0o644)


def check(root, *args):
    return execute(root, "run_r4.py", "--check", *args)


def set_json(root, key_path, replacement_value):
    value = load(root.joinpath(CERT))
    target = value
    for key in key_path[:-1]:
        target = target[key]
    target[key_path[-1]] = replacement_value
    dump(root.joinpath(CERT), value)


def edit_receipt(root, path, value):
    obj = load(root.joinpath(RECEIPT))
    field = obj
    for k in path[:-1]:
        field = field[k]
    field[path[-1]] = value
    dump(root.joinpath(RECEIPT), obj)
    rehash(root, False)


def append(path, content):
    with path.open("a", encoding="ascii") as handle:
        handle.write(content)


def clear_seal(root):
    for item in PRODUCTS:
        (root.joinpath(item)).unlink()


def integrity_edit(root, action):
    if action == "cert":
        set_json(root, ["independently_computed", "1", "cs_bound"], 46)
    elif action in ("empty", "null"):
        dump(root.joinpath(CERT), {} if action == "empty" else None)
        rehash(root, True)
    elif action == "rehash_cert":
        set_json(root, ["independently_computed", "1", "cs_bound"], 46)
        rehash(root, True)
    elif action in ("README.md", "verify_hg_r4.py"):
        append(root.joinpath(action), "\n")
    elif action == "extra-file":
        (root.joinpath("extra.txt")).touch()
    elif action == "extra-directory":
        (root.joinpath("extra")).mkdir()
        (root.joinpath("extra").joinpath("nested.txt")).touch()
    elif action == "dangling-symlink":
        (root.joinpath("extra")).symlink_to("missing")
    elif action == "listed-symlink":
        path = root.joinpath("README.md")
        path.unlink()
        path.symlink_to("missing")
    elif action == "manifest":
        manifest = root.joinpath(MANIFEST)
        append(manifest, manifest.read_text(encoding="ascii").splitlines()[0] + "\n")
    elif action in ("manifest-crlf", "receipt-crlf"):
        path = root.joinpath(MANIFEST if action == "manifest-crlf" else RECEIPT)
        path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n"))
        if action == "receipt-crlf":
            rehash(root, False)
    elif action == "bad-receipt":
        (root.joinpath(RECEIPT)).write_text("{\n", encoding="ascii")
        rehash(root, False)
    elif action == "parity":
        edit_receipt(root, ("parity", "generator"), "false")
    elif action == "hygiene":
        edit_receipt(root, ("hygiene", "true_division"), False)
    elif action == "independent":
        edit_receipt(root, ("independent_checks",), 1)


def scratch_parent(root):
    # Check the resolved path before tempfile can write anything there.
    candidates = [os.environ.get(key) for key in ("TMPDIR", "TEMP", "TMP")]
    candidates.extend(Path("/").joinpath(*parts) for parts in (("tmp",), ("var", "tmp"), ("usr", "tmp")))
    for candidate in filter(None, candidates):
        path = Path(candidate).resolve()
        if path.is_relative_to(root):
            raise ValueError("temporary parent lies inside the bundle")
        if path.is_dir() and os.access(path, os.W_OK | os.X_OK):
            return path
    raise ValueError("no writable temporary parent outside the bundle")


def run_suite(source, jobs):
    parent = scratch_parent(source)
    probes = []

    def include(category, label, stage, action):
        probes.append((category, label, stage, action))

    for vector, path, value in (
        ("1", ("cs_bound",), 46),
        ("1", ("cs_bound",), "__number_representation__"),
        ("1", ("refuted_fails_law",), 1),
        ("2", ("flags", "4", "backgrounds", "pascal", "both"), 71),
        ("2", ("flags", "7", "A_plus", 0, 0), 1),
        ("3", ("coxeter", "normals", 0, 0), 1),
        ("3", ("g2_albert", "tables", "albert", "hessian_ranks", 0), 11),
        ("3", ("skew", "omega_det"), 0),
    ):
        def json_probe(root, v=vector, key=path, altered=value):
            if altered == "__number_representation__":
                original = (root.joinpath(CERT)).read_text(encoding="ascii")
                changed = original.replace('"cs_bound": 45,', '"cs_bound": 45.0,', 1)
                if changed == original:
                    raise ValueError("numeric type probe anchor missing")
                (root.joinpath(CERT)).write_text(changed, encoding="ascii")
            else:
                set_json(root, ("independently_computed", v) + key, altered)
            return execute(root, "independent_checks.py", "--vector", v)
        include("json_value", vector + ":" + repr(path) + ":" + str(value), "math", json_probe)

    for vector, name, old, new in LOGIC:
        def logic_probe(root, v=vector, file=name, anchor=old, edited=new):
            replacement(root.joinpath(file), anchor, edited)
            process = execute(root, file, "--vector", v)
            if file == "verify_hg_r4.py" and process.returncode == 0 and not process.stderr:
                certificate = load(root.joinpath(CERT))
                certificate["independently_computed"][v] = loads(process.stdout)
                mutated_cert = root.parent.joinpath(CERT)
                dump(mutated_cert, certificate)
                return execute(root, "independent_checks.py", "--cert", mutated_cert, "--vector", v)
            return process
        include("source_logic", name + ":" + old, "math", logic_probe)

    for old, new in (("[10, 69]", "[10, 68]"), ("[10, 18, 27]", "[10, 17, 27]")):
        def prose_probe(root, anchor=old, altered=new):
            replacement(root.joinpath("MANUSCRIPT.md"), anchor, altered)
            cert = load(root.joinpath(CERT))
            cert["document_digests"]["MANUSCRIPT.md"] = sha(root.joinpath("MANUSCRIPT.md"))
            dump(root.joinpath(CERT), cert)
            return execute(root, "independent_checks.py")
        include("prose_math", old, "math", prose_probe)

    for label, stage in (
        ("cert", "manifest"), ("empty", "certificate"), ("null", "certificate"),
        ("rehash_cert", "consistency"), ("README.md", "manifest"), ("verify_hg_r4.py", "manifest"),
        ("extra-file", "layout"), ("extra-directory", "layout"), ("dangling-symlink", "layout"),
        ("listed-symlink", "layout"), ("manifest", "manifest"), ("manifest-crlf", "manifest"),
        ("bad-receipt", "receipt"), ("receipt-crlf", "receipt"),
        ("parity", "receipt"), ("hygiene", "receipt"), ("independent", "receipt"),
    ):
        def integrity_probe(root, action=label):
            integrity_edit(root, action)
            return check(root)
        include("seal_integrity", label, stage, integrity_probe)

    def scratch_probe(root):
        return execute(root, "run_r4.py", "--check", env=dict(os.environ, TMPDIR=str(root)))

    include("seal_integrity", "temporary parent inside bundle", "scratch", scratch_probe)

    for label, stage in (("stale-readme", "manifest"), ("stale-receipt", "receipt"),
                         ("stale-manifest", "manifest"), ("missing-readme", "layout"),
                         ("report-disagreement", "report")):
        def write_probe(root, action=label):
            if action == "stale-readme":
                append(root.joinpath("README.md"), "\n")
            elif action == "stale-receipt":
                edit_receipt(root, ("independent_checks",), False)
            elif action == "stale-manifest":
                integrity_edit(root, "manifest")
            else:
                clear_seal(root)
                if action == "missing-readme":
                    (root.joinpath("README.md")).unlink()
                else:
                    report = root.joinpath("STUDY_REPORT.md")
                    lines = report.read_text(encoding="ascii").splitlines()
                    row = next(s for s in lines if s.startswith("survivors="))
                    replacement(report, row, "survivors=1")
            return execute(root, "run_r4.py", "--write")
        include("fresh_write", label, stage, write_probe)

    for index, (label, fragment, stage) in enumerate((
        ("posix path", "/" + "opt" + "/sample/file", "hygiene_text"),
        ("windows path", "C:" + "\\sample\\file", "hygiene_text"),
        ("account mention", "@" + "sample-account", "hygiene_text"),
        ("tracking token", "ZZ" + "-42", "hygiene_text"),
        ("non-ASCII", chr(0x2014), "hygiene_text"),
        ("augmented division", "sample = 2\nsample /= 2", "hygiene_ast"),
        ("negative power", "sample = 2 ** -1", "hygiene_ast"),
        ("variable augmented power", "sample = 2\nexponent = 0 - 1\nsample **= exponent", "hygiene_ast"),
        ("builtin power", "sample = pow(2, -1)", "hygiene_ast"),
        ("qualified square root", "import math as m\nsample = m.sqrt(2)", "hygiene_ast"),
        ("aliased square root", "from math import sqrt as s\nsample = s(2)", "hygiene_ast"),
        ("aliased builtin", "convert = float\nsample = convert(2)", "hygiene_ast"),
        ("inexact JSON number", 'import json as j\nsample = j.loads("1.5")', "hygiene_ast"),
    )):
        scan_file = ("verify_hg_r4.py", "mutate_hg_r4.py", "independent_checks.py", "run_r4.py")[index % 4]

        def scan_probe(root, payload=fragment, failure=stage, file=scan_file):
            if failure == "hygiene_ast":
                append(root.joinpath(file), "\n" + payload + "\n")
            else:
                with (root.joinpath("README.md")).open("ab") as handle:
                    handle.write(("\n" + payload + "\n").encode("utf-8"))
            rehash(root, True)
            return check(root)
        include("scanner", label, stage, scan_probe)

    def readonly_probe(root):
        read_only(root)
        try:
            before = snapshot(root)
            process = execute(root, "run_r4.py", "--check", "--skip-mutations", "--root", root.name,
                              cwd=root.parent)
            if before != snapshot(root):
                raise ValueError("read-only case changed files or mtimes")
            return process
        finally:
            restore_writes(root)

    include("operational_controls", "read-only tree with relative root", "success", readonly_probe)

    def crash_probe(root, name, old, new):
        replacement(root.joinpath(name), old, new)
        rehash(root, True)
        return check(root)

    include("crash_controls", "generator injected exception", "generator",
            lambda root: crash_probe(root, "verify_hg_r4.py", "V1_N = 75", "V1_N = None"))
    include("crash_controls", "nested independent injected exception", "independent",
            lambda root: crash_probe(root, "independent_checks.py", "N75 = 75",
                                     "sys.stderr = sys.stdout\nN75 = None"))
    include("crash_controls", "nested independent certificate I/O error", "independent",
            lambda root: crash_probe(root, "independent_checks.py", 'with source.open(encoding="ascii") as stream:',
                                     'with source.with_name("missing.json").open(encoding="ascii") as stream:'))

    def run_probe(item):
        category, label, expected, action = item
        with tempfile.TemporaryDirectory(dir=parent) as directory:
            root = Path(directory).joinpath("bundle")
            shutil.copytree(source, root, copy_function=shutil.copyfile)
            root.chmod(0o755)
            try:
                process = action(root)
                stage, crash = parse_refusal(process)
            except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
                return category, label, "control_failures", str(exc), False
        if expected == "success":
            ok = not crash and process.returncode == 0 and process.stdout.startswith("R4 CHECK PASSED")
            return category, label, None if ok else "control_failures", stage, False
        if category == "crash_controls":
            semantic = process.returncode != 0 and stage == expected and not crash
            return category, label, None if crash and stage == expected else "control_failures", stage, semantic
        if crash:
            return category, label, "exception_only", stage, False
        if process.returncode == 0:
            return category, label, "survivors", stage, False
        if stage != expected:
            return category, label, "misattributed", stage, False
        return category, label, None, stage, False

    counts = dict.fromkeys(("falsification_probes", "json_value", "source_logic", "prose_math",
                            "seal_integrity", "fresh_write", "scanner", "operational_controls", "crash_controls",
                            "semantic_kills", "expected_refusals", "survivors", "misattributed",
                            "exception_only", "crash_as_kill", "control_failures"), 0)
    semantic_categories = {"json_value", "source_logic", "prose_math"}
    integrity_categories = {"seal_integrity", "fresh_write", "scanner"}
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        for category, label, failure, stage, counted_crash in workers.map(run_probe, probes):
            counts[category] += 1
            counts["crash_as_kill"] += counted_crash
            if category in semantic_categories | integrity_categories:
                counts["falsification_probes"] += 1
            if failure:
                counts[failure] += 1
                print(f"{category} {label}: {failure} ({stage})", file=sys.stderr)
            elif category in semantic_categories:
                counts["semantic_kills"] += 1
            elif category in integrity_categories:
                counts["expected_refusals"] += 1
    return counts


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, default=Path("."))
    cli.add_argument("--jobs", type=int, default=1)
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("jobs must be positive")
    try:
        counts = run_suite(args.root.resolve(), args.jobs)
    except (OSError, ValueError) as exc:
        cli.exit(1, f"mutation harness error: {exc}\n")
    sys.stdout.write(canon(counts))


if __name__ == "__main__":
    main()
