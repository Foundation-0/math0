#!/usr/bin/env python3
"""Seal the complete bundle, or verify it without writing anywhere inside it."""
import ast
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
PRIMARY = "verify_junglew_d16.py"
ORACLE = "independent_oracle.py"
MUTATOR = "mutate_junglew_d16.py"
CERT = "junglew_d16_certificates.json"
PROGRAM = "verify_bundle.py"
RECEIPT = "RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
GENERATED = (CERT, RECEIPT, MANIFEST)
REQUIRED = {PRIMARY, ORACLE, MUTATOR, PROGRAM, "README.md", "STUDY_REPORT.md"}
FLAGS = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
UNIX_ROOTS = ("home", "Users", "tmp", "root", "var", "mnt", "private", "Volumes",
              "opt", "srv", "media", "run", "etc", "usr", "dev", "proc", "sys")
HOST = re.compile(
    r"(?<![\w/])/(?:" + "|".join(UNIX_ROOTS) + r")/|(?<![\w/])[A-Za-z]:[/\\]|"
    r"(?:\\{2,}|(?<![:/])//)[\w.$-]+[/\\]+[\w.$-]+",
    re.IGNORECASE,
)


class GateFailure(Exception):
    pass


def need(condition, detail):
    if not condition:
        raise GateFailure(detail)


def digest(data):
    return sha256(data).hexdigest()


def inventory(root, *, snapshot_links=False):
    """Keep bytes and metadata, recursively, including hidden files."""
    files = {}
    metadata = {}
    for path in [root, *sorted(root.rglob("*"))]:
        relative = path.relative_to(root).as_posix()
        mode = path.lstat()
        metadata[relative] = (mode.st_mode, mode.st_mtime_ns, mode.st_size)
        if stat.S_ISLNK(mode.st_mode):
            need(snapshot_links, "inventory contains a symbolic link")
            metadata[relative] += (os.readlink(path),)
            continue
        need(path.name != "__pycache__" and not path.name.endswith(".pyc"),
             "inventory contains Python cache artifacts")
        if stat.S_ISDIR(mode.st_mode):
            continue
        need(stat.S_ISREG(mode.st_mode), "inventory contains a special file")
        need(all(ord(char) >= 32 and char not in "\\\x7f" for char in relative),
             "inventory contains a non-canonical filename")
        files[relative] = path.read_bytes()
    return files, metadata


def hygiene(files):
    portable_shebang = "/".join(("#!", "usr", "bin", "env python3\n"))
    for name, content in files.items():
        body = content.decode("utf-8", errors="replace")
        candidate = name + "\n" + body.removeprefix(portable_shebang)
        need(HOST.search(candidate) is None, "hygiene refused a host path")


def scan_python(files):
    for name, content in files.items():
        if not name.endswith(".py"):
            continue
        try:
            tree = ast.parse(content, filename=name)
        except (SyntaxError, ValueError):
            raise GateFailure(f"Python AST refused invalid source in {name}") from None
        for node in ast.walk(tree):
            reason = None
            if isinstance(node, ast.Assert):
                reason = "bare assert"
            elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
                reason = "true division"
            elif isinstance(node, ast.Constant) and type(node.value) not in (int, str, bool, bytes, type(None)):
                reason = "inexact numeric literal"
            elif (isinstance(node, (ast.Name, ast.Attribute, ast.alias))
                  and "float" in (getattr(node, "id", None), getattr(node, "attr", None),
                                  getattr(node, "name", None))):
                reason = "float conversion"
            elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Pow):
                exponent = node.right if isinstance(node, ast.BinOp) else node.value
                if not (isinstance(exponent, ast.Constant) and type(exponent.value) is int
                        and exponent.value >= 0):
                    reason = "power without a nonnegative integer literal exponent"
            need(reason is None, f"Python AST refused {reason} in {name}:{getattr(node, 'lineno', 0)}")


def manifest(files):
    return "".join(f"{digest(data)}  {name}\n" for name, data in sorted(files.items())
                   if name != MANIFEST).encode("utf-8")


def canonical(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()


def complete_receipt(value):
    if type(value) is dict:
        return bool(value) and all(complete_receipt(v) for v in value.values())
    if type(value) is list:
        return bool(value) and all(complete_receipt(v) for v in value)
    return type(value) in (int, str, bool)


def check_directories(files, metadata):
    parents = {parent.as_posix() for name in files for parent in Path(name).parents}
    for name, info in metadata.items():
        if name != "." and stat.S_ISDIR(info[0]):
            need(name in parents, "inventory contains an unlisted directory")


def preflight(files, metadata):
    need(REQUIRED | set(GENERATED) <= files.keys(), "inventory missing required files")
    hygiene(files)
    try:
        receipt = json.loads(files[RECEIPT])
    except (ValueError, RecursionError):
        raise GateFailure("receipt refused invalid JSON") from None
    need(type(receipt) is dict and complete_receipt(receipt) and canonical(receipt) == files[RECEIPT],
         "receipt refused empty, null or non-canonical data")
    need(files[MANIFEST] == manifest(files), "manifest inventory or SHA-256 mismatch")
    check_directories(files, metadata)
    scan_python(files)


def launch(root, program, args, flags=FLAGS[0]):
    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
    return subprocess.run([sys.executable, *flags, program, *args], cwd=root, env=env,
                          capture_output=True, timeout=120, check=False)


def checked(root, program, args, flags):
    result = launch(root, program, args, flags)
    need(result.returncode == 0 and result.stderr == b"",
         f"{program} failed under {' '.join(flags)} (status {result.returncode})")
    return result.stdout


def run_modes(root):
    tasks = [(program, args, flags) for program, args in
             ((PRIMARY, ("--check",)), (ORACLE, ()), (MUTATOR, ())) for flags in FLAGS]
    with ThreadPoolExecutor(max_workers=len(tasks)) as pool:
        outputs = list(pool.map(lambda job: checked(root, *job), tasks))
    by_program = {}
    for (program, _, _), output in zip(tasks, outputs):
        baseline = by_program.setdefault(program, output)
        need(output and baseline == output, f"{program} stdout differs by Python mode")
    return by_program


def cross_check(outputs):
    primary, oracle, mutation = [outputs[p].decode("utf-8") for p in (PRIMARY, ORACLE, MUTATOR)]
    need(primary.endswith("RESULT: PASS\n") and oracle.endswith("ORACLE PASS\n"),
         "missing verifier success marker")
    counts = [row.split()[1:5] for row in primary.splitlines() if row.startswith("CNT ")]
    exceptions = [row.split()[1:] for row in primary.splitlines() if row.startswith("EXC ")]
    independent = [row.split()[1:] for row in oracle.splitlines() if re.match(r"ORACLE [0-9]", row)]
    need(len(counts) == len(exceptions) == len(independent) == 15, "missing dimension rows")
    for dimension, row, hashes, alternate in zip(range(2, 17), counts, exceptions, independent):
        need(row[0] == hashes[0] == str(dimension) and row + hashes[1:] == alternate[:5],
             f"verifiers disagree in dimension {dimension}")
    boundary = [line for line in oracle.splitlines() if line.startswith("BOUNDARY ")]
    need(len(boundary) == 5, "independent boundary coverage")
    lines = mutation.splitlines()
    summary = re.fullmatch(
        r"MUTATION primary=(\d+)/(\d+) classifier=(\d+)/(\d+) oracle=(\d+)/(\d+) "
        r"semantic_kills=(\d+) certificate_refusals=(\d+)/(\d+) crashes=(\d+) "
        r"crash_controls=(\d+) crash_as_kill=(\d+)", lines[-1])
    need(summary is not None, "missing mutation summary")
    primary_kills, primary_total, classifier_kills, classifier_total, oracle_kills, oracle_total, \
        killed, tamper_refusals, tamper_total, crashes, controls, as_kill = map(int, summary.groups())
    need(primary_kills == primary_total > 0 and oracle_kills == oracle_total > 0
         and classifier_kills == classifier_total > 0 and classifier_kills <= primary_kills
         and killed == primary_kills + oracle_kills >= 25 and crashes == as_kill == 0
         and controls >= 4, "source mutation or crash classifier coverage")
    need(tamper_refusals == tamper_total >= 10, "certificate tamper coverage")
    for prefix, count in (("MUTANT primary semantic ", primary_kills),
                          ("MUTANT primary semantic classify: ", classifier_kills),
                          ("MUTANT oracle semantic ", oracle_kills),
                          ("CERTIFICATE refused ", tamper_refusals)):
        need(sum(line.startswith(prefix) for line in lines) == count, "mutation evidence count")
    return {"dimensions": [2, 16], "dimension_16": {
                "maxwell_window": int(independent[-1][1]),
                "pair_failures": int(independent[-1][2]),
                "further_flexible": int(independent[-1][3]),
                "exceptions_sha256": independent[-1][4],
            },
            "boundary_witnesses": len(boundary), "semantic_kills": killed,
            "primary_semantic_kills": primary_kills, "oracle_semantic_kills": oracle_kills,
            "primary_classifier_semantic_kills": classifier_kills,
            "certificate_refusals": tamper_refusals, "source_mutant_crashes": crashes,
            "crash_controls": controls, "crash_as_kill": as_kill}


def refusal_tests(base, files):
    """Drive the public read-only commands on isolated writable copies."""
    trial = base.joinpath("refusals")
    trial.mkdir()
    for name in REQUIRED | {CERT}:
        (trial.joinpath(name)).write_bytes(files[name])
    (trial.joinpath(RECEIPT)).write_bytes(canonical({"sample": True}))
    nested = trial.joinpath("samples")
    nested.mkdir()
    (nested.joinpath("sample.txt")).write_bytes(b"listed nested file\n")
    manifest_path = trial.joinpath(MANIFEST)
    original_manifest = manifest(inventory(trial)[0])
    manifest_path.write_bytes(original_manifest)
    preflight(*inventory(trial))
    refusals = 0

    def refuse(program, args, marker):
        nonlocal refusals
        before = inventory(trial, snapshot_links=True)
        result = launch(trial, program, args)
        need(result.returncode == 1 and marker in result.stdout + result.stderr
             and b"Traceback" not in result.stderr, f"{program} failed to refuse a test input")
        need(before == inventory(trial, snapshot_links=True), "refusal changed its input tree")
        refusals += 1

    cert = trial.joinpath(CERT)
    for variant in (b"{}\n", b"null\n", b"{"):
        cert.write_bytes(variant)
        for args in ((), ("--check",)):
            refuse(PRIMARY, args, b"certificate refused")
    candidate = json.loads(files[CERT])
    candidate["table"]["16"][2] += 1
    cert.write_bytes((json.dumps(candidate, indent=1, sort_keys=True) + "\n").encode())
    refuse(PRIMARY, ("--check",), b"certificate mismatch")
    cert.unlink()
    (trial.joinpath("valid.json")).write_bytes(files[CERT])
    for target in ("valid.json", "missing.json"):
        cert.symlink_to(target)
        refuse(PRIMARY, ("--check",), b"certificate refused")
        cert.unlink()
    cert.mkdir()
    refuse(PRIMARY, ("--check",), b"certificate refused")
    cert.rmdir()
    (trial.joinpath("valid.json")).unlink()
    cert.write_bytes(files[CERT])

    receipt = trial.joinpath(RECEIPT)
    original_receipt = receipt.read_bytes()
    for variant in (b"{}\n", b"null\n", b'{"math":null}\n', original_receipt + b"\n"):
        receipt.write_bytes(variant)
        refuse(PROGRAM, ("--check",), b"receipt refused")
    receipt.write_bytes(original_receipt)

    for folder in (trial, nested):
        probe = folder.joinpath("extra.test")
        probe.write_bytes(b"extra inventory\n")
        refuse(PROGRAM, ("--check",), b"manifest inventory")
        probe.unlink()
        probe.mkdir()
        refuse(PROGRAM, ("--check",), b"unlisted directory")
        probe.rmdir()
    for link, target in ((trial.joinpath("extra.link"), "README.md"),
                         (trial.joinpath("dir.link"), nested.name),
                         (nested.joinpath("missing.link"), "missing.txt")):
        link.symlink_to(target, target_is_directory=target == nested.name)
        refuse(PROGRAM, ("--check",), b"symbolic link")
        link.unlink()

    manifest_path.write_bytes(original_manifest.split(b"\n", 1)[1])
    refuse(PROGRAM, ("--check",), b"manifest inventory")
    manifest_path.write_bytes(original_manifest)

    path_samples = ["/" + prefix + "/example" for prefix in UNIX_ROOTS]
    path_samples += [":".join(("Q", chr(92).join(("", "example", "file")))), "Q" + ":/example/file",
                     chr(92) * 2 + "host" + chr(92) + "share", "/" * 2 + "host/share"]
    probe = nested.joinpath("extra.test")
    for sample in path_samples:
        probe.write_text(sample, encoding="utf-8")
        refuse(PROGRAM, ("--check",), b"host path")
    probe.unlink()

    probe = nested.joinpath("extra.py")
    for source in ("assert True", "x = 0.25", "x = float(1)", "x = 1 / 2", "x = 2 ** -1"):
        probe.write_text("def hidden():\n    " + source + "\n", encoding="utf-8")
        manifest_path.write_bytes(manifest(inventory(trial)[0]))
        refuse(PROGRAM, ("--check",), b"Python AST refused")
    probe.unlink()
    return refusals


def make_receipt(files, outputs, math, refusals):
    return canonical({
        "format": "multipartite-rigidity-bundle-v1",
        "math": math,
        "python_modes": [list(flags) for flags in FLAGS],
        "stdout_sha256": {program: digest(text) for program, text in outputs.items()},
        "certificate_sha256": digest(files[CERT]),
        "refusal_cases": refusals,
    })


def stage(base, files):
    staging = base.joinpath("bundle")
    staging.mkdir()
    source_files = {name: data for name, data in files.items() if name not in GENERATED}
    need(REQUIRED <= source_files.keys(), "inventory missing source files")
    hygiene(source_files)
    scan_python(source_files)
    for name, data in source_files.items():
        destination = staging.joinpath(name)
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(data)
    checked(staging, PRIMARY, ("--write",), FLAGS[0])
    return staging


def allocate_temp(root):
    # A caller may point its default temporary directory inside this bundle.
    names = [os.environ.get(name) for name in ("TMPDIR", "TEMP", "TMP")]
    names += [str(root.parent), str(Path.home())]
    for name in filter(None, names):
        resolved = Path(name).resolve()
        if resolved != root and root not in resolved.parents:
            try:
                return tempfile.TemporaryDirectory(prefix="rigidity-verification-", dir=resolved)
            except OSError:
                continue
    raise GateFailure("no temporary directory outside bundle")


def main():
    if sys.argv[1:] not in (["--check"], ["--write"]):
        print(f"usage: python3 {PROGRAM} [--check | --write]", file=sys.stderr)
        return 2
    write = sys.argv[1] == "--write"
    try:
        before = inventory(ROOT)
        if write:
            check_directories(*before)
        else:
            preflight(*before)
        with allocate_temp(ROOT) as temporary:
            base = Path(temporary)
            working = stage(base, before[0]) if write else ROOT
            files, metadata = inventory(working) if write else before
            outputs = run_modes(working)
            math = cross_check(outputs)
            refusals = refusal_tests(base, files)
            expected = make_receipt(files, outputs, math, refusals)
            if write:
                files[RECEIPT] = expected
                files[MANIFEST] = manifest(files)
                preflight(files, metadata)
            else:
                need(files[RECEIPT] == expected, "receipt differs from this run")
            need(inventory(ROOT) == before, "package changed during verification")
            if write:
                for name in GENERATED:
                    (ROOT.joinpath(name)).write_bytes(files[name])
                preflight(*inventory(ROOT))
    except (GateFailure, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(f"BUNDLE FAIL: {exc}", file=sys.stderr)
        return 1
    print(f"BUNDLE PASS: dimensions 2..16, {math['semantic_kills']} source-logic kills "
          f"({math['primary_semantic_kills']} primary including "
          f"{math['primary_classifier_semantic_kills']} classifier, {math['oracle_semantic_kills']} oracle), "
          f"{math['certificate_refusals']} certificate tamper refusals, "
          f"{math['crash_controls']} crash controls, crash_as_kill={math['crash_as_kill']}, "
          f"{refusals} refusals, {len(files) - 1} manifest entries")
    return 0


if __name__ == "__main__":
    sys.exit(main())
