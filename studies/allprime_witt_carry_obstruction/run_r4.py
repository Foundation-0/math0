#!/usr/bin/env python3
"""Replay, seal, or verify the exact-arithmetic Witt carry bundle."""

import argparse
import ast
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERTIFICATE = "witt_carry_certificates.json"
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
SCRIPTS = {
    "verify_witt_carry.py": ("--emit-certificate",),
    "independent_checks.py": (),
    "mutate_witt_carry.py": (),
}
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
MODE_NAMES = [" ".join(flags) for flags in MODES]
MUTATION_PREFIX = b"MUTATION_SUMMARY "
CANONICAL_PATH = re.compile(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*")
HOST_PATH = re.compile(r"/(?:home|Users)/[^\s]+")
INTERNAL_ID = re.compile(r"\b(?:LPI|ASTRA|SOL|VIBE|SOP)-[0-9A-Za-z]+")


class ReplayFailure(Exception):
    """The recorded evidence or a replay invariant failed verification."""


def require(condition, message):
    if not condition:
        raise ReplayFailure(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def canon_json(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode("utf-8")


def raise_walk_error(error):
    raise error


def snapshot():
    """Record every regular file and directory, including hashes and mtimes."""
    entries = {}
    for directory, dirs, files in os.walk(ROOT, onerror=raise_walk_error):
        root = Path(directory)
        for path in [root] + [root.joinpath(child) for child in dirs + files]:
            name = path.relative_to(ROOT).as_posix()
            if name in entries:
                continue
            info = path.lstat()
            require(stat.S_ISREG(info.st_mode) or stat.S_ISDIR(info.st_mode),
                    f"nonregular bundle entry: {name}")
            require(CANONICAL_PATH.fullmatch(name), f"noncanonical bundle path: {name}")
            require(path.name != "__pycache__" and path.suffix not in (".pyc", ".pyo"),
                    f"bytecode artifact: {name}")
            digest = sha256(path.read_bytes()) if stat.S_ISREG(info.st_mode) else None
            entries[name] = (info.st_mode, info.st_ino, info.st_mtime_ns, digest)
    return entries


def file_hashes(entries):
    return {name: data[-1] for name, data in entries.items() if data[-1] is not None}


def verify_source_hygiene(hashes):
    """Check the packaged text and the exact-arithmetic Python sources."""
    for name in sorted(hashes):
        path = ROOT.joinpath(name)
        if path.suffix in (".md", ".py", ".json", ".txt"):
            source = path.read_text(encoding="utf-8")
            require(not HOST_PATH.search(source) and not INTERNAL_ID.search(source),
                    f"host path or internal identifier in {name}")
            if path.suffix == ".py":
                for node in ast.walk(ast.parse(source, filename=name)):
                    noninteger = isinstance(node, ast.Constant) and isinstance(
                        node.value, (float, complex))
                    require(not noninteger and not isinstance(node, (ast.Assert, ast.Div)),
                            f"inexact arithmetic or bare assertion in {name}")


def manifest_bytes(hashes):
    """Canonical GNU format in sorted order, covering all files but itself."""
    return "".join(f"{digest}  {name}\n" for name, digest in sorted(hashes.items())
                   if name != MANIFEST).encode("ascii")


def verify_manifest(hashes):
    # Exact bytes enforce digest syntax, order, uniqueness, relative paths,
    # and inventory equality without a lossy manifest parser.
    require(MANIFEST in hashes and ROOT.joinpath(MANIFEST).read_bytes() == manifest_bytes(hashes),
            "SHA256SUMS.txt does not match the canonical bundle inventory and digests")


def run_all_scripts():
    """Replay each script in three modes and retain complete mode records."""
    results = {}
    transcripts = {}
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    for script, arguments in SCRIPTS.items():
        records = []
        for flags, mode in zip(MODES, MODE_NAMES):
            result = subprocess.run([sys.executable, *flags, script, *arguments],
                                    cwd=ROOT, env=env, capture_output=True, timeout=300)
            require(result.returncode == 0 and not result.stderr,
                    f"{script} under {mode}: exit {result.returncode},"
                    f" stderr={result.stderr.decode('utf-8', 'replace')!r},"
                    f" stdout tail={result.stdout[-1000:].decode('utf-8', 'replace')!r}")
            baseline = transcripts.setdefault(script, result.stdout)
            require(baseline == result.stdout, f"{script}: stdout differs under {mode}")
            records.append({"mode": mode, "returncode": result.returncode,
                            "stdout_sha256": sha256(result.stdout),
                            "stdout_bytes": len(result.stdout),
                            "stderr_sha256": sha256(result.stderr),
                            "stderr_bytes": len(result.stderr)})
        results[script] = {"modes": records, "stdout_sha256": sha256(baseline),
                           "stdout_bytes": len(baseline)}
        print(f"  {script}: {len(MODES)} modes, SHA-256 {sha256(baseline)},"
              f" {len(baseline)} stdout bytes, 0 stderr bytes")
    return results, transcripts


def mutation_summary(stdout):
    """Extract the report from the replay whose stdout is already hashed."""
    lines = stdout.splitlines()
    summaries = [line[len(MUTATION_PREFIX):] for line in lines
                 if line.startswith(MUTATION_PREFIX)]
    require(len(summaries) == 1 and lines[-1:] == [b"MUTATION SUITE PASS"],
            "missing or duplicate mutation summary")
    summary = json.loads(summaries[0])
    fields = {"total", "killed_semantic", "killed_prose", "crash_as_kill",
              "unexpected_errors", "survivors", "skipped", "classifier_controls"}
    require(set(summary) == fields and all(type(v) is int and v >= 0 for v in summary.values()),
            "invalid mutation summary")
    require(summary["total"] == summary["killed_semantic"] + summary["killed_prose"]
            and summary["killed_semantic"] > 0 and summary["classifier_controls"] > 0
            and all(summary[key] == 0 for key in
                    ("crash_as_kill", "unexpected_errors", "survivors", "skipped")),
            "mutation summary contains unresolved results")
    return summary


def build_receipt(results, hashes, summary):
    """Build the complete receipt from a replay and its artifact bytes."""
    return {
        "package": "allprime_witt_carry_obstruction",
        "orchestrator": "run_r4.py",
        "interpreter_modes": MODE_NAMES,
        "pycache_zero": True,
        "scripts": results,
        "file_sha256": {name: digest for name, digest in hashes.items()
                        if name not in (RECEIPT, MANIFEST)},
        "mutation_summary": summary,
    }


def replace_artifact(name, data):
    """Install one complete artifact. Called only in write mode."""
    with tempfile.NamedTemporaryFile(dir=ROOT, prefix=f".{name}.", delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(data)
        target = ROOT.joinpath(name)
        mode = stat.S_IMODE(target.stat().st_mode) if target.exists() else 0o644
        staged.chmod(mode)
        staged.replace(target)
    finally:
        staged.unlink(missing_ok=True)


def replay(write):
    before = snapshot()
    hashes = file_hashes(before)
    verify_source_hygiene(hashes)
    if not write:
        verify_manifest(hashes)
        require({CERTIFICATE, RECEIPT} <= hashes.keys(), "certificate or receipt missing")

    results, transcripts = run_all_scripts()
    require(snapshot() == before, "bundle inventory, mtimes, or digests changed during replay")
    certificate = transcripts["verify_witt_carry.py"]
    summary = mutation_summary(transcripts["mutate_witt_carry.py"])
    if write:
        hashes[CERTIFICATE] = sha256(certificate)
    else:
        require(ROOT.joinpath(CERTIFICATE).read_bytes() == certificate,
                f"{CERTIFICATE} differs from the exact replay")
    receipt = canon_json(build_receipt(results, hashes, summary))

    if write:
        hashes[RECEIPT] = sha256(receipt)
        for name, data in ((CERTIFICATE, certificate), (RECEIPT, receipt),
                           (MANIFEST, manifest_bytes(hashes))):
            replace_artifact(name, data)
            print(f"  wrote {name}")
        hashes = file_hashes(snapshot())
        verify_manifest(hashes)
        verify_source_hygiene(hashes)
    else:
        require(ROOT.joinpath(RECEIPT).read_bytes() == receipt,
                f"{RECEIPT} differs from the complete recomputed receipt")
        require(snapshot() == before, "bundle inventory, mtimes, or digests changed during check")

    print(f"  mutations {summary['killed_semantic']} semantic + {summary['killed_prose']} prose,"
          f" {summary['classifier_controls']} classifier controls,"
          f" {summary['crash_as_kill']} crash-as-kill, {summary['survivors']} survivors,"
          f" {summary['skipped']} skipped, {summary['unexpected_errors']} unexpected errors")
    print(f"  manifest {len(hashes) - 1} files, SHA-256 {hashes[MANIFEST]}")
    print("  PYCACHE=0")
    print("R4 WRITE PASS" if write else "R4 CHECK PASS")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true", help="replay and seal the artifacts")
    group.add_argument("--check", action="store_true", help="verify the sealed bundle read-only")
    args = parser.parse_args()
    try:
        return replay(args.write)
    except ReplayFailure as error:
        print(f"R4 FAIL: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
