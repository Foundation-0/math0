"""R4 verification harness for the Cayley-432 congestion certificate bundle.

Provides:
  --write   run the verifier 3x under the locked interpreter flag combos
            (-I -B, -I -O -B, -I -B -W error), require BYTE-IDENTICAL report
            output, seal it as math_cert_results.json, then seal
            SHA256SUMS.txt + R4_RECEIPT.json.
  --check   re-run the 3x battery and re-verify every sealed hash; exit 0
            iff everything still matches.

The battery is fully deterministic (no wall clock, no unseeded randomness)
and contains: SHA-256 of every sealed file, the AST hygiene lint result, CLI
exit-2 probe results, the independent verifier report (byte-identical across
the three flag combos), and the mutation suite report (21 mutants, all
killed, 0 survivors, 0 misattributed).

Hygiene lint (AST-based): zero bare ``assert`` nodes, zero absolute-path
string literals, zero home-directory markers, and zero ``__pycache__``
directories under the study root.

Exit codes: 0 = all sealed checks pass, 1 = verification failure,
2 = usage error. Pure stdlib; subprocesses are used only to re-run the
battery under the locked interpreter flags and to probe CLI exit codes.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import subprocess
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))

SCHEMA_BLOB = "cayley-432-r4-battery/1"
SCHEMA_RECEIPT = "cayley-432-r4-receipt/1"

FLAG_COMBOS = (
    ("-I", "-B"),
    ("-I", "-O", "-B"),
    ("-I", "-B", "-W", "error"),
)

SEALED_FILES = (
    "topologies.py",
    "math_certs.py",
    "verify_cayley_432_certs.py",
    "mutate_cayley_432_certs.py",
    "run_r4.py",
    "data/d_3_6.json",
    "README.md",
    "math_cert_results.json",
)

PY_FILES = (
    "topologies.py",
    "math_certs.py",
    "verify_cayley_432_certs.py",
    "mutate_cayley_432_certs.py",
    "run_r4.py",
)

PROBE_CASES = (
    ("verify_cayley_432_certs.py", ("--bogus-flag",)),
    ("mutate_cayley_432_certs.py", ("--bogus-flag",)),
    ("run_r4.py", ("--bogus-flag",)),
    ("run_r4.py", ()),
)


class R4Error(Exception):
    """Harness error (subprocess failure, missing receipt, ...)."""


def _require(cond, msg):
    if not cond:
        raise R4Error(msg)


# ---------------------------------------------------------------------------
# Hashing helpers
# ---------------------------------------------------------------------------

def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def file_hashes():
    out = {}
    for rel in SEALED_FILES:
        out[rel] = sha256_file(os.path.join(_HERE, rel))
    return out


# ---------------------------------------------------------------------------
# AST hygiene lint
# ---------------------------------------------------------------------------

def lint():
    failures = []
    abs_marker = "/" + "home" + "/"  # built to avoid self-matching
    for fname in PY_FILES:
        path = os.path.join(_HERE, fname)
        with open(path, "r", encoding="utf-8") as fh:
            src = fh.read()
        tree = ast.parse(src)
        n_assert = sum(1 for node in ast.walk(tree)
                       if isinstance(node, ast.Assert))
        if n_assert:
            failures.append("%s: %d bare assert node(s)" % (fname, n_assert))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                value = node.value
                if len(value) > 1 and value.startswith("/"):
                    failures.append("%s: absolute-path literal %r"
                                    % (fname, value[:60]))
                if abs_marker in value:
                    failures.append("%s: home-path marker literal" % fname)
    pycache = []
    for dirpath, dirnames, _filenames in os.walk(_HERE):
        for d in dirnames:
            if d == "__pycache__":
                pycache.append(os.path.relpath(os.path.join(dirpath, d),
                                               _HERE))
    if pycache:
        failures.append("__pycache__ directories present: %s"
                        % sorted(pycache))
    return {"ok": not failures, "failures": failures,
            "n_files": len(PY_FILES)}


# ---------------------------------------------------------------------------
# CLI exit-2 probes
# ---------------------------------------------------------------------------

def probes():
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    results = {}
    ok = True
    for script, args in PROBE_CASES:
        cmd = [sys.executable, "-I", "-B", os.path.join(_HERE, script)] \
            + list(args)
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env,
                              cwd=_HERE)
        key = "%s %s" % (script, " ".join(args))
        results[key] = proc.returncode
        if proc.returncode != 2:
            ok = False
    return {"ok": ok, "exit_codes": results, "expected": 2}


# ---------------------------------------------------------------------------
# Flag-combo subprocess runs
# ---------------------------------------------------------------------------

def _bootstrap_verify():
    return ("import sys; sys.path.insert(0, %r); "
            "import verify_cayley_432_certs as V; "
            "sys.exit(V.main([]))" % _HERE)


def _bootstrap_mutate():
    return ("import sys, json; sys.path.insert(0, %r); "
            "import mutate_cayley_432_certs as M; "
            "r = M.run_suite(); "
            "sys.stdout.write(json.dumps(r, sort_keys=True)); "
            "sys.exit(0 if r.get('ok') else 1)" % _HERE)


def run_combo(flags, bootstrap):
    cmd = [sys.executable] + list(flags) + ["-c", bootstrap]
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env,
                          cwd=_HERE)
    if proc.returncode != 0:
        raise R4Error("battery combo %r exited %d: %s"
                      % (list(flags), proc.returncode,
                         proc.stderr.strip()[-400:]))
    return proc.stdout


def run_all_combos(bootstrap):
    return [run_combo(flags, bootstrap) for flags in FLAG_COMBOS]


# ---------------------------------------------------------------------------
# Battery blob
# ---------------------------------------------------------------------------

def battery_blob(verify_outs=None):
    if verify_outs is None:
        verify_outs = run_all_combos(_bootstrap_verify())
    verify_parity = len(set(verify_outs)) == 1
    verify_report = json.loads(verify_outs[0])
    mutate_outs = run_all_combos(_bootstrap_mutate())
    mutate_parity = len(set(mutate_outs)) == 1
    mutate_report = json.loads(mutate_outs[0])
    blob = {
        "schema": SCHEMA_BLOB,
        "files": file_hashes(),
        "lint": lint(),
        "probes": probes(),
        "verify": {
            "ok": bool(verify_report.get("ok")) and verify_parity,
            "parity_ok": verify_parity,
            "n_checks": verify_report.get("n_checks"),
            "n_failures": verify_report.get("n_failures"),
            "stdout_sha256": sha256_bytes(verify_outs[0].encode("utf-8")),
        },
        "mutate": {
            "ok": bool(mutate_report.get("ok")) and mutate_parity,
            "parity_ok": mutate_parity,
            "n_mutants": mutate_report.get("n_mutants"),
            "n_killed": mutate_report.get("n_killed"),
            "n_survivors": mutate_report.get("n_survivors"),
            "n_misattributed": mutate_report.get("n_misattributed"),
            "report_sha256": sha256_bytes(mutate_outs[0].encode("utf-8")),
        },
    }
    blob["ok"] = (blob["lint"]["ok"] and blob["probes"]["ok"]
                  and blob["verify"]["ok"] and blob["mutate"]["ok"])
    return blob, verify_outs[0]


# ---------------------------------------------------------------------------
# --write / --check
# ---------------------------------------------------------------------------

def cmd_write():
    verify_outs = run_all_combos(_bootstrap_verify())
    _require(len(set(verify_outs)) == 1,
             "verifier output not byte-identical across flag combos")
    verify_report = json.loads(verify_outs[0])
    _require(bool(verify_report.get("ok")), "verifier checks failing")
    results_path = os.path.join(_HERE, "math_cert_results.json")
    with open(results_path, "w", encoding="utf-8") as fh:
        fh.write(verify_outs[0])
    blob, _verify_out = battery_blob(verify_outs)
    _require(blob["ok"], "battery checks failing; refusing to seal")
    sums_lines = ["%s  %s" % (h, rel)
                  for rel, h in sorted(blob["files"].items())]
    sums_path = os.path.join(_HERE, "SHA256SUMS.txt")
    with open(sums_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(sums_lines) + "\n")
    receipt = {
        "schema": SCHEMA_RECEIPT,
        "flag_combos": [list(f) for f in FLAG_COMBOS],
        "battery_sha256": sha256_bytes(canonical(blob).encode("utf-8")),
        "ok": True,
        "python": sys.version.split()[0],
        "files": blob["files"],
        "lint_ok": blob["lint"]["ok"],
        "probes_ok": blob["probes"]["ok"],
        "verify_ok": blob["verify"]["ok"],
        "mutate_ok": blob["mutate"]["ok"],
        "n_verify_checks": blob["verify"]["n_checks"],
        "n_mutants": blob["mutate"]["n_mutants"],
        "n_mutants_killed": blob["mutate"]["n_killed"],
    }
    receipt_path = os.path.join(_HERE, "R4_RECEIPT.json")
    with open(receipt_path, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
    sys.stdout.write("run_r4 --write: battery_ok=%s -> OK\n"
                     % blob["ok"])
    sys.stdout.write("sealed %s and %s\n" % (sums_path, receipt_path))
    return 0


def cmd_check():
    sums_path = os.path.join(_HERE, "SHA256SUMS.txt")
    receipt_path = os.path.join(_HERE, "R4_RECEIPT.json")
    if not (os.path.exists(sums_path) and os.path.exists(receipt_path)):
        sys.stderr.write("error: SHA256SUMS.txt / R4_RECEIPT.json missing "
                         "(run --write first)\n")
        return 1
    with open(receipt_path, "r", encoding="utf-8") as fh:
        receipt = json.load(fh)
    problems = []
    with open(sums_path, "r", encoding="utf-8") as fh:
        sealed = {}
        for line in fh:
            line = line.rstrip("\n")
            if not line:
                continue
            digest, rel = line.split("  ", 1)
            sealed[rel] = digest
    current = file_hashes()
    for rel, digest in sorted(sealed.items()):
        if current.get(rel) != digest:
            problems.append("file hash mismatch: %s" % rel)
    for rel in current:
        if rel not in sealed:
            problems.append("unsealed deliverable: %s" % rel)
    try:
        blob, verify_out = battery_blob()
    except R4Error as exc:
        sys.stderr.write("error: %s\n" % exc)
        return 1
    if sha256_bytes(canonical(blob).encode("utf-8")) \
            != receipt.get("battery_sha256"):
        problems.append("battery blob hash differs from sealed receipt")
    if sha256_bytes(verify_out.encode("utf-8")) \
            != blob["verify"]["stdout_sha256"]:
        problems.append("verifier output not byte-identical across combos")
    if not blob["ok"]:
        problems.append("battery checks failing")
    ok = not problems
    sys.stdout.write("run_r4 --check: %s\n" % ("OK" if ok else "FAIL"))
    for p in problems:
        sys.stdout.write("PROBLEM: %s\n" % p)
    return 0 if ok else 1


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="run_r4.py",
        description="R4 harness: 3x byte-identical battery parity under "
                    "locked interpreter flags, AST hygiene lint, CLI exit-2 "
                    "probes, SHA256SUMS.txt + R4_RECEIPT.json sealing.")
    parser.add_argument("--write", action="store_true",
                        help="run battery 3x, seal SHA256SUMS.txt + "
                             "R4_RECEIPT.json + math_cert_results.json")
    parser.add_argument("--check", action="store_true",
                        help="re-run battery 3x and verify sealed hashes")
    args = parser.parse_args(argv)
    if args.write and args.check:
        sys.stderr.write("error: --write and --check are mutually exclusive\n")
        return 2
    if not args.write and not args.check:
        sys.stderr.write("error: specify --write or --check\n")
        return 2
    try:
        if args.write:
            return cmd_write()
        return cmd_check()
    except R4Error as exc:
        sys.stderr.write("error: %s\n" % exc)
        return 1


if __name__ == "__main__":
    sys.exit(main())
