#!/usr/bin/env python3
"""run_r4.py -- run the verifier and its mutation gate in three interpreter modes and seal the study.

Requires, for each script: exit code 0 in every mode, zero bytes of stderr, byte-identical stdout and byte-identical
JSON across the modes.  The numbers of checks, mutants and sweep items and a digest of the table (check, item count)
are pinned HERE, so the verifier cannot drop a check together with its own table entry unnoticed.
If everything passes it writes verify_report.json and mutation_report.json, then R4_PARITY.json with the SHA-256 of
every sealed file as it is on disk, then SHA256SUMS.txt.  If anything fails, only R4_PARITY.json (all_ok = false).
Every Python file gets a uniform hygiene record (bare_asserts, inexact_literals, true_divisions); the exact-arithmetic
programs (verifier, mutation gate, this driver) must show zeros, and the full verifier report must carry
"full_certificate": true (a partial --only run can never masquerade as a full certificate).  Edit no sealed file
afterwards.
Usage: python3 -I -B run_r4.py [--cores N]      Exit code 0 iff everything passed.
"""
import ast
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
VERIFY, MUTATE = "verify_j3o_g9_mubs.py", "mutate_j3o_g9_mubs.py"
REPORT = {VERIFY: "verify_report.json", MUTATE: "mutation_report.json"}
N_CHECKS, N_MUTANTS, N_SWEEP = 113, 182, 335
TABLE_SHA256 = "b6936ba50fa910bf341f1cef97f0ac75a75fc1a7c0390821c1e04aec6c199755"
LAST_LINE = {VERIFY: "SUMMARY %d/%d checks passed, 0 failed" % (N_CHECKS, N_CHECKS),
             MUTATE: "SUMMARY %d mutants: %d killed, 0 survived, 0 misattributed, 0 crashed, 0 invalid; sweeps %d/%d"
                     % (N_MUTANTS, N_MUTANTS, N_SWEEP, N_SWEEP)}
SEALED = ("MANUSCRIPT.md", "README.md", VERIFY, MUTATE, "run_r4.py",
          "explore_j3o_mubs_g9.py", "EXPLORE_SUMMARY.json", "verify_report.json", "mutation_report.json")
EXACT_PY = (VERIFY, MUTATE, "run_r4.py")   # programs that must stay free of asserts, inexact literals and true division


def sha(b):
    return hashlib.sha256(b).hexdigest()


def read(name):
    with open(os.path.join(HERE, name), "rb") as fh:
        return fh.read()


def write(name, data):
    with open(os.path.join(HERE, name), "wb") as fh:
        fh.write(data)


def hygiene(name):
    """uniform hygiene record for every Python file: bare asserts, inexact literals, true divisions"""
    nodes = list(ast.walk(ast.parse(read(name))))
    return {"bare_asserts": sum(isinstance(n, ast.Assert) for n in nodes),
            "inexact_literals": sum(isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex") for n in nodes),
            "true_divisions": sum(isinstance(n, ast.Div) for n in nodes)}


def launch(job):
    script, mode, report, extra = job
    p = subprocess.run([sys.executable] + list(mode) + [os.path.join(HERE, script), "--json", report] + extra,
                       capture_output=True, cwd=HERE)
    data = b""
    if os.path.exists(report):
        with open(report, "rb") as fh:
            data = fh.read()
    return p.returncode, p.stdout, p.stderr, data


def content_ok(script, data):
    d = json.loads(data)
    if script == VERIFY:
        c = d["checks"]
        return d["manifest_exact"] is True and d["all_pass"] is True and d.get("full_certificate") is True \
            and d.get("partial_run") is False and len(c) == d["n_expected"] == N_CHECKS \
            and all(x["pass"] is True for x in c) and sha("\n".join("%s %d" % (x["check"], x["n"]) for x in c).encode()) == TABLE_SHA256
    return d["all_killed"] is True and d["baseline_passes"] is True and d["checks_with_assigned_mutant"] == d["n_checks"] == N_CHECKS \
        and len({m["name"] for m in d["mutants"]}) == len(d["mutants"]) == N_MUTANTS \
        and all(m["status"] == "killed" and m["first_failure"] == m["assigned_check"] for m in d["mutants"]) \
        and sum(s["killed"] for s in d["sweeps"]) == sum(s["n"] for s in d["sweeps"]) == N_SWEEP


def main():
    cores = int(sys.argv[sys.argv.index("--cores") + 1]) if "--cores" in sys.argv else max(3, (os.cpu_count() or 4) - 4)
    each = str(max(1, cores // 3))
    out, ok, reports = {}, True, {}
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as ex:
        for script, opt in ((VERIFY, "--jobs"), (MUTATE, "--workers")):
            jobs = [(script, m, os.path.join(tmp, "%s.%d" % (script, i)), [opt, each]) for i, m in enumerate(MODES)]
            res = list(ex.map(launch, jobs))
            same = len({r[1] for r in res}) == 1 and len({r[3] for r in res}) == 1
            last = (res[0][1].decode().splitlines() or [""])[-1]
            good = same and all(r[0] == 0 and r[2] == b"" for r in res) and last == LAST_LINE[script] and content_ok(script, res[0][3])
            ok, reports[script] = ok and good, res[0][3]
            out[script] = {"passed": good, "byte_identical_across_modes": same, "summary": last, "modes": [
                {"cmd": "python3 %s %s" % (" ".join(m), script), "rc": r[0], "stderr_bytes": len(r[2]),
                 "stdout_sha256": sha(r[1]), "json_sha256": sha(r[3])} for m, r in zip(MODES, res)]}
            print("%s %s  %s" % ("PASS" if good else "FAIL", script, last), flush=True)
    out["table_sha256"] = TABLE_SHA256
    out["source_hygiene"] = {s: hygiene(s) for s in SEALED if s.endswith(".py")}
    ok = ok and all(v == 0 for s in EXACT_PY for v in out["source_hygiene"][s].values())
    if ok:
        for script, data in reports.items():
            write(REPORT[script], data)
        out["sealed_files_sha256"] = {s: sha(read(s)) for s in SEALED}
        ok = all(out["sealed_files_sha256"][REPORT[s]] == m["json_sha256"] for s in (VERIFY, MUTATE) for m in out[s]["modes"])
    out["all_ok"] = ok
    write("R4_PARITY.json", (json.dumps(out, indent=1) + "\n").encode())
    if ok:
        write("SHA256SUMS.txt", "".join("%s  %s\n" % (sha(read(s)), s) for s in SEALED + ("R4_PARITY.json",)).encode())
    print("R4 %s: 3 modes, rc 0, stderr 0 bytes, stdout and JSON byte-identical, files sealed" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
