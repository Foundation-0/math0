#!/usr/bin/env python3
"""run_r4.py -- run the verifier and its mutation gate in three interpreter modes.

Requires, for each script: exit code 0 in every mode, zero bytes of stderr, byte-identical
stdout and byte-identical JSON reports across the modes, and the pinned number of checks and
mutants.  The list of check IDs is compared with a digest pinned HERE, so the verifier cannot
drop a check together with its own manifest entry unnoticed.  Writes verify_report.json and
mutation_report.json (only if everything passed) and R4_PARITY.json (always).
Usage: python3 -I -B run_r4.py      Exit code 0 iff everything passed.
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
VERIFY, MUTATE = "verify_glennie_global_j3o.py", "mutate_glennie_global_j3o.py"
REPORT = {VERIFY: "verify_report.json", MUTATE: "mutation_report.json"}
N_CHECKS, N_MUTANTS = 102, 101
CHECK_IDS_SHA256 = "840e027adf926bcede5f6efc4b6c5a6df63182589b097427d333b1f1a82d2d10"
LAST_LINE = {VERIFY: "SUMMARY %d/%d checks passed, 0 failed" % (N_CHECKS, N_CHECKS),
             MUTATE: "SUMMARY %d mutants: %d killed, 0 survived, 0 misattributed, 0 crashed, 0 invalid" % (N_MUTANTS, N_MUTANTS)}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def hygiene(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        nodes = list(ast.walk(ast.parse(fh.read())))
    return {"bare_asserts": sum(isinstance(n, ast.Assert) for n in nodes),
            "inexact_literals": sum(isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex") for n in nodes),
            "true_divisions": sum(isinstance(n, ast.Div) for n in nodes)}


def launch(script, mode, report, extra):
    cmd = [sys.executable] + list(mode) + [os.path.join(HERE, script), "--json", report] + extra
    p = subprocess.run(cmd, capture_output=True, cwd=HERE)
    data = b""
    if os.path.exists(report):
        with open(report, "rb") as fh:
            data = fh.read()
    return p.returncode, p.stdout, p.stderr, data


def content_ok(script, data):
    d = json.loads(data)
    if script == VERIFY:
        ids = [c["check"] for c in d["checks"]]
        return d["complete"] is True and len(ids) == len(set(ids)) == N_CHECKS and all(c["pass"] is True for c in d["checks"]) \
            and sha("\n".join(ids).encode()) == CHECK_IDS_SHA256
    names = {m["name"] for m in d["mutants"]}
    return d["all_killed"] is True and d["baseline_passes"] is True and len(names) == len(d["mutants"]) == N_MUTANTS \
        and all(m["status"] == "killed" for m in d["mutants"])


def main():
    out, ok, reports = {}, True, {}
    workers = str(max(1, ((os.cpu_count() or 3) - 1) // 3))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as ex:
        for script in (VERIFY, MUTATE):
            extra = ["--workers", workers] if script == MUTATE else []
            res = list(ex.map(lambda m: launch(script, m[1], os.path.join(tmp, "%s.%d" % (script, m[0])), extra), enumerate(MODES)))
            clean = all(r[0] == 0 and r[2] == b"" for r in res)
            same = len({r[1] for r in res}) == 1 and len({r[3] for r in res}) == 1
            last = (res[0][1].decode().splitlines() or [""])[-1]
            good = clean and same and last == LAST_LINE[script] and content_ok(script, res[0][3])
            ok = ok and good
            reports[script] = res[0][3]
            out[script] = {"passed": good, "byte_identical_across_modes": same, "summary": last, "modes": [
                {"cmd": "python3 %s %s" % (" ".join(m), script), "rc": r[0], "stderr_bytes": len(r[2]),
                 "stdout_sha256": sha(r[1]), "json_sha256": sha(r[3])} for m, r in zip(MODES, res)]}
            print("%s %s  %s" % ("PASS" if good else "FAIL", script, last), flush=True)
    out["check_ids_sha256"] = CHECK_IDS_SHA256
    out["source_hygiene"] = {s: hygiene(s) for s in (VERIFY, MUTATE, "run_r4.py")}
    ok = ok and all(v == 0 for h in out["source_hygiene"].values() for v in h.values())
    out["all_ok"] = ok
    if ok:
        for script, data in reports.items():
            with open(os.path.join(HERE, REPORT[script]), "wb") as fh:
                fh.write(data)
    with open(os.path.join(HERE, "R4_PARITY.json"), "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
        fh.write("\n")
    print("R4 %s: 3 modes, rc 0, stderr 0 bytes, stdout and JSON byte-identical" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
