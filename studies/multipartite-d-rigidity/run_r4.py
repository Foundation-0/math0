#!/usr/bin/env python3
"""3x R4 parity runner.

usage: run_r4.py            run both scripts in three interpreter modes and write R4_PARITY.json
       run_r4.py --check    re-hash the files on disk and compare them with R4_PARITY.json (nothing is run)

The record is bound to exact bytes: every input is hashed before the first and after each run, and a change during
the runs is a failure.  A renamed or edited copy of a script therefore cannot match the record.
"""
import hashlib
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
SCRIPTS = ("mutate_multipartite_rigidity.py", "verify_multipartite_rigidity.py")
INPUTS = ("multipartite_rigidity_data.json", "classify_multipartite_rigidity.py", "mutate_multipartite_rigidity.py", "run_r4.py", "verify_multipartite_rigidity.py")
RECORD = os.path.join(HERE, "R4_PARITY.json")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def file_sha(name):
    with open(os.path.join(HERE, name), "rb") as fh:
        return sha(fh.read())


def out_name(name):
    return name.replace(".py", ".out.txt")


def snapshot():
    return {name: file_sha(name) for name in INPUTS}


def check():
    with open(RECORD) as fh:
        rec = json.load(fh)
    rows = [(name, rec["inputs_sha256"].get(name), file_sha(name)) for name in INPUTS]
    for name in SCRIPTS:
        x = rec["scripts"][name]
        rows.append((name + " (source of the runs)", x["source_sha256"], file_sha(name)))
        rows += [(out_name(name) + " vs " + r["mode"], r["stdout_sha256"], file_sha(out_name(name))) for r in x["runs"]]
    good = rec["all_pass"] is True and all(len(rec["scripts"][name]["runs"]) == len(MODES) for name in SCRIPTS)
    for label, old, new in rows:
        good = good and old == new
        print("%-8s %s %s" % ("ok" if old == new else "MISMATCH", new[:16], label))
    print("R4 CHECK", "PASS" if good else "FAIL")
    return 0 if good else 1


def main(argv):
    if argv == ["--check"]:
        return check()
    if argv:
        print("usage: run_r4.py [--check]")
        return 2
    before = snapshot()
    out, good = {"python": sys.version.split()[0], "inputs_sha256": before, "scripts": {}}, True
    for name in SCRIPTS:
        rec = {"source_sha256": before[name], "runs": []}
        for mode in MODES:
            p = subprocess.run([sys.executable] + mode + [os.path.join(HERE, name)],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=HERE)
            tail = p.stdout.decode().strip().splitlines()[-2:]
            rec["runs"].append({"mode": " ".join(mode), "rc": p.returncode, "stderr_bytes": len(p.stderr),
                                "stdout_bytes": len(p.stdout), "stdout_sha256": sha(p.stdout), "tail": tail,
                                "inputs_unchanged": snapshot() == before})
            print(name, " ".join(mode), "rc", p.returncode, "stderr", len(p.stderr), sha(p.stdout)[:16], tail, flush=True)
            if len(rec["runs"]) == 1:
                with open(os.path.join(HERE, out_name(name)), "wb") as fh:
                    fh.write(p.stdout)
        rec["parity"] = len({r["stdout_sha256"] for r in rec["runs"]}) == 1 and all(
            r["rc"] == 0 and r["stderr_bytes"] == 0 and r["inputs_unchanged"] for r in rec["runs"])
        good = good and rec["parity"]
        out["scripts"][name] = rec
    out["all_pass"] = good
    with open(RECORD, "w") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print("R4", "PASS" if good else "FAIL")
    return check() if good else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
