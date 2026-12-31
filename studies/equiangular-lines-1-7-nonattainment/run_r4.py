#!/usr/bin/env python3
"""Three-mode parity runner.

python3 -I -B run_r4.py          run the verifier in three interpreter modes, text and JSON; require
                                 identical bytes, empty stderr, exit 0.  Writes nothing.
python3 -I -B run_r4.py --check  the same, and the digests must equal those in R4_RECEIPT.json.  Writes nothing.
python3 -I -B run_r4.py --write  the same, and if everything passes, write R4_RECEIPT.json.
Any other argument is rejected with exit status 2 before anything is run.
"""
import argparse
import hashlib
import json
import os
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = ("verify_equiangular.py", "mutate_equiangular.py", "run_r4.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
RECEIPT = os.path.join(HERE, "R4_RECEIPT.json")
# misspelt, abbreviated, surplus and mixed help+unknown arguments: each must give exit 2 and no stdout
BAD_ARGUMENTS = tuple((name, bad) for name, flagsets in (
    (SOURCES[0], (("--jsno",), ("--js",), ("extra",), ("--bogus", "--help"), ("-h", "--bad"))),
    (SOURCES[1], (("--typo",), ("extra",), ("--bogus", "--help"), ("-h", "--bad"))),
    (SOURCES[2], (("--chekc",), ("--che",), ("--wri",), ("extra",),
                  ("--bogus", "--help"), ("-h", "--bad")))) for bad in flagsets)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    with open(os.path.join(HERE, name), "rb") as handle:
        return handle.read()


def launch(job):
    mode, name, extra = job
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *extra], stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=300)


def parse_arguments():
    parser = argparse.ArgumentParser(prog="run_r4.py", allow_abbrev=False, add_help=False,
                                     description="three-mode parity runner")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="compare with R4_RECEIPT.json")
    group.add_argument("--write", action="store_true", help="write R4_RECEIPT.json if every run passes")
    parser.add_argument("-h", "--help", action="store_true", help="print this help and exit")
    args, unknown = parser.parse_known_args()
    if unknown:
        parser.print_usage(sys.stderr)
        sys.exit(2)
    if args.help:
        parser.print_help()
        sys.exit(0)
    return args


def stored_receipt():
    if not os.path.isfile(RECEIPT):
        return None
    with open(RECEIPT, encoding="utf-8") as handle:
        return json.load(handle)


def main():
    options = parse_arguments()
    errors = []
    hygiene = runpy.run_path(os.path.join(HERE, SOURCES[0]))["hygiene"]
    lint = {name: hygiene(read(name)) for name in SOURCES}
    errors.extend("%s: %s" % (name, found) for name, found in lint.items() if any(found.values()))
    jobs = [(mode, SOURCES[0], extra) for extra in ((), ("--json",)) for mode in MODES]
    probes = [(MODES[0], name, bad) for name, bad in BAD_ARGUMENTS]
    with ThreadPoolExecutor(max_workers=6) as pool:
        results = list(pool.map(launch, jobs + probes))
    runs, rejected = results[:len(jobs)], results[len(jobs):]
    for (mode, _, extra), r in zip(jobs, runs):
        label = " ".join(mode + extra)
        if r.returncode != 0:
            errors.append("exit %d in mode %s" % (r.returncode, label))
        if r.stderr:
            errors.append("stderr not empty in mode %s" % label)
    text, blob = {r.stdout for r in runs[:3]}, {r.stdout for r in runs[3:]}
    if len(text) != 1 or len(blob) != 1:
        errors.append("outputs differ between modes")
    if not errors and json.loads(runs[3].stdout)["verdict"] != "PASS":
        errors.append("verdict")
    for (_, name, bad), r in zip(probes, rejected):
        if r.returncode != 2 or r.stdout:
            errors.append("%s accepts the arguments %s" % (name, " ".join(bad)))
    if os.path.isdir(os.path.join(HERE, "__pycache__")):
        errors.append("__pycache__ present")
    receipt = {"modes": [" ".join(m) for m in MODES], "hygiene": lint, "rejected_arguments": len(probes),
               "sources": {n: digest(read(n)) for n in SOURCES},
               "stdout_sha256": digest(runs[0].stdout), "json_sha256": digest(runs[3].stdout)}
    state = "current" if stored_receipt() == receipt else "missing or stale"
    if options.check and state != "current":
        errors.append("receipt mismatch")
    if options.write and not errors:
        with open(RECEIPT, "w", encoding="utf-8") as handle:
            handle.write(json.dumps(receipt, indent=1, sort_keys=True) + "\n")
        state = "written"
    for e in errors:
        print("FAIL " + e)
    print("R4 %s modes=%d stdout=%s json=%s receipt=%s" % (
        "PASS" if not errors else "FAIL", len(MODES), receipt["stdout_sha256"][:16], receipt["json_sha256"][:16], state))
    return 0 if not errors else 1


if __name__ == "__main__":
    sys.exit(main())
