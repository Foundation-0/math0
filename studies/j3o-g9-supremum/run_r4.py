#!/usr/bin/env python3
"""Three-mode parity harness.
  run_r4.py --write   run everything, write R4_RECEIPT.json
  run_r4.py --check   (default) run everything read-only and compare with R4_RECEIPT.json
Modes: python3 -I -B, python3 -I -O -B, python3 -I -B -W error.  Output must be byte-identical and stderr empty."""
import argparse
import ast
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
FILES = ("verify_j3o_g9_supremum.py", "mutate_j3o_g9_supremum.py", "run_r4.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
RUNS = ((FILES[0], ()), (FILES[1], ("--jobs", "4")))
RECEIPT = os.path.join(HERE, "R4_RECEIPT.json")


def sha(b):
    return hashlib.sha256(b).hexdigest()


def lint(name):
    with open(os.path.join(HERE, name), encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    c = {"assert": 0, "float_or_complex_literal": 0, "true_division": 0}
    for n in ast.walk(tree):
        c["assert"] += isinstance(n, ast.Assert)
        c["float_or_complex_literal"] += isinstance(n, ast.Constant) and type(n.value) in (float, complex)
        c["true_division"] += isinstance(n, (ast.BinOp, ast.AugAssign)) and isinstance(n.op, ast.Div)
    return c


def run(task):
    mode, (name, args) = task
    env = {"PATH": os.environ.get("PATH", ""), "PYTHONDONTWRITEBYTECODE": "1"}
    p = subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *args], capture_output=True, env=env, cwd=HERE, check=False)
    return p.returncode, p.stdout, p.stderr


def main():
    ap = argparse.ArgumentParser(description="R4 parity harness", allow_abbrev=False)
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--check", action="store_true")
    a = ap.parse_args()
    problems = []
    lints = {f: lint(f) for f in FILES}
    problems += ["lint " + f for f, c in lints.items() if any(c.values())]
    tasks = [(m, r) for r in RUNS for m in MODES]
    with ThreadPoolExecutor(len(tasks)) as ex:
        res = list(ex.map(run, tasks))
    runs = {}
    for i, (name, args) in enumerate(RUNS):
        part = res[i * len(MODES):(i + 1) * len(MODES)]
        ok = all(c == 0 and not e for c, _, e in part) and len({o for _, o, _ in part}) == 1
        if not ok:
            problems.append("parity " + name)
        runs[name] = {"modes": [" ".join(m) for m in MODES], "exit_codes": [c for c, _, _ in part],
                      "stderr_bytes": [len(e) for _, _, e in part], "stdout_sha256": [sha(o) for _, o, _ in part],
                      "summary": part[0][1].decode().strip().splitlines()[-1] if part[0][1] else ""}
    files = {}
    for f in FILES + ("MANUSCRIPT.md", "README.md"):
        with open(os.path.join(HERE, f), "rb") as fh:
            files[f] = sha(fh.read())
    rec = {"harness": "R4 three-mode parity", "parity": not problems, "lint": lints, "runs": runs, "files_sha256": files}
    text = json.dumps(rec, indent=1, sort_keys=True) + "\n"
    if a.write:
        with open(RECEIPT, "w", encoding="utf-8") as fh:
            fh.write(text)
    else:
        with open(RECEIPT, encoding="utf-8") as fh:
            if fh.read() != text:
                problems.append("receipt differs")
    for n, r in runs.items():
        print(n, r["exit_codes"], r["summary"])
    print("R4", "PASS" if not problems else "FAIL " + "; ".join(problems))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
