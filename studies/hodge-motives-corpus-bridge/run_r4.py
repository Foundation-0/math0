#!/usr/bin/env python3
"""Reproducibility runner.

Usage: run_r4.py --write [--jobs N]   run everything, write R4_RECEIPT.json and SHA256SUMS.txt
       run_r4.py --check [--jobs N]   run everything again and compare with these two files
Source gate, then the verifier and the mutation test in three interpreter modes. At most N workers (1..4, default 4)
compute at a time; N does not influence the receipt. Exit codes: 0 success, 1 failure, 2 usage error.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY, MUTATE, SELF = "verify_hodge_motives_bridge.py", "mutate_hodge_motives_bridge.py", "run_r4.py"
PAPER, RECEIPT, SUMS = "MANUSCRIPT.md", "R4_RECEIPT.json", "SHA256SUMS.txt"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
IMPORTS = {"os", "sys", "re", "ast", "json", "hashlib", "random", "subprocess", "itertools", "fractions", "concurrent.futures", "math"}
MATH = {"gcd", "comb", "isqrt"}
# names of tools and host paths in lower case (the text is lowered first), split so that this file passes its own gate
WORDS = ["/ho" + "me/", "/us" + "ers/", "clau" + "de", "anthro" + "pic", "ope" + "nai", "gp" + "t-", "gemi" + "ni",
         "as" + "tra", "cod" + "ex", "op" + "us", "mis" + "tral", "vi" + "be", "qw" + "en"]
TRACKER = r"\b(?:lp" + r"i|ex" + r"p|aud" + r"it)-\w*\d"           # internal tracking numbers
TABLE = "every entry of the upper table is derived: "
BAD = ["assert x", "x = 1.5", "x = 2j", "x = a / b", "x /= 2", "x = float(1)", "x = complex(1)", "import socket", "import math", "from math import sqrt", "x = 1e3"]


def read(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return f.read()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def report_name():
    found = sorted(n for n in os.listdir(HERE) if n.endswith("_REPORT.md"))
    if len(found) != 1:
        raise SystemExit(f"FAIL: expected one report, found {len(found)}")
    return found[0]


def lint(src, allow=()):
    out = []
    for n in ast.walk(ast.parse(src)):
        at = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            out.append((at, "assert statement"))
        elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            out.append((at, "inexact literal"))
        elif isinstance(n, ast.Div):
            out.append((at, "true division"))
        elif isinstance(n, ast.Name) and n.id in {"float", "complex", "eval", "exec", "__import__"} - set(allow):
            out.append((at, f"name {n.id}"))
        elif isinstance(n, ast.Import):
            out += [(at, f"import {a.name}") for a in n.names if a.name not in IMPORTS - {"math"}]
        elif isinstance(n, ast.ImportFrom):
            if n.module not in IMPORTS:
                out.append((at, f"import {n.module}"))
            elif n.module == "math":
                out += [(at, f"math.{a.name}") for a in n.names if a.name not in MATH]
    return out


def bytecode():
    return [os.path.relpath(b, HERE) for b, dirs, files in os.walk(HERE) if "__pycache__" in dirs or any(f.endswith(".pyc") for f in files)]


def gate():
    err = [f"the gate accepts {s!r}" for s in BAD if not lint(s)]
    for name in (VERIFY, MUTATE, SELF):
        err += [f"{name}:{at}: {what}" for at, what in lint(read(name), ("exec",) if name == MUTATE else ())]
    for name in (PAPER, report_name(), VERIFY, MUTATE, SELF):
        text = read(name).decode().lower()
        err += [f"{name}: contains {w!r}" for w in WORDS if w in text]
        err += [f"{name}: contains {w!r}" for w in re.findall(TRACKER, text)]
    for name in (PAPER, report_name()):
        if re.search(r"[0-9a-f]{64}", read(name).decode()):
            err.append(f"{name}: contains a digest")
    if len(read(report_name()).decode().splitlines()) > 90:
        err.append("the report is longer than 90 lines")
    return err + [f"bytecode in {b}" for b in bytecode()]


def launch(mode, name, args):
    return subprocess.run([sys.executable, *mode, os.path.join(HERE, name), *args], capture_output=True, cwd=HERE, timeout=1800)


def usage_errors(jobs):
    """Wrong command lines must give exit code 2 with a message and no traceback."""
    cases = []
    for name in (VERIFY, MUTATE, SELF):
        first = ["--check"] if name == SELF else []
        for args in (["--bogus"], ["--jobs"], ["--jobs", "x"], ["--jobs", "0"], ["--jobs", "5"], ["--jobs", "\u00b2"], ["--jobs", "\u0663"], ["extra"]):
            cases.append((name, first + args))
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        done = list(ex.map(lambda c: launch(MODES[0], *c), cases))
    err = [f"usage: {name} {ascii(args)} gave {p.returncode}" for (name, args), p in zip(cases, done)
           if p.returncode != 2 or p.stdout or not p.stderr or b"Traceback" in p.stderr]
    return err, len(cases)


def run_all(jobs):
    err = gate()
    if err:
        return err, None
    err, usages = usage_errors(jobs)
    runs, last = [], {}
    for mode in MODES:
        for name in (VERIFY, MUTATE):
            p = launch(mode, name, ["--jobs", str(jobs)])
            lines = p.stdout.decode().splitlines()
            last[name] = lines
            runs.append({"mode": " ".join(mode), "program": name, "exit": p.returncode, "stdout_sha256": digest(p.stdout),
                         "summary": lines[-1] if lines else ""})
            if p.returncode or p.stderr:
                err.append(f"{name} {' '.join(mode)}: exit {p.returncode} {p.stderr.decode()[-300:]}")
    for name in (VERIFY, MUTATE):
        if len({r["stdout_sha256"] for r in runs if r["program"] == name}) != 1:
            err.append(f"{name}: output depends on the mode")
    err += [f"bytecode in {b}" for b in bytecode()]
    # every check has a mutant that must break it, and the texts quote the true totals and the verified table
    checks = [ln[5:].rsplit(" [", 1)[0].split(": ", 1) for ln in last[VERIFY][:-1]]
    aims = [re.sub(r"^\w+ \[\w\] ", "", ln).split(": ", 1) for ln in last[MUTATE][:-1]]
    aims = [(g, re.sub(r" \(\d+ of \d+\)$", "", w)) for g, w in aims]
    err += [f"no mutant for {g}: {c}" for g, c in checks if not any(g == h and c.startswith(w) for h, w in aims)]
    table = [c[len(TABLE):] for _, c in checks if c.startswith(TABLE)]
    err += [] if len(table) == 1 else ["the verifier does not print the upper table once"]
    totals = [f"{len(checks)} checks", f"{len(aims)} mutants"] + table
    for name in (PAPER, report_name()):
        err += [f"{name}: does not state '{t}'" for t in totals if t not in read(name).decode()]
    receipt = {"status": "PASS" if not err else "FAIL", "checks": len(checks), "mutants": len(aims), "usage_tests": usages, "runs": runs,
               "sources": {n: digest(read(n)) for n in (PAPER, VERIFY, MUTATE, SELF)}}
    return err, (json.dumps(receipt, indent=1, sort_keys=True) + "\n").encode()


def sums():
    names = sorted((PAPER, VERIFY, MUTATE, SELF, RECEIPT, report_name()))
    return "".join(f"{digest(read(n))}  {n}\n" for n in names).encode()


def main():
    argv, jobs = sys.argv[1:], 4
    if not argv or argv[0] not in ("--write", "--check") or not (
            len(argv) == 1 or len(argv) == 3 and argv[1] == "--jobs" and argv[2] in ("1", "2", "3", "4")):
        print("usage: run_r4.py --write|--check [--jobs 1..4]", file=sys.stderr)
        return 2
    if len(argv) == 3:
        jobs = int(argv[2])
    err, receipt = run_all(jobs)
    if not err and argv[0] == "--write":
        for name, data in ((RECEIPT, receipt), (SUMS, None)):
            with open(os.path.join(HERE, name), "wb") as f:
                f.write(sums() if data is None else data)
    elif not err:
        if not os.path.exists(os.path.join(HERE, RECEIPT)) or read(RECEIPT) != receipt:
            err.append("the receipt differs")
        elif not os.path.exists(os.path.join(HERE, SUMS)) or read(SUMS) != sums():
            err.append("the checksums differ")
    for e in err:
        print("FAIL:", e)
    if err:
        return 1
    r = json.loads(receipt)
    print(f"R4 PASS: {r['checks']} checks, {r['mutants']} mutants killed, {len(MODES)} modes, {r['usage_tests']} usage tests")
    return 0


if __name__ == "__main__":
    sys.exit(main())
