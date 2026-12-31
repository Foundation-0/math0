#!/usr/bin/env python3
"""Reproducibility runner: source gate, then verifier and mutation test in three interpreter modes.

Usage: run_r4.py --check [--jobs N]   rerun everything and compare with R4_RECEIPT.json and SHA256SUMS.txt
       run_r4.py --write [--jobs N]   rerun everything and write these two files
At most N worker processes run at a time (default 4); N does not influence the receipt.
Exit codes: 0 success, 1 failure, 2 usage error.
"""
import ast
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY, MUTATE, SELF = "verify_f4_glennie_reduction.py", "mutate_f4_glennie_reduction.py", "run_r4.py"
PAPER = "MANUSCRIPT.md"
RECEIPT, SUMS = "R4_RECEIPT.json", "SHA256SUMS.txt"
MODES = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
CHECKS_EXPECTED, ITEMS_EXPECTED = 83, 2682
MUTANTS_EXPECTED = 162
INVENTORY_EXPECTED = "2fe77360c59afc4fbccdcf53281f3b5fa0166cdf44e6a26b7eae6fcb58558ee9"
IMPORTS = {"os", "random", "collections", "sys", "fractions", "itertools", "math", "subprocess", "concurrent.futures",
           "ast", "hashlib", "json", "re"}
MATH_NAMES = {"comb"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    with open(os.path.join(HERE, name), "rb") as f:
        return f.read()


def report_name():
    """The public README takes the report slot in the shipped file inventory."""
    name = "README.md"
    if not os.path.isfile(os.path.join(HERE, name)):
        raise SystemExit(f"FAIL expected {name}")
    return name


def lint(src):
    """Exact-arithmetic and hygiene gate on the syntax tree; returns the list of violations."""
    out = []
    for n in ast.walk(ast.parse(src)):
        at = getattr(n, "lineno", 0)
        if isinstance(n, ast.Assert):
            out.append((at, "assert statement"))
        elif isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            out.append((at, "inexact literal"))
        elif isinstance(n, ast.Div):
            out.append((at, "true division"))
        elif isinstance(n, ast.Name) and n.id in ("float", "complex", "eval", "exec", "__import__"):
            out.append((at, f"name {n.id}"))
        elif isinstance(n, ast.Import):
            out += [(at, f"import {a.name}") for a in n.names if a.name not in IMPORTS or a.name == "math"]
        elif isinstance(n, ast.ImportFrom):
            if n.module not in IMPORTS:
                out.append((at, f"import {n.module}"))
            if n.module == "math":
                out += [(at, f"math.{a.name}") for a in n.names if a.name not in MATH_NAMES]
    return out


# tool names and host paths that must not occur; each is split so that this file passes its own gate
WORDS = ["/ho" + "me/", "/Us" + "ers/", "clau" + "de", "anthro" + "pic", "ope" + "nai", "chat" + "gpt", "gp" + "t-6",
         "gemi" + "ni", "as" + "tra", "cod" + "ex", "op" + "us", "mis" + "tral", "vi" + "be", "qw" + "en"]


def named(name, text):
    return [f"{name}: contains {w!r}" for w in WORDS if w in text.lower()]


BAD_SNIPPETS = ["assert x", "x = 1.5", "x = 2j", "x = a / b", "x /= 2", "x = float(1)", "x = complex(1)",
                "import socket", "from math import sqrt", "import math", "x = eval('1')", "class A:\n    y = 1e3"]


def gate():
    """Returns error messages; an empty list means that the gate is passed."""
    err = [f"the gate accepts {s!r}" for s in BAD_SNIPPETS if not lint(s)]
    if lint("from fractions import Fraction\nx = 7 // 2 + Fraction(1, 2)"):
        err.append("the gate rejects exact arithmetic")
    for name in (VERIFY, MUTATE, SELF):
        err += [f"{name}:{line}: {what}" for line, what in lint(read(name))]
    for name in (PAPER, VERIFY, MUTATE, SELF):
        err += named(name, read(name).decode())
    for name in (PAPER, report_name()):  # digests live in one place only, the checksum list and the receipt
        if re.search(r"[0-9a-f]{64}", read(name).decode()):
            err.append(f"{name}: contains an embedded digest")
    for base, dirs, files in os.walk(HERE):
        if "__pycache__" in dirs or any(f.endswith(".pyc") for f in files):
            err.append(f"bytecode in {os.path.relpath(base, HERE)}")
    return err


def launch(job):
    mode, name, jobs = job
    p = subprocess.run([sys.executable, *mode, os.path.join(HERE, name), "--jobs", str(jobs)],
                       capture_output=True, cwd=HERE, timeout=1800)
    return p.returncode, p.stdout, p.stderr


def usage_codes(err):
    """Exit codes of wrong command lines; each must also print a message and no traceback."""
    out = {}
    for name in (VERIFY, MUTATE, SELF):
        first = ["--check"] if name == SELF else []
        for args in (["--bogus"], ["--jobs"], ["--jobs", "x"], ["--jobs", "0"], ["--jobs", "\u00b2"], ["--jobs", "\u0663"],
                     ["extra"]):
            p = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, name), *first, *args],
                               capture_output=True, cwd=HERE)
            key = f"{name} {' '.join(first + args)}"
            out[key] = p.returncode
            if p.stdout or not p.stderr or b"Traceback" in p.stderr:
                err.append(f"usage error without a clean message: {ascii(key)}")
    return out


def positive(text):
    """A positive integer in ASCII digits, or None."""
    try:
        n = int(text) if text.isascii() and text.isdigit() else 0
    except ValueError:
        return None
    return n if n > 0 else None


def collect(jobs):
    err = gate()
    if err:
        return None, err
    codes = usage_codes(err)
    if set(codes.values()) != {2}:
        err.append(f"usage errors must exit with 2: {codes}")
    result = {"modes": {}}
    ver = [launch((m, VERIFY, jobs)) for m in MODES]
    mut = [launch((m, MUTATE, jobs)) for m in MODES]
    for mode, v, m in zip(MODES, ver, mut):
        for name, (rc, _out, e) in ((VERIFY, v), (MUTATE, m)):
            if rc or e:
                err.append(f"{name} {' '.join(mode)}: exit {rc}, stderr {len(e)} bytes")
        result["modes"][" ".join(mode)] = {
            "verifier": {"exit": v[0], "stderr_bytes": len(v[2]), "stdout_sha256": digest(v[1])},
            "mutation": {"exit": m[0], "stderr_bytes": len(m[2]), "stdout_sha256": digest(m[1])}}
    if len({v[1] for v in ver}) != 1 or len({m[1] for m in mut}) != 1:
        err.append("the output differs between interpreter modes")
    vout, mout = ver[0][1].decode().strip().split("\n"), mut[0][1].decode().strip().split("\n")
    want = f"ALL PASS: {CHECKS_EXPECTED} of {CHECKS_EXPECTED} checks, {ITEMS_EXPECTED} items; full certificate"
    if vout[-1] != want:
        err.append(f"verifier summary: {vout[-1]}")
    states = [x for x in mout if x.split(" ")[0] in ("killed", "SURVIVED", "MISATTRIBUTED", "EXCEPTION")]
    inventory = digest("\n".join(states).encode())
    if mout[-1] != "ALL KILLED" or len(states) != MUTANTS_EXPECTED or inventory != INVENTORY_EXPECTED:
        err.append(f"mutation inventory: {len(states)} mutants, digest {inventory}, {mout[-2]}")
    result.update({
        "verifier_summary": vout[-1], "mutation_summary": mout[-2], "mutation_inventory_sha256": inventory,
        "usage_exit_codes": codes, "gate": "passed",
        "files": {n: digest(read(n)) for n in (PAPER, VERIFY, MUTATE, SELF)}})
    return result, err


def sums():
    return "".join(f"{digest(read(n))}  {n}\n" for n in (PAPER, report_name(), RECEIPT, MUTATE, SELF, VERIFY)).encode()


def main(argv):
    jobs = 4 if len(argv) == 1 else positive(argv[2]) if len(argv) == 3 and argv[1] == "--jobs" else None
    if jobs is None or argv[0] not in ("--check", "--write"):
        print("usage: run_r4.py (--check | --write) [--jobs N]", file=sys.stderr)
        return 2
    result, err = collect(jobs)
    for e in err:
        print(f"FAIL {e}")
    if err:
        return 1
    data = (json.dumps(result, indent=1, sort_keys=True) + "\n").encode()
    if named(RECEIPT, data.decode()):
        print("\n".join(f"FAIL {e}" for e in named(RECEIPT, data.decode())))
        return 1
    if argv[0] == "--write":
        with open(os.path.join(HERE, RECEIPT), "wb") as f:
            f.write(data)
        with open(os.path.join(HERE, SUMS), "wb") as f:
            f.write(sums())
    elif read(RECEIPT) != data or read(SUMS) != sums():
        print("FAIL the receipt or the checksum list does not match")
        return 1
    print(result["verifier_summary"])
    print(result["mutation_summary"])
    print(f"R4 {argv[0][2:]}: {len(MODES)} modes, identical output, empty stderr; gate passed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
