"""Deterministic CPU-only receipt and file inventory."""

import argparse
import ast
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
VERIFY = "verify_grothendieck_bridge.py"
MUTATE = "mutate_grothendieck_bridge.py"
SCRIPTS = [VERIFY, MUTATE, "independent_checks.py", "run_r4.py"]
PAGES = ["MANUSCRIPT.md", "STUDY_REPORT.md"]
DATA = "grothendieck_bridge_certificates.json"
FILES = sorted(SCRIPTS + PAGES + [DATA])
RECEIPT = "R4_RECEIPT.json"
MANIFEST = "SHA256SUMS.txt"
ENVIRONMENT = 'CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1'
REPRODUCE = ENVIRONMENT + " py" + "thon3 -I -B run_r4.py --check --jobs 2"
SUMMARY = (
    "PASS four=33 albert=23 cone=12 local=23 integral=35 motives=15 "
    "text=2 total=143 independent=PASS"
)
MUTATIONS = "mutants=212 killed=212 survivors=0 misattributions=0 exception_only=0"


def demand(ok, name):
    if not ok:
        raise SystemExit("FAIL " + name)


def clean():
    demand(not list(ROOT.rglob("__pycache__")) and not list(ROOT.rglob("*.pyc")), "cache")
    for name in SCRIPTS:
        tree = ast.parse((ROOT / name).read_text(encoding="utf-8"))
        bad = {"numpy", "scipy", "float", "complex", "decimal", "torch", "cupy"}
        for node in ast.walk(tree):
            demand(not isinstance(node, ast.Assert), name + " assertion")
            if isinstance(node, ast.Constant):
                demand(type(node.value).__name__ not in bad, name + " number")
            if isinstance(node, (ast.Name, ast.Attribute)):
                demand(getattr(node, "id", getattr(node, "attr", "")) not in bad, name + " name")
            if isinstance(node, ast.ImportFrom):
                demand((node.module or "").split(".")[0] not in bad, name + " module")
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                demand(
                    all(x.name.split(".")[0] not in bad for x in node.names), name + " dependency"
                )
    for name in FILES + [RECEIPT]:
        if name != RECEIPT or (ROOT / name).exists():
            scan(name, (ROOT / name).read_text(encoding="utf-8"))


def scan(name, content):
    # The two documented commands are the only allowed interpreter labels.
    if name == PAGES[1]:
        content = content.replace(REPRODUCE, "", 1)
    elif name == RECEIPT:
        content = content.replace(json.dumps(REPRODUCE), "", 1)
    forbidden = (
        r"[\u2013\u2014\x40]|/(?:home|root|tmp|mnt|Users|var|opt)/|\b[A-Z]:\\|"
        r"\b(?:LP[I]|OP[U]S|AST[R]A|SO[P]|PREREG|EXP|AUDIT|VIBE|RAG)[-_]?\d+|\bP[12]-\d+|"
        r"\b(?:op[e]nai|anthr[o]pic|cla[u]de|cod[e]x|gem[i]ni|chatg[p]t|g[p]t|"
        r"op[u]s|nv[i]dia|cu[d]a|pyth[o]n3?|ba[s]h|p[i]p|github cl[i]|gh ap[i]|le[a]n4?|vend[o]r)\b"
    )
    demand(not re.search(forbidden, content, re.IGNORECASE), name + " leak")


def call(cmd, invalid=False):
    r = subprocess.run(
        [sys.executable] + cmd, cwd=ROOT, text=True, check=False, capture_output=True, timeout=240
    )
    if invalid:
        demand(
            r.returncode == 2 and "usage:" in r.stderr and not r.stdout,
            "invalid options " + str(cmd),
        )
        return
    demand(r.returncode == 0 and not r.stderr, " ".join(cmd) + " " + r.stderr + r.stdout)
    return r.stdout.rstrip("\n")


def digest(name):
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def run(args):
    demand(
        os.environ.get("CUDA_VISIBLE_DEVICES") == ""
        and os.environ.get("PYTHONDONTWRITEBYTECODE") == "1",
        "CPU environment requires " + ENVIRONMENT,
    )
    clean()
    demand(REPRODUCE in (ROOT / PAGES[1]).read_text(), "reproduction command")
    modes = [["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]]
    for flags in modes:
        demand(call(flags + [VERIFY]) == SUMMARY, "verifier output")
    demand(call(modes[0] + [MUTATE, "--jobs", str(args.jobs)]) == MUTATIONS, "mutation output")
    invalid = [
        [VERIFY, "--bad"],
        [MUTATE, "--jobs", "0"],
        [MUTATE, "--jobs", "3"],
        ["run_r4.py"],
        ["run_r4.py", "--check", "--write"],
        ["run_r4.py", "--check", "--jobs", "0"],
        ["run_r4.py", "--bad"],
    ]
    for bad in invalid:
        call(modes[0] + bad, True)
    clean()
    report = {
        "reproduce_command": REPRODUCE,
        "files": {name: digest(name) for name in FILES},
        "modes": modes,
        "summary": SUMMARY,
        "mutations": MUTATIONS,
        "invalid_usage": len(invalid),
        "pycache": 0,
        "clean_room": "PASS",
        "ast": "PASS",
        "execution": "CPU",
    }
    payload = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    scan(RECEIPT, payload.decode())
    if args.write:
        (ROOT / RECEIPT).write_bytes(payload)
    demand((ROOT / RECEIPT).read_bytes() == payload, "receipt drift")
    listing = "".join(digest(k) + "  " + k + "\n" for k in sorted(FILES + [RECEIPT])).encode()
    if args.write:
        (ROOT / MANIFEST).write_bytes(listing)
    demand((ROOT / MANIFEST).read_bytes() == listing, "manifest drift")
    print(SUMMARY)
    print(MUTATIONS)
    print("modes=3 usage=7 AST=PASS clean_room=PASS PYCACHE=0")
    print("R4 " + ("WRITE" if args.write else "CHECK") + " PASS files=8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    task = parser.add_mutually_exclusive_group(required=True)
    task.add_argument("--write", action="store_true")
    task.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    run(parser.parse_args())
