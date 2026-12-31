"""Run the standalone certificates with isolated Python and fresh Lean replay."""
import ast
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
MODULE = "HighDimDivisorTower"
VERIFIERS = ("verify_divisor_tower.py", "verify_conjecture_strike.py")
DOCS = ("README.md", "FINDINGS.md", "open_conjectures_triage.md",
        "divisor_tower.md", "matrix_bounds.md")
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1",
           OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", LEAN_NUM_THREADS="2")


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def files():
    inventory = set(DOCS) | set(VERIFIERS) | {"run_all.py", MODULE+".lean"}
    seen = set()
    for line in (HERE/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        name = name.lstrip("./")
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest, name)
        if name in inventory:
            require(name not in seen, ("duplicate manifest entry", name))
            seen.add(name)
    require(seen == inventory, ("missing", inventory-seen))
    for name in (*VERIFIERS, "run_all.py"):
        tree = ast.parse((HERE/name).read_text(encoding="utf-8"))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), name)
    findings = (HERE/"FINDINGS.md").read_text(encoding="utf-8").splitlines()
    require(len(findings) <= 42, "findings length")
    triage = (HERE/"open_conjectures_triage.md").read_text(encoding="utf-8")
    numbers = re.findall(r"^\| \[(\d+)\]\(", triage, re.MULTILINE)
    require(list(map(int,numbers)) == list(range(1,27)), "source order")
    print("PASS SHA256SUMS and source checks", flush=True)


def binary(name):
    local = Path.home()/".local"/"bin"/name
    if local.is_file():
        return str(local)
    found = shutil.which(name)
    require(found, ("missing executable", name))
    return found


def replay():
    source = HERE/(MODULE+".lean")
    code = source.read_text(encoding="utf-8")
    require(not re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b", code),
            "unexpected Lean declaration or proof shortcut")
    with tempfile.TemporaryDirectory(prefix="divisor-lean-") as tmp:
        shutil.copyfile(source, Path(tmp)/source.name)
        env = dict(ENV, LEAN_PATH=tmp)
        proc = subprocess.run([binary("lean"), "-j2", "-o", MODULE+".olean", source.name],
                              cwd=tmp, env=env, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        reports = re.findall(r"depends on axioms: \[([^\]]*)\]", proc.stdout)
        require(len(reports) == code.count("#print axioms") >= 9, "Lean reports")
        for report in reports:
            require(set(report.split(", ")) <= {"propext","Classical.choice","Quot.sound"},
                    ("axiom report",report))
        subprocess.run([binary("leanchecker"), "--fresh", "-v", MODULE],
                       cwd=tmp, env=env, check=True)
    print("PASS Lean fresh kernel replay", flush=True)


def main():
    files()
    for name in VERIFIERS:
        for flags in (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error")):
            print(name, *flags, flush=True)
            subprocess.run([sys.executable,*flags,name],cwd=HERE,env=ENV,check=True)
    gate = Path.home()/"Projects"/"expedition"/"scripts"/"verify_apros_gate.py"
    if gate.is_file():
        subprocess.run([sys.executable,"-I","-B",str(gate),"--dupes","--strict",*DOCS],
                       cwd=HERE,env=ENV,check=True)
    else:
        print("External prose checker unavailable. Skipping prose check.",flush=True)
    replay()
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
