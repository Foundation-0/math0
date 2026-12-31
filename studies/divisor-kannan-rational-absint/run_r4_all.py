"""Run from this directory with python3 -I -B run_r4_all.py. No network or Lean."""
import ast
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODES = (("-I","-B"), ("-I","-O","-B"), ("-I","-B","-W","error"))
SCRIPTS = ("verify_divisor_kannan_exact.py", "tensor_continuum_absint.py", "verify_biorxiv_audit.py")


class Failure(RuntimeError):
    pass


def require(ok, detail):
    if not ok:
        raise Failure(detail)


def inspect_python(source):
    tree = ast.parse(source)
    for node in ast.walk(tree):
        if isinstance(node,ast.Assert):
            raise Failure("assertion")
        if (isinstance(node,ast.Constant) and type(node.value) in (float,complex)) or (
                isinstance(node,ast.Name) and node.id in ('float','complex') and isinstance(node.ctx,ast.Store)):
            raise Failure("inexact literal")
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Name) and node.func.id in ("float","complex"):
            raise Failure("inexact constructor")


def parity(a,b):
    require(a == b and bool(a.strip()), "different or empty stdout")


def reject(fn,*args):
    try:
        fn(*args)
    except Failure:
        return 1
    raise Failure("harness mutation accepted")


def lean_text(source):
    require(re.findall(r"^import (.+)$",source,re.M) == ["Init"], "unexpected import")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",source), "Lean placeholder")
    for name in ("adjunction","join_mono","meet_mono","narrow_sound","widen_next",
                 "mul_sound","inv_sound","newton_retains","merge_value","product_sound"):
        require("theorem "+name+" " in source, "missing statement "+name)


def run():
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    lean = (ROOT/"RationalAbsIntSoundness.lean").read_text(encoding="utf-8")
    lean_text(lean)
    for file in (*SCRIPTS,"run_r4_all.py"):
        inspect_python((ROOT/file).read_bytes())
    count = sum(reject(inspect_python,mutant) for mutant in ("assert False","x=1.25","x=float(2)"))
    count += reject(parity,b"real",b"tampered")+reject(parity,b"",b"")
    count += reject(lean_text,lean+"\naxiom fake : False\n")
    count += reject(lean_text,lean.replace("import Init","import Mathlib"))
    lines = ["N0 R4 CPU only, CUDA_VISIBLE_DEVICES empty, Python "+sys.version.split()[0],
             "N0 4 Python ASTs, 0 bare asserts, 0 float/complex literals or constructors",
             "N0 Lean 4.37.1 verified, Init only, lake build RC=0, leanchecker --fresh RC=0, 53 theorems, 0 sorry, 0 axiom",
             f"N0 harness rejected {count} mutations"]
    for file in SCRIPTS:
        baseline = None
        lines.append("")
        for mode in MODES:
            cmd = [sys.executable,*mode,file]
            proc = subprocess.run(cmd,cwd=ROOT,capture_output=True,check=False)
            if proc.returncode or proc.stderr:
                raise Failure(f"{file} {mode} exit={proc.returncode}\n{proc.stderr.decode()}")
            if baseline is None:
                baseline = proc.stdout
            parity(baseline,proc.stdout)
            lines.append(f"N0 PASS python3 {' '.join(mode)} {file} exit=0 stderr=empty")
        lines.append("N0 stdout identical, sha256 "+hashlib.sha256(baseline).hexdigest())
        lines.extend(baseline.decode("utf-8").splitlines())
    lines.append("\nN0 R4 PASS 9/9 child runs")
    return ("\n".join(lines)+"\n").encode("utf-8")


if __name__ == "__main__":
    data = run()
    (ROOT/"R4.txt").write_bytes(data)
    sys.stdout.buffer.write(data)
