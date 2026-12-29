"""Isolated deterministic replay and source checks."""
import ast
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys


BASE = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def audit(text):
    for node in ast.walk(ast.parse(text)):
        if isinstance(node, (ast.Assert, ast.Div)):
            raise ValueError("unconditional check or exact division required")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise ValueError("inexact literal")
        if isinstance(node, ast.Call) and getattr(node.func, "id", "") in ("float", "complex"):
            raise ValueError("inexact constructor")


def lean_audit(text):
    if re.findall(r"^import\s+(.+)$", text, re.M) != ["Init"]:
        raise ValueError("import list")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", text):
        raise ValueError("unexpected declaration or proof escape")


def main():
    verifier, = BASE.glob("verify_*_exact.py")
    for path in (verifier, Path(__file__)):
        audit(path.read_text(encoding="utf8"))
    src = BASE.joinpath("ShtukaTensorBedrock.lean").read_text(encoding="utf8")
    lean_audit(src)
    for test in ("assert True", "v = 1 / 2", "v = 1.0", "v = 2j", "v = float(2)"):
        try:
            audit(test)
        except ValueError:
            continue
        raise ValueError("source check failed")
    for test in ("import Std", "axiom hidden : False", "example : True := by sorry"):
        try:
            lean_audit("import Init\n" + test)
        except ValueError:
            continue
        raise ValueError("proof check failed")
    env = dict(os.environ, OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="",
               OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
    receipts = []
    for flags in MODES:
        p = subprocess.run([sys.executable, *flags, verifier.name], cwd=BASE,
                           env=env, capture_output=True, check=False)
        if p.returncode or p.stderr or not p.stdout.startswith(b"split algebra,") or not re.search(
                rb"\nPASS \| rejected mutations = [1-9][0-9]*\n\Z", p.stdout):
            raise RuntimeError((p.stdout + p.stderr).decode())
        receipts.append(p.stdout)
    if len(set(receipts)) != 1:
        raise ValueError("different verifier output")
    lines = ["Init only | source checks passed | 8 harness mutations rejected",
             "Proof source SHA256 " + hashlib.sha256(src.encode()).hexdigest(),
             "Verifier source SHA256 " + hashlib.sha256(verifier.read_bytes()).hexdigest()]
    for flags,data in zip(MODES,receipts):
        lines.append(" ".join(flags) + " | stdout SHA256 " + hashlib.sha256(data).hexdigest())
    lines.extend([receipts[0].decode().rstrip(), "PASS | three byte-identical runs | empty stderr"])
    result = ("\n".join(lines) + "\n").encode()
    BASE.joinpath("R4.txt").write_bytes(result)
    sys.stdout.buffer.write(result)


if __name__ == "__main__":
    main()
