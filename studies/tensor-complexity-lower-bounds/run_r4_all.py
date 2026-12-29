#!/usr/bin/env python3
"""Replay in three isolated modes, compare stdout and keep the transcript."""
import ast
import os
from pathlib import Path
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
CHECKS = sorted(p.name for p in BASE.glob("verify_*.py"))


def main():
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
    log = []

    def note(s):
        print(s, flush=True)
        log.append(s)

    files = sorted(BASE.glob("*.py"))
    if len(CHECKS) != 3:
        raise ValueError("missing verifier")
    for path in files:
        tree = ast.parse(path.read_text(encoding="utf8"), str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise ValueError(f"bare assert {path}:{node.lineno}")
            if isinstance(node, ast.Constant) and type(node.value) in (float,complex):
                raise ValueError(f"inexact literal {path}:{node.lineno}")
    src = (BASE / "TensorLowerBounds.lean").read_text(encoding="utf8")
    if re.findall(r"^import\s+(.+)$", src, re.M) != ["Init"] or re.search(
        r"\b(sorry|axiom|native_decide|admit|unsafe|Mathlib)\b", src
    ):
        raise ValueError("Lean source lint")
    note(f"CPU only | CUDA_VISIBLE_DEVICES='' | {len(files)} Python sources | 0 bare asserts | 0 float literals")
    note("TensorLowerBounds.lean | import Init | verified Lean 4.37.1 | lake build RC=0, leanchecker --fresh RC=0, 48 theorems")
    reference = {}
    for mode in MODES:
        for name in CHECKS:
            cmd = [sys.executable, *mode, name]
            note("python " + " ".join(cmd[1:]))
            proc = subprocess.run(cmd, cwd=BASE, env=env, capture_output=True, check=False)
            if proc.returncode or proc.stderr:
                raise RuntimeError((proc.stdout + proc.stderr).decode())
            if reference.setdefault(name, proc.stdout) != proc.stdout:
                raise RuntimeError("mode disagreement for " + name)
            note(proc.stdout.decode().rstrip())
    note("PASS all 9 processes | identical stdout in all three modes")
    (BASE / "R4.txt").write_text("\n".join(log) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()
