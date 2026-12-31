"""Replay the exact calculations from this directory and report stdout digests."""
import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys


PROGRAMS = ("smk_relational_engine.py", "verify_smk_independent.py",
            "trace_class_depth.py", "verify_cyclotomic_depth.py")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def check(test, *detail):
    if not test:
        raise RuntimeError(detail)


def audit(path):
    for node in ast.walk(ast.parse(path.read_bytes(), filename=path.name)):
        if isinstance(node, ast.Import):
            modules = [x.name for x in node.names]
        elif isinstance(node, ast.ImportFrom):
            check(node.level == 0, path, "relative import")
            modules = [node.module]
        else:
            modules = []
        for name in modules:
            check(name.split(".")[0] in sys.stdlib_module_names, path, name)
        check(not isinstance(node, ast.Assert), path, "bare assertion")
        if isinstance(node, ast.AugAssign):
            check(not isinstance(node.op, ast.Div), path, "inexact assignment")
        if isinstance(node, ast.Constant):
            check(not isinstance(node.value, (float, complex)), path, node.lineno)
        if isinstance(node, ast.Name):
            check(node.id not in {"float", "complex", "exec", "eval", "__import__"},
                  path, node.lineno)


def replay(name):
    path = Path(__file__).resolve().parent / name
    audit(path)
    output = None
    env = dict(os.environ, PYCACHE="0", PYTHONDONTWRITEBYTECODE="1")
    for flags in MODES:
        run = subprocess.run([sys.executable, *flags, path.name], cwd=path.parent,
                             capture_output=True, env=env, check=False)
        check(run.returncode == 0 and run.stdout and not run.stderr,
              name, flags, run.returncode, run.stderr)
        check(output is None or run.stdout == output, name, "mode mismatch", flags)
        output = run.stdout
    print(name, hashlib.sha256(output).hexdigest(), flush=True)
    return output


def main():
    for name in PROGRAMS:
        replay(name)
    root = Path(__file__).resolve().parent
    check(not (root / "__pycache__").exists() and not list(root.glob("*.pyc")), "cache")
    print("PASS 3 modes, byte-identical stdout per program, zero stderr, no bytecode")


if __name__ == "__main__":
    main()

