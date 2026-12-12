"""Inject arithmetic faults in disposable copies. Only specific failures count."""

import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]

# Each site must match exactly once. A syntax error or incidental crash fails the test.
PYTHON = [
    ("identities.py", "det(*second)*det(*rays)", "det(*second)*-det(*rays)",
     "ArithmeticError: identity failed: Desargues"),
    ("identities.py", "x[j]*y[j]-x[i]*y[i]", "x[j]*y[j]+x[i]*y[i]",
     "ArithmeticError: identity failed: Pappus meet"),
    ("identities.py", "(1-t, 1)", "(1+t, 1)",
     "ArithmeticError: identity failed: unique rational function"),
    ("verify.py", "bc[i]*ad[i]", "-bc[i]*ad[i]", "Invalid: boundary ratio"),
    ("conics.py", "(1, t, t * t)", "(1, t, t * t * t)",
     "InvalidCertificate: Pascal polynomial"),
    ("conics.py", "(t * t, -2 * t, 1)", "(t * t * t, -2 * t, 1)",
     "InvalidCertificate: Brianchon polynomial"),
    ("obstructions.py", "b*y - c*x", "b*y + c*x", "Invalid: commutator"),
    ("obstructions.py", "polynomial ^ 7", "polynomial ^ 6", "Invalid: field inverses"),
]
NATIVE = [
    ("a.y*b.z - a.z*b.y", "a.y*b.z + a.z*b.y"),
    ("r->num[i]*r->hden[i] -", "r->num[i]*r->hden[i] +"),
]


def mutate(source, destination, old, new):
    original = source.read_text(encoding="utf-8")
    if original.count(old) != 1:
        raise RuntimeError(f"ambiguous or missing mutation site in {source.name}: {old}")
    destination.write_text(original.replace(old, new), encoding="utf-8")


def expect_failure(command, message, directory):
    result = subprocess.run(command, cwd=directory, capture_output=True, text=True, timeout=30)
    if result.returncode != 1 or message not in result.stderr:
        raise RuntimeError(f"expected {message}, got exit {result.returncode}: {result.stderr}")


def python_faults(temp):
    shutil.copytree(ROOT / "data", temp / "data")
    flags = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags += ["-W", "error"]
    for name, old, new, diagnostic in PYTHON:
        mutate(ROOT / name, temp / name, old, new)
        expect_failure([*flags, name], diagnostic, temp)
    print(f"Python arithmetic mutants rejected={len(PYTHON)}")


def native_faults(temp):
    directory = ROOT / "native"
    source = directory / "scalar.c"
    copies = [p for p in sorted(directory.glob("*.c")) if p != source]
    cc = shlex.split(os.environ.get("CC", "cc"))
    for old, new in NATIVE:
        mutant = temp / "scalar.c"
        mutate(source, mutant, old, new)
        subprocess.run([*cc, "-std=c11", "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                        "-O1", "-I", directory, mutant, *copies, "-o", temp / "mutant"],
                       cwd=temp, check=True)
        expect_failure([temp / "mutant"], "native check failed: identity failed", temp)
    print(f"Native arithmetic mutants rejected={len(NATIVE)}")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        if sys.argv[1:] == ["--native"]:
            native_faults(Path(folder))
        elif len(sys.argv) == 1:
            python_faults(Path(folder))
        else:
            raise SystemExit("usage: faults.py [--native]")
