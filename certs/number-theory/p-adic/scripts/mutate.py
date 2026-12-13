"""Run rejection tests and compile isolated mutant copies inside build/."""

import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from cases import challenges, malformed
from mutations import EDITS

PYTHON = ["python3", "-I", "-O", "-B", "-W", "error"]
CFLAGS = ["-std=c11", "-O1", "-Wall", "-Wextra", "-Werror", "-fsanitize=address,undefined",
          "-fno-omit-frame-pointer", "-fno-pie", "-no-pie"]
CORPUS = ROOT / "data/certificates.jsonl"


def exercise(command, path, accept, name):
    proc = subprocess.run([*command, str(path)], capture_output=True, timeout=30)
    if accept:
        expected = (hashlib.sha256(path.read_bytes()).hexdigest() + "\n").encode()
        ok = proc.returncode == 0 and not proc.stderr and proc.stdout == expected
    else:
        ok = (proc.returncode == 1 and not proc.stdout and proc.stderr.count(b"\n") == 1
              and proc.stderr.startswith(b"invalid certificate on line "))
    if not ok:
        raise ValueError(f"{name} on {command} expected accept={accept}, "
                         f"status {proc.returncode}, {proc.stdout!r}, {proc.stderr!r}")


def compile_mutant(path, work):
    target = work / "mutated-verifier"
    subprocess.run([os.environ.get("CC", "cc"), *CFLAGS, str(path / "verify.c"),
                    "-o", str(target)], check=True, timeout=90)
    return [str(target)]


def source_edits(work, negative):
    for lang, ext in (("python", ".py"), ("c", ".h")):
        folder = work / lang
        shutil.copytree(ROOT / lang, folder)
        for module, label, py, c, challenge in EDITS:
            old, new = py if lang == "python" else c
            path = folder / (module + ext)
            src = path.read_text()
            if src.count(old) != 1 or old == new:
                raise ValueError(f"stale mutation in {path}: {label}")
            path.write_text(src.replace(old, new))
            cmd = ([*PYTHON, str(folder / "verify.py")] if lang == "python"
                   else compile_mutant(folder, work))
            exercise(cmd, negative[challenge] if challenge else CORPUS, bool(challenge), label)
            path.write_text(src)
            print(f"killed {lang} {label}", flush=True)


def arithmetic_limits():
    for case in ("valid", "sum", "difference", "product", "positive", "negative"):
        p = subprocess.run([str(ROOT / "build/limits-san"), case], capture_output=True, timeout=10)
        expected = (0, b"") if case == "valid" else (1, b"invalid certificate on line 0\n")
        if p.stdout or (p.returncode, p.stderr) != expected:
            raise ValueError(f"arithmetic guard failure for {case}: {p}")
    print("C arithmetic passed signed extrema and five overflow rejections", flush=True)


def audit(work):
    arithmetic_limits()
    cases = challenges(CORPUS.read_bytes())
    syntax = malformed()
    tests = cases | syntax
    if len(set(tests.values())) != len(cases) + len(syntax):
        raise ValueError("duplicate mutation")
    negative = {}
    for i, (name, raw) in enumerate(tests.items()):
        negative[name] = work / f"case-{i}.jsonl"
        negative[name].write_bytes(raw)
    for cmd in ([*PYTHON, str(ROOT / "python/verify.py")], [str(ROOT / "build/verify")],
                [str(ROOT / "build/verify-san")]):
        exercise(cmd, CORPUS, True, "original")
        for name, path in negative.items():
            exercise(cmd, path, False, name)
        print(f"{cmd[-1]} rejected {len(cases)} record and {len(syntax)} syntax mutants", flush=True)
    source_edits(work, negative)
    total = len(tests) + 2 * len(EDITS)
    print(f"record={len(cases)} syntax={len(syntax)} Python={len(EDITS)} C={len(EDITS)} "
          f"killed={total}/{total} (100%) sanitizer_errors=0")


if __name__ == "__main__":
    temp = ROOT / "build/tmp"
    temp.mkdir(parents=True, exist_ok=True)
    os.environ.update(TMPDIR=str(temp), ASAN_OPTIONS="detect_leaks=1:halt_on_error=1",
                      UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    with tempfile.TemporaryDirectory(dir=temp) as scratch:
        audit(Path(scratch))
