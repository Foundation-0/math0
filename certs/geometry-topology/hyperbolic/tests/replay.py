"""Require byte equality in independent processes with fresh working directories."""

import ast
import hashlib
import os
import resource
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
os.environ.update(CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", WEIGHTS="0")
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"),
         ("-I", "-O", "-B", "-W", "error"))
C = [ROOT / "build/hyperbolic_cert", ROOT / "build/sanitized"]


def execute(cmd, work, data=b"", status=0):
    r = subprocess.run(cmd, cwd=work, input=data, capture_output=True)
    if r.returncode != status or r.stderr:
        raise RuntimeError(f"{cmd} returned {r.returncode}, stderr {r.stderr!r}")
    return r.stdout


def same(x, y, context):
    if x != y:
        raise RuntimeError("mismatch in " + context)


def hygiene():
    for path in ROOT.rglob("*.py"):
        for node in ast.walk(ast.parse(path.read_bytes())):
            if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                    and type(node.value) in (float, complex)):
                raise RuntimeError(f"forbidden syntax {path.name} line {node.lineno}")


def replay():
    hygiene()
    db = (ROOT / "data/catalog.txt").read_bytes()
    baseline = None
    for mode in MODES:
        with TemporaryDirectory() as folder:
            work = Path(folder)
            python = [sys.executable, *mode]
            report = execute([*python, ROOT / "tests/proof.py"], work)
            source_report = execute([*python, ROOT / "tests/source.py", "--python"], work)
            result = [report + source_report] + [(work / name).read_bytes() for name in
                                 ("regenerated", "relabelled", "negative")]
            if baseline is None:
                baseline = result
            same(result, baseline, "isolated replay")
            _, positives, reordered, negatives = result
            payload = positives + negatives
            answers = b"1\n"*positives.count(b"\n") + b"0\n"*negatives.count(b"\n")
            same(execute([*python, ROOT / "run.py", "--batch"], work, payload, 1),
                 answers, "Python line verdicts")
    expected = report.split(b"controls ")[0]
    with TemporaryDirectory() as folder:
        for exe in C:
            for catalogue in (db, reordered):
                same(execute([exe], folder, catalogue), expected, "native census")
            for broken in (b"", db[db.index(b"\n")+1:], db[:db.rindex(b"F ")],
                           b"".join(row for row in db.splitlines(True)
                                    if not row.startswith(b"V 9 10 "))):
                same(execute([exe], folder, broken, 1), b"", "missing evidence")
            same(execute([exe, "--batch"], folder, payload, 1), answers, "C line verdicts")
            same(execute([exe, "--batch"], folder, b"T 2 3 7 1", 1), b"0\n", "missing LF")
        sources = execute([sys.executable, "-I", "-B", "-W", "error",
                           ROOT / "tests/source.py", "--native"], folder)
    sys.stdout.buffer.write(report + source_report + sources)
    print(f"isolated modes={len(MODES)} report={hashlib.sha256(report).hexdigest()}")
    if resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss >= 250 * 1024:
        raise RuntimeError("resident memory limit exceeded")


if __name__ == "__main__":
    replay()
