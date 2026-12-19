"""Run verifier subprocesses and distinguish diagnostic rejections from crashes."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
BUILD = ROOT / "build"
CORPUS = Path("certs/extremal.txt")
DATA = CORPUS.read_bytes()
DIGEST = hashlib.sha256(DATA).hexdigest().encode("ascii") + b"\n"
PYTHON = [sys.executable, "-I", "-B", "-W", "error"]
PY_VERIFY = [*PYTHON, "python/verify.py"]
C_VERIFY = ["build/verify", "build/verify-san"]
os.environ.update(TMPDIR=str(BUILD), OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")


def run(command, *, expected=None, reject=False, data=None):
    result = subprocess.run(command, input=data, capture_output=True, check=False)
    err = result.stderr
    if reject:
        ok = (result.returncode == 1 and not result.stdout and
              err.startswith(b"rejected: ") and err.count(b"\n") == 1)
    else:
        ok = result.returncode == 0 and not err and result.stdout == expected
    if not ok:
        raise ValueError(f"{command} status={result.returncode} "
                         f"stdout={result.stdout[:160]!r} stderr={err[:1000]!r}")
    return result
