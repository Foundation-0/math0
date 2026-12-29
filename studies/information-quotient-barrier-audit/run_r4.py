"""Require byte parity in three isolated processes. No concurrent workers."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
env = dict(
    os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", CUDA_VISIBLE_DEVICES=""
)
outputs = []
(verifier,) = root.glob("verify_*_exact.py")
for options in ([], ["-O"], ["-W", "error"]):
    run = subprocess.run(
        [sys.executable, "-I", "-B", *options, verifier.name],
        cwd=root,
        env=env,
        capture_output=True,
        check=False,
    )
    if run.returncode or run.stderr or not run.stdout.endswith(b"PASS\n"):
        sys.stderr.buffer.write(run.stderr + run.stdout)
        raise SystemExit("replay failed")
    outputs.append(run.stdout)
if len(set(outputs)) != 1:
    raise SystemExit("replay mismatch")
receipt = (
    outputs[0]
    + b"Three isolated modes agree. Output SHA256 "
    + hashlib.sha256(outputs[0]).hexdigest().encode()
    + b"\n"
)
if root.joinpath("R4.txt").exists() and root.joinpath("R4.txt").read_bytes() != receipt:
    raise SystemExit("stored transcript mismatch")
sys.stdout.buffer.write(receipt)
