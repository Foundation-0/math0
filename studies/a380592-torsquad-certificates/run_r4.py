"""Byte-compare three isolated verifier runs. Timings are external to stdout."""

import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))


def main():
    os.environ.update(
        CUDA_VISIBLE_DEVICES="", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1"
    )
    for folder in (
        HERE,
        HERE / "inventory",
        HERE / "hunt",
        HERE / "tournament",
        HERE / "targeted",
    ):
        for path in folder.glob("*.py"):
            if any(
                isinstance(node, ast.Assert)
                for node in ast.walk(ast.parse(path.read_bytes()))
            ):
                raise ValueError(f"optimization-sensitive assertion in {path}")
    outputs = []
    log = []
    for mode in MODES:
        begin = time.monotonic_ns()
        data = subprocess.check_output(
            [sys.executable, *mode, HERE / "verify_a380592_exact.py"], cwd=HERE
        )
        line = f"{' '.join(mode)} elapsed_ns={time.monotonic_ns() - begin} bytes={len(data)} stdout_sha256={hashlib.sha256(data).hexdigest()}"
        print(line, flush=True)
        log.append(line)
        outputs.append(data)
    if len(set(outputs)) != 1 or not outputs[0].endswith(b"PASS\n"):
        raise ValueError("verifier stdout failure")
    (HERE / "R4.txt").write_bytes(outputs[0])
    (HERE / "logs/r4.txt").write_text("\n".join(log) + "\n")


if __name__ == "__main__":
    main()
