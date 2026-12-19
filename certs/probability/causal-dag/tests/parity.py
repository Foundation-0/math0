"""The digest commits to the input, including the final line feed."""

import hashlib
from pathlib import Path
import subprocess
import sys


PYTHON = [sys.executable, "-I"]
STRICT = [*PYTHON, "-O", "-B", "-W", "error"]
COMMANDS = [
    [*PYTHON, "-B", "python/verify.py"],
    [*PYTHON, "-O", "-B", "python/verify.py"],
    [*PYTHON, "-B", "-W", "error", "python/verify.py"],
    [*STRICT, "python/verify.py"],
    [".build/verify"], [".build/verify-san"],
]
CORPUS = Path("certs/corpus.txt")


def check(command, path, accept):
    result = subprocess.run([*command, str(path)], capture_output=True)
    if accept:
        digest = hashlib.sha256(path.read_bytes()).hexdigest().encode() + b"\n"
        ok = (result.returncode == 0 and result.stdout == digest and not result.stderr)
    else:
        ok = (result.returncode == 1 and not result.stdout and
              result.stderr.startswith(b"rejected - ") and result.stderr.count(b"\n") == 1)
    if not ok:
        raise ValueError(f"{command} expected acceptance={accept} for {path.name}, "
                         f"got {result.returncode} {result.stdout!r} {result.stderr!r}")


def main():
    data = CORPUS.read_bytes()
    if data.count(b"\n") != 43:
        raise ValueError("incomplete inventory")
    for cmd in COMMANDS:
        check(cmd, CORPUS, True)
    print("43 records, six identical outputs", hashlib.sha256(data).hexdigest())

    # A rotated directed cycle, a second valid topological order, and
    # a lower dual shifted by the redundant block-sum equation.
    altered = data.replace(b"CYCLE 3 0 1 2", b"CYCLE 3 2 0 1")
    altered = altered.replace(b"fork_open 3 0 1 1 DAG 0 1 2", b"fork_open 3 0 1 1 DAG 0 2 1")
    altered = altered.replace(b"1/20 1 -1 -1 0 -1 0 -1 0 1/4", b"1/20 2 0 0 1 -2 -1 -2 -1 1/4")
    if sum(a != b for a, b in zip(data.splitlines(), altered.splitlines(), strict=True)) != 3:
        raise ValueError("alternative proofs missing")
    alternate = Path(".build/alternate.txt")
    alternate.write_bytes(altered)
    for cmd in COMMANDS:
        check(cmd, alternate, True)
    print("three alternative witnesses accepted in all six modes")


if __name__ == "__main__":
    main()
