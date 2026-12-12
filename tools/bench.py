"""Median elapsed nanoseconds for independent, single-proof CLI invocations."""

from pathlib import Path
from resource import RUSAGE_CHILDREN, getrusage
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]


def measure(args):
    samples = []
    for _ in range(7):
        start = perf_counter_ns()
        run = subprocess.run([*args, "data/proof.txt"], cwd=ROOT, capture_output=True, check=True)
        samples.append(perf_counter_ns() - start)
        if run.stdout != b"OK\n" or run.stderr:
            raise RuntimeError("unexpected verifier output")
    return sorted(samples)[3]


py = measure([sys.executable, "-I", "-B", "run.py", "check"])
native = measure(["build/galois_cert"])
print(f"median of seven fresh processes, Python {py} ns, C {native} ns")
print(f"Python/C elapsed ratio {py}/{native}, peak child RSS {getrusage(RUSAGE_CHILDREN).ru_maxrss} KiB")
