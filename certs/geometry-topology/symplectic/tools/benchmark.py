"""Median warm-cache process latency. Timing never enters a certificate."""

from pathlib import Path
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]


def main():
    data = (ROOT / "certificates/examples.sc").read_bytes()
    commands = ([sys.executable, "-I", "-B", "run.py", "verify", "-"], ["build/verify"])
    durations = [[], []]
    baseline = None
    for trial in range(4):
        for i in ((0, 1) if trial % 2 else (1, 0)):
            start = perf_counter_ns()
            proc = subprocess.run(commands[i], input=data, capture_output=True, cwd=ROOT, check=True)
            elapsed = perf_counter_ns() - start
            if baseline is None:
                baseline = proc.stdout
            if proc.stderr or not proc.stdout or proc.stdout != baseline:
                raise RuntimeError("benchmark correctness")
            if trial:
                durations[i].append(elapsed)
    py, c = (sorted(times)[1] for times in durations)
    ratio = py*100//c
    print(f"median of 3 in ns, Python={py} C={c} ratio={ratio//100}.{ratio%100:02d}x")


if __name__ == "__main__":
    main()
