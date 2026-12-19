"""Linux fresh-process timings. Neither timings nor memory enter the catalogue."""

from pathlib import Path
import resource
import subprocess
import sys
from time import monotonic_ns

ROOT = Path(__file__).resolve().parents[1]


def bench():
    expected = (ROOT / "examples/catalogue.txt").read_bytes()
    programs = {
        "Python": [sys.executable, "-I", "-B", ROOT / "cert.py"],
        "C optimized": [ROOT / "build/matroid_cert"],
        "C sanitized": [ROOT / "build/sanitized"],
    }
    samples = {label: [] for label in programs}
    for _ in range(5):
        for label, cmd in programs.items():
            start = monotonic_ns()
            result = subprocess.run(cmd, capture_output=True, check=True)
            samples[label].append(monotonic_ns() - start)
            if result.stdout != expected or result.stderr:
                raise ValueError(f"{label} replay mismatch")
    for name, times in samples.items():
        print(name, "median ns", sorted(times)[2], "range", min(times), max(times))
    print("peak child RSS KiB", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == "__main__":
    bench()
