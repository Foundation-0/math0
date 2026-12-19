"""Linux whole-process wall time and peak resident memory, including startup."""

from fractions import Fraction
from hashlib import sha256
import os
from pathlib import Path
import sys
import subprocess


def run(cmd, expected):
    result = subprocess.run([".build/measure", *cmd], capture_output=True, check=True)
    digest, stats = result.stdout.splitlines(keepends=True)
    elapsed, peak = map(int, stats.split())
    if result.stderr or digest != expected or elapsed <= 0:
        raise ValueError("benchmark verification failed")
    if not 0 < peak < 250 * 1024:
        raise ValueError("peak memory outside budget")
    return elapsed, peak


def main():
    os.environ.update(OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
    expected = sha256(Path("certs/corpus.txt").read_bytes()).hexdigest().encode() + b"\n"
    commands = {
        "python": [sys.executable, "-I", "-B", "python/verify.py"],
        "C": [".build/verify"],
    }
    samples = {name: [] for name in commands}
    peaks = {name: 0 for name in commands}
    for i in range(4):
        for name, cmd in commands.items():
            ns, rss = run(cmd, expected)
            peaks[name] = max(peaks[name], rss)
            if i:
                samples[name].append(ns)
    medians = {k: sorted(v)[1] for k, v in samples.items()}
    for name in commands:
        print(name, "runs_ns", *samples[name], "median_ns", medians[name],
              "peak_KiB", peaks[name])
    ratio = Fraction(medians["python"], medians["C"])
    print("C speedup", ratio, "times, rounded to", round(ratio), "times")


if __name__ == "__main__":
    main()
