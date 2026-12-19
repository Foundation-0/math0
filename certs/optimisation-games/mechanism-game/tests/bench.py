"""Measure whole-command wall time and per-process peak RSS on Linux."""

from fractions import Fraction
import hashlib
import os
from pathlib import Path
import subprocess
import sys


def require(ok, error):
    if not ok:
        raise ValueError(error)


os.chdir(Path(__file__).resolve().parents[1])
require(sys.platform.startswith("linux"), "ru_maxrss units require Linux")
os.environ.update(OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
corpus = "corpus/examples.cert"
expected = hashlib.sha256(Path(corpus).read_bytes()).hexdigest().encode() + b"\n"
commands = {
    "Python": ["python3", "-I", "-B", "python/verify.py", corpus],
    "C": ["build/verify", corpus],
}


def trial(command):
    run = subprocess.run(["build/measure", *command], check=True, capture_output=True)
    digest, measures = run.stdout.splitlines(keepends=True)
    require(digest == expected and not run.stderr, "verification failed")
    duration, rss = map(int, measures.split())
    require(0 < rss < 250 * 1024, "peak RSS out of range")
    return duration, rss


wall = {language: [] for language in commands}
peak = {language: 0 for language in commands}
for iteration in range(4):
    for name, cmd in commands.items():
        ns, rss = trial(cmd)
        if iteration:
            wall[name].append(ns)
        peak[name] = max(peak[name], rss)
median = {language: sorted(times)[1] for language, times in wall.items()}
for name in commands:
    print(f"{name} wall ns {wall[name]}, median {median[name]}, peak RSS {peak[name]} KiB")
speed = Fraction(median["Python"], median["C"])
print(f"median speedup {speed}x (nearest integer {round(speed)}x), peak RSS {max(peak.values())} KiB")
