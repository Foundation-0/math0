"""Measure full-process verification on Linux, including startup and hashing."""

import subprocess
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import CORPUS, DIGEST


def sample(command):
    measured = subprocess.run(["build/measure", *command], capture_output=True, check=True)
    digest, timing = measured.stdout.splitlines()
    if measured.stderr or digest != DIGEST.strip():
        raise ValueError(f"benchmark verification failed for {command[0]}")
    elapsed, peak = map(int, timing.split())
    if elapsed <= 0 or not 0 < peak < 250 * 1024:
        raise ValueError("invalid wall time or peak RSS outside the required range")
    return elapsed, peak


def main():
    if sys.platform != "linux":
        raise ValueError("benchmark requires Linux wait4 RSS in KiB")
    commands = {
        "Python": [sys.executable, "-I", "-B", "python/verify.py", str(CORPUS)],
        "C": ["build/verify", str(CORPUS)],
    }
    times = {key: [] for key in commands}
    rss = {key: 0 for key in commands}
    for iteration in range(4):
        for key, command in commands.items():
            ns, peak = sample(command)
            rss[key] = max(rss[key], peak)
            if iteration:
                times[key].append(ns)
    medians = {key: sorted(values)[1] for key, values in times.items()}
    for key, median in medians.items():
        print(f"{key} runs_ns={times[key]} median_ns={median} peak_KiB={rss[key]}")
    py, c = medians["Python"], medians["C"]
    print(f"C speedup={py}/{c} times  nearest_whole={(py + c // 2) // c}x")


if __name__ == "__main__":
    main()
