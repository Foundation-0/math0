"""Linux process wall time in ns and peak RSS in KiB, including startup."""

import hashlib
import os
from pathlib import Path
from statistics import median
from time import perf_counter_ns


ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
os.environ.update(OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
EXPECTED = (hashlib.sha256(Path("data/certificates.jsonl").read_bytes()).hexdigest() + "\n").encode()


def run(argv):
    read_fd, write_fd = os.pipe()
    start = perf_counter_ns()
    pid = os.posix_spawnp(argv[0], argv, os.environ,
                          file_actions=[(os.POSIX_SPAWN_DUP2, write_fd, 1)])
    os.close(write_fd)
    with os.fdopen(read_fd, "rb") as stream:
        output = stream.read()
    _, status, usage = os.wait4(pid, 0)
    elapsed = perf_counter_ns() - start
    if status != 0 or output != EXPECTED:
        raise ValueError(f"verification failed for {argv}")
    if usage.ru_maxrss >= 250 * 1024:
        raise ValueError(f"peak RSS exceeds budget for {argv}")
    return elapsed, usage.ru_maxrss


def main():
    commands = {"Python": ["python3", "-I", "-B", "python/verify.py"],
                "C11": ["build/verify"]}
    peaks = {}
    times = {name: [] for name in commands}
    for name, argv in commands.items():
        _, peaks[name] = run(argv)
    for _ in range(3):
        for name, argv in commands.items():
            elapsed, peak = run(argv)
            times[name].append(elapsed)
            peaks[name] = max(peaks[name], peak)
    for name, samples in times.items():
        print(f"{name} wall_ns={samples} median_ns={median(samples)} peak_KiB={peaks[name]}")
    x, y = median(times["Python"]), median(times["C11"])
    hundredths = (100 * x + y//2) // y
    print(f"speedup={hundredths//100}.{hundredths%100:02d}x peak_KiB={max(peaks.values())}")


if __name__ == "__main__":
    main()
