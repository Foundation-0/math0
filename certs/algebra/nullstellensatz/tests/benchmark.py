"""Linux wall time including process startup, input, verification and SHA-256."""

import os
from pathlib import Path
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from support import CORPUS, DATA, PY, expected, require


def measure(command):
    read_fd, write_fd = os.pipe()
    actions = [(os.POSIX_SPAWN_DUP2, write_fd, 1)]
    start = perf_counter_ns()
    pid = os.posix_spawn(command[0], [*command, str(CORPUS)], os.environ, file_actions=actions)
    os.close(write_fd)
    with os.fdopen(read_fd, "rb") as stream:
        result = stream.read()
    _, status, usage = os.wait4(pid, 0)
    elapsed = perf_counter_ns() - start
    require(status == 0 and result == expected(DATA), "timed verification failed")
    require(usage.ru_maxrss < 250 * 1024, "RSS threshold")
    return elapsed, usage.ru_maxrss


def main():
    require(sys.platform.startswith("linux"), "RSS accounting requires Linux")
    commands = [PY + ["python/verify.py"], ["build/verify"]]
    samples = [[], []]
    for trial in range(4):
        for i in range(2):
            result = measure(commands[i])
            if trial:
                samples[i].append(result)
    medians = []
    for name, runs in zip(("Python", "C11"), samples):
        times = [ns for ns, _ in runs]
        median = sorted(times)[1]
        medians.append(median)
        print(name, "wall ns", *times, "median", median, "peak KiB", max(r for _, r in runs))
    scaled = (medians[0]*100 + medians[1]//2)//medians[1]
    print(f"C11 speedup {scaled//100}.{scaled%100:02d}x")


if __name__ == "__main__":
    main()
