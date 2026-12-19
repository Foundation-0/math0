"""Linux whole-process timings. Include parsing, verification, hashing and startup."""
import os
from pathlib import Path
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from parity import DATA, DIGEST


def measure(command):
    rd, wr = os.pipe()
    env = dict(os.environ, OMP_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
    setup = [(os.POSIX_SPAWN_DUP2, wr, 1)]
    start = perf_counter_ns()
    pid = os.posix_spawn(command[0], command, env, file_actions=setup)
    os.close(wr)
    _, status, usage = os.wait4(pid, 0)
    duration = perf_counter_ns() - start
    with os.fdopen(rd, "rb") as output:
        if status or output.read() != (DIGEST + "\n").encode("ascii"):
            raise RuntimeError("unverified benchmark trial")
    if not 0 < usage.ru_maxrss < 250 * 1024:
        raise RuntimeError("RSS missing or over limit")
    return duration, usage.ru_maxrss


def main():
    if not sys.platform.startswith("linux"):
        sys.exit("Linux wait4 RSS in KiB required")
    jobs = {"Python": [sys.executable, "-I", "-B", "python/verify.py", str(DATA)],
            "C11": ["build/verify", str(DATA)]}
    warm = {name: measure(cmd) for name, cmd in jobs.items()}
    trials = {name: [] for name in jobs}
    for _ in range(3):
        for name, cmd in jobs.items():
            trials[name].append(measure(cmd))
    medians = {}
    for name, results in trials.items():
        times = [duration for duration, _ in results]
        medians[name] = sorted(times)[1]
        peak = max(rss for _, rss in [warm[name], *results])
        print(f"{name} ns {times}, median {medians[name]}, peak {peak} KiB")
    hundredths = (medians["Python"]*100 + medians["C11"]//2)//medians["C11"]
    print(f"median speedup {hundredths//100}.{hundredths%100:02d}x")


if __name__ == "__main__":
    main()
