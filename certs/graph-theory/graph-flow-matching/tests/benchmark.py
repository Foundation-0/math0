"""Time the whole kernel on prepacked inputs, including dispatch and BFS."""

import random
import sys
from pathlib import Path
from statistics import median
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from native import Network, build, supported


def arcs(n, percent):
    # Give every interior vertex a through path and spare residual capacity.
    # Interior arcs vary density without changing feasibility or flow value.
    rng = random.Random(719 + n)
    for u in range(1, n - 1):
        yield 0, u, 2, 1
        yield u, n - 1, 2, 1
        for v in range(1, n - 1):
            if u != v and rng.randrange(100) < percent:
                yield u, v, rng.randrange(1, 1 << 20), 0


def profile(n, percent, output):
    graph = Network(n, 0, n - 1, arcs(n, percent), range(n // 2))
    modes = supported()
    samples = {m: [] for m in modes}
    calls = max(3, 2_000_000 // (n * n))
    expected = graph.summary("scalar")
    if expected[0] != n - 2 or not expected[2]:
        raise RuntimeError("benchmark graph invalid")
    for mode in modes:
        if graph.summary(mode) != expected:
            raise RuntimeError("benchmark warm-up mismatch")
    for i in range(7):
        k = i % len(modes)
        for mode in modes[k:] + modes[:k]:
            start = perf_counter_ns()
            for _ in range(calls):
                actual = graph.summary(mode)
            elapsed = perf_counter_ns() - start
            if actual != expected:
                raise RuntimeError(f"benchmark mismatch in {mode}")
            samples[mode].append(elapsed / calls)
    timings = {m: median(values) for m, values in samples.items()}
    for mode, ns in timings.items():
        rate = 1000 * n * n / ns
        print(f"{n:4} {percent:3}% {mode:8} {ns / 1000:9.2f} {rate:10.2f} "
              f"{timings['scalar'] / ns:7.2f}x", file=output)


def main():
    build()
    # Keep the verifier report deterministic while preserving all timings.
    with (ROOT / ".build" / "benchmark.txt").open("w", encoding="utf-8") as output:
        print("   n  fill kernel     us/call    Mslots/s  speedup", file=output)
        for n, percent in ((64, 10), (257, 50), (512, 90), (1025, 25)):
            profile(n, percent, output)
    print("Benchmarked four networks. Timings saved in .build/benchmark.txt")


if __name__ == "__main__":
    main()
