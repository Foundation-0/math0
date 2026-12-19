"""Check a complete symmetric walk, optionally timing both native kernels."""

import argparse
import ctypes as ct
import statistics
import sys
from pathlib import Path
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_native import I64, ISA, OK, Stats, drift_oracle, load_library, matrix, path_oracle


def benchmark(label, kernel, modes, args):
    n, times = args[:2]

    def time_batch(isa, repeat):
        start = perf_counter_ns()
        for _ in range(repeat):
            if kernel(isa, *args) != OK:
                raise RuntimeError("kernel rejected benchmark")
        return (perf_counter_ns() - start) / repeat

    batches, samples = {}, {}
    for isa in modes:
        latency = time_batch(isa, 16)
        batches[isa] = max(1, round(45_000_000 / latency))
        samples[isa] = []
    for trial in range(9):
        for isa in (modes if trial % 2 == 0 else reversed(modes)):
            samples[isa].append(time_batch(isa, batches[isa]))

    print(f"{label}, median of 9 batches")
    scalar = statistics.median(samples[1])
    for isa in modes:
        latency = statistics.median(samples[isa])
        rate = n * 1_000 / latency
        print(f"{ISA[isa]:9} {rate:8.2f} Mpaths/s  {rate * times:9.2f} Msteps/s  "
              f"{scalar / latency:.2f}x")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timing", action="store_true", help="measure throughput after verification")
    options = parser.parse_args()
    times = 14
    n, unit = 1 << times, 1 << 32
    rows = [
        [unit if i & (1 << bit) else -unit for i in range(n)]
        for bit in reversed(range(times))
    ]
    atoms = [[i >> (times - t) for i in range(n)] for t in range(times)]
    drift = [[0] * n] * times
    threshold = 4 * unit
    _, expected = path_oracle(n, rows, 0, threshold)
    if drift_oracle(rows, atoms, drift) != OK:
        raise ArithmeticError("expected a fair walk")
    lib = load_library()
    steps = matrix(rows)
    ends, peaks, stats = (I64 * n)(), (I64 * n)(), Stats()
    path_args = n, times, 0, threshold, steps, ends, peaks, ct.byref(stats)
    drift_args = n, times, steps, matrix(atoms), matrix(drift)
    modes = [isa for isa in range(1, len(ISA)) if lib.mc_available(isa)]
    for isa in modes:
        if lib.mc_paths(isa, *path_args) != OK or lib.mc_drift(isa, *drift_args) != OK:
            raise ArithmeticError(f"{ISA[isa]} rejected a fair walk")
        if (list(ends), list(peaks), stats.sum, stats.hits) != expected:
            raise ArithmeticError(f"{ISA[isa]} disagrees with oracle")
    print(f"{n} paths, {times} steps, {stats.hits} hits, zero terminal sum and drift")
    if options.timing:
        benchmark("Sums and maxima", lib.mc_paths, modes, path_args)
        benchmark("Predictable increments", lib.mc_drift, modes, drift_args)


if __name__ == "__main__":
    main()
