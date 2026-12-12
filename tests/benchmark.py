"""Measure native batches after checking every output against Python."""

import argparse
from pathlib import Path
from random import Random
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_native import Batch, NAMES, load_native, reference

COUNT = 1024
SAMPLES = 5


def workload(n, vertices):
    rng = Random(12345 + n)
    weights = [rng.randrange(-n, n) for _ in range(n)]
    if vertices is None:
        instances = [[rng.getrandbits(32) for _ in range(n)] for _ in range(COUNT)]
    else:
        instances = [[(rng.randrange(vertices), rng.randrange(vertices))
                      for _ in range(n)] for _ in range(COUNT)]
    return instances, weights


def elapsed(batch, isa, calls):
    start = perf_counter_ns()
    for _ in range(calls):
        batch.run(isa)
    return perf_counter_ns() - start


def measure(batch, isa, expected):
    # Time dispatch, validation, sorting and both outputs on prepacked arrays.
    batch.run(isa)
    if batch.results() != expected:
        raise ValueError(f"{NAMES[isa]} mismatch before timing")
    calls = 1
    while elapsed(batch, isa, calls) < 10_000_000:
        calls *= 2
    ns = median(elapsed(batch, isa, calls) for _ in range(SAMPLES))
    if batch.results() != expected:
        raise ValueError(f"{NAMES[isa]} mismatch after timing")
    return len(expected) * calls * 1e9 / ns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--time", action="store_true", help="also collect throughput samples")
    timing = parser.parse_args().time
    lib = load_native()
    if timing:
        print(f"batch={COUNT} median of {SAMPLES} trials, prepacked inputs")
        print("kernel    n  path        instances/s  vs scalar")
    for kernel in ("linear", "graphic"):
        for n in (8, 24, 32):
            vertices = None if kernel == "linear" else n // 2 + 1
            instances, weights = workload(n, vertices)
            expected = reference(instances, weights, vertices)
            rates = {}
            for isa, name in enumerate(NAMES):
                if lib.mg_supported(isa):
                    batch = Batch(lib, instances, weights, vertices)
                    if not timing:
                        batch.run(isa)
                        if batch.results() != expected:
                            raise ValueError(f"{name} mismatch")
                        print(f"verified {kernel} n={n} {name} count={COUNT}")
                        continue
                    rate = measure(batch, isa, expected)
                    rates[isa] = rate
                    print(f"{kernel:7} {n:3}  {name:9} {rate:12.0f}  {rate / rates[0]:8.2f}x")


if __name__ == "__main__":
    main()
