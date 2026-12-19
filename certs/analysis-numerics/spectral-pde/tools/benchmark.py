"""Time an exact one-step stencil on fixed, non-aligned grid dimensions."""

import argparse
from pathlib import Path
import resource
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from spectral.stencil import NativeStep, native_paths, python_step


def elapsed_ms(operation, batches, repetitions):
    samples = []
    for _ in range(batches):
        start = perf_counter_ns()
        for _ in range(repetitions):
            operation()
        samples.append((perf_counter_ns() - start) / (repetitions * 1e6))
    return median(samples)


def benchmark(args, paths, expected):
    op = args[3]
    oracle = elapsed_ms(lambda: python_step(*args), 3, 1)
    print(f"{op:11} python     {oracle:10.4f}")
    for path in paths:
        kernel = NativeStep(*args, path)
        if kernel.evaluate() != expected:
            raise ArithmeticError(f"mismatch in {op} on {path}")
        elapsed = elapsed_ms(kernel.run, 7, 30)
        if path == "scalar":
            scalar = elapsed
        full = elapsed_ms(lambda: NativeStep(*args, path).evaluate(), 3, 1)
        print(f"{op:11} {path:10} {elapsed:10.4f} {oracle/elapsed:12.1f}x"
              f" {scalar/elapsed:10.2f}x {full:11.4f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure", action="store_true", help="include timing and peak RSS")
    measure = parser.parse_args().measure
    subprocess.run(["make", "-s", "-f", "native.mk", "native"], cwd=ROOT, check=True)
    rows, cols = 384, 513
    grid = [(i * 179 % 65537) - 32768 for i in range(rows * cols)]
    paths = native_paths()
    if measure:
        print(f"{rows}x{cols} periodic, one step, median ms per call")
        print("C uses prepared buffers. Full ms includes Python input checks and both copies.")
        print("operator    path       kernel ms     vs python   vs scalar     full ms")
    for op in ("laplace5", "laplace9", "advdiff"):
        args = grid, rows, cols, op, "periodic"
        expected = python_step(*args)
        if measure:
            benchmark(args, paths, expected)
        else:
            for path in paths:
                if NativeStep(*args, path).evaluate() != expected:
                    raise ArithmeticError(f"mismatch in {op} on {path}")
            print(f"{op} matched on {', '.join(paths)}")
    if measure:
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        print(f"Benchmark peak RSS {rss} KiB")


if __name__ == "__main__":
    main()
