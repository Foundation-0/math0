"""Single-process, single-thread measurements of checked integer kernels."""

import argparse
import os
import resource
import sys
from pathlib import Path
from statistics import median
from time import process_time_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from markovcert import native


def distribution(n):
    # A nonuniform distribution with no zero entries, normalized exactly.
    weights = [1 + (17 * i + 5) % 113 for i in range(n)]
    total = sum(weights)
    row = [w * native.SCALE // total for w in weights]
    row[0] += native.SCALE - sum(row)
    return row


def workload(operation, size, isas):
    row = distribution(size)
    matrix = [row[i:] + row[:i] for i in range(size)]
    kernels = [native.Kernel(isa, matrix) for isa in isas]
    if operation == "step":
        def oracle():
            return native.step(matrix, row)
        calls = [kernel.prepare_step(row) for kernel in kernels]
        unpack = tuple
    elif operation == "l1":
        other = row[::-1]

        def oracle():
            return native.l1(row, other)
        calls = [kernel.prepare_l1(row, other) for kernel in kernels]
        unpack = int
    else:
        pi = [native.SCALE // size] * size
        masks = [(i * 0x9E3779B97F4A7C15) % (1 << size) for i in range(1, 257)]

        def oracle():
            return native.scan(matrix, pi, masks)

        def unpack(result):
            return tuple((item.flow, item.mass) for item in result)
        calls = [kernel.prepare_scan(pi, masks) for kernel in kernels]
    expected = oracle()
    for isa, call in zip(isas, calls):
        if unpack(call()) != expected:
            raise RuntimeError(f"{operation} mismatch in {isa}")
    return [oracle, *calls]


def elapsed(call, batch):
    start = process_time_ns()
    for _ in range(batch):
        call()
    return process_time_ns() - start


def measure(call, repeats):
    batch = 1
    while elapsed(call, batch) < 12_000_000:
        batch *= 2
    return median(elapsed(call, batch) / batch for _ in range(repeats))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=7)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("expected a positive repeat count")
    os.environ["OMP_NUM_THREADS"] = "1"
    isas = native.available()
    print("kernel n implementation cpu_us/call vs_python vs_scalar", file=sys.stderr)
    for operation, size in [("step", 256), ("l1", 512), ("scan", 32)]:
        calls = workload(operation, size, isas)
        print(f"Verified {operation} n={size}", *isas, flush=True)
        times = [measure(call, args.repeats) for call in calls]
        for name, duration in zip(("python", *isas), times):
            print(f"{operation} {size} {name} {duration / 1000:.3f} "
                  f"{times[0] / duration:.2f} {times[1] / duration:.2f}", file=sys.stderr)
    print("peak_rss_kib", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, file=sys.stderr)


if __name__ == "__main__":
    main()
