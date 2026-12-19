"""Exhaustive arithmetic parity and optional single-thread class-count timing."""

import argparse
from ctypes import c_int32, c_uint32
from math import isqrt
from pathlib import Path
import resource
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import certificates
from forms import enumerate_forms, reduce_form, transform
from native import ISA, Kernel, LIBRARY

DELTAS = [d for d in range(-3, -10001, -1) if d % 4 in (0, 1)]


def fundamental(d):
    if d % 4 == 0:
        d //= 4
        if d % 4 not in (2, 3):
            return False
    elif d % 4 != 1:
        return False
    return all(d % (i * i) for i in range(2, isqrt(-d) + 1))


def compare(got, expected, label):
    if got == expected:
        return
    if len(got) != len(expected):
        raise ValueError(f"{label} length {len(got)} vs {len(expected)}")
    index = next(i for i, pair in enumerate(zip(got, expected)) if pair[0] != pair[1])
    raise ValueError(f"{label} at {index}: {got[index]} vs {expected[index]}")


def compare_batch(kernel, op, inputs, expected):
    for path in kernel.paths:
        compare(kernel.batch(op, path, inputs), expected, f"{ISA[path]} {op}")


def sweep(kernel):
    kernel.cross_check(certificates.load())
    counts, fundamental_counts = [], []
    triples, discs, results = [], [], []
    for d in DELTAS:
        forms = enumerate_forms(d)
        compare(kernel.forms(d), forms, f"primitive representatives for {d}")
        counts.append(len(forms))
        if fundamental(d):
            fundamental_counts.append(len(forms))
        for i, f in enumerate(forms):
            # A determinant-one basis change with both signs and large shears.
            u, v = (d + i) % 11 - 5, (i - d) % 13 - 6
            original = transform(f, [1 + u*v, u, v, 1])
            reduced, matrix = reduce_form(original)
            p, q, r, s = matrix
            if reduced != f or p*s - q*r != 1 or transform(original, matrix) != f:
                raise ValueError(f"reduction round trip failed for {original}")
            triples.extend(original)
            discs.append(d)
            results.extend(reduced + matrix)
        if len(discs) >= 4096 or d == DELTAS[-1]:
            compare_batch(kernel, "discs", triples, discs)
            compare_batch(kernel, "reductions", triples, results)
            triples, discs, results = [], [], []

    compare_batch(kernel, "classes", DELTAS, counts)
    # Interleave small and large bounds within a vector and vary the tail.
    indices = [j for i in range(351) for j in (i, -1-i)] + [3500]
    compare_batch(kernel, "classes", [DELTAS[i] for i in indices],
                  [counts[i] for i in indices])
    targets = list(range(10001))
    norms = {x*x + 5*y*y for x in range(101) for y in range(45)}
    compare_batch(kernel, "norms", targets, [int(n in norms) for n in targets])
    print(f"{len(DELTAS)} discriminants, {sum(counts)} forms and reductions, "
          f"{len(fundamental_counts)} fundamental with {sum(fundamental_counts)} forms, "
          f"{len(targets)} norm targets")
    print("Bit differences 0 on " + ", ".join(ISA[p] for p in kernel.paths))


def python_counts(ds):
    # Count directly, without allocating form lists. A common factor g>1
    # would make d/g² a discriminant, contradicting fundamentality.
    counts = []
    for d in ds:
        count = 0
        for a in range(1, isqrt(-d // 3) + 1):
            for b in range(d & 1, a + 1, 2):
                t = b*b - d
                if t >= 4*a*a and t % (4*a) == 0:
                    count += 1 + int(0 < b < a and t > 4*a*a)
        counts.append(count)
    return counts


def benchmark(kernel):
    ds = [d for d in DELTAS if fundamental(d)]
    expected = [len(enumerate_forms(d)) for d in ds]
    inputs = (c_int32 * len(ds))(*ds)
    outputs = (c_uint32 * len(ds))()
    print(f"Median wall time for {len(ds)} fundamental discriminants "
          f"({sum(expected)} classes)")
    print("method          ms      vs Python    vs scalar")
    timings = {}
    for path in (-1,) + kernel.paths:
        times = []
        for sample in range(12):
            start = perf_counter_ns()
            if path == -1:
                got = python_counts(ds)
            else:
                status = kernel.lib.rings_classes(path, inputs, outputs, len(ds))
            elapsed = perf_counter_ns() - start
            if path != -1:
                if status:
                    raise RuntimeError("native benchmark call failed")
                got = list(outputs)
            compare(got, expected, "benchmark")
            if sample:
                times.append(elapsed / 1e6)
        timings[path] = median(times)
    for path, ms in timings.items():
        name = "python" if path == -1 else ISA[path]
        print(f"{name:10} {ms:9.3f} {timings[-1]/ms:12.2f}x {timings[0]/ms:11.2f}x")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rss", action="store_true")
    parser.add_argument("--bench", action="store_true")
    parser.add_argument("--scalar-only", action="store_true")
    args = parser.parse_args()
    if args.scalar_only:
        kernel = Kernel.built(LIBRARY.with_name("libscalar.so"))
        if kernel.paths != (0,):
            raise ValueError("scalar-only build unexpectedly enables SIMD")
    else:
        kernel = Kernel.built()
    if args.bench:
        benchmark(kernel)
    else:
        sweep(kernel)
    if args.bench or args.rss:
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if sys.platform == "darwin":
            rss //= 1024
        elif Path("/proc/self/status").exists():
            # Avoid counting a parent's high-water mark inherited across exec.
            for line in Path("/proc/self/status").read_text().splitlines():
                if line.startswith("VmHWM:"):
                    rss = int(line.split()[1])
        print(f"Peak RSS {rss} KiB")


if __name__ == "__main__":
    main()
