"""Single-thread median kernel timings with reference checks outside timed regions."""

from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify
from src import native


SAMPLES = 7
BATCH = 256


def elapsed(call, repeats):
    start = perf_counter_ns()
    for _ in range(repeats):
        call()
    return perf_counter_ns() - start


def measure(call, count):
    """Warm up, then target at least 10 ms per sample. Return ns per operation."""
    repeats = 1
    while elapsed(call, repeats) < 10_000_000:
        repeats *= 2
    return median(elapsed(call, repeats) for _ in range(SAMPLES)) / (repeats * count)


def compare(label, oracle, out, kernel, lib, py_count, c_count):
    expected = oracle()
    py = measure(oracle, py_count)
    times = {}
    for isa in native.available(lib):
        def run():
            if kernel(isa) != 1:
                raise RuntimeError(f"{label} failed")
        times[isa] = measure(run, c_count)
        if list(out) != expected:
            raise RuntimeError(f"{label} disagrees with oracle")
    for isa, ns in times.items():
        print(f"{label:16} {native.ISAS[isa]:9} {py:11.1f} {ns:10.1f} "
              f"{py / ns:9.2f} {times[0] / ns:9.2f}")


def transform(lib, record):
    matrix = record["matrix"]
    n = len(matrix)
    inputs = [[((i + 7)*(j + 31)**3 % 65537) - 32768 for j in range(n)] for i in range(BATCH)]
    args = native.transform_args(inputs)
    compare(f"Paley-{n} Hx", lambda: native.products(matrix, inputs), args[-1],
            lambda isa: lib.cd_paley(isa, *args), lib, BATCH, BATCH)


def gram(lib, record):
    rows, args = native.matrix_args(record)
    repeats = 512
    compare(record["name"], lambda: native.reference(args[0], rows), args[-1],
            lambda isa: lib.cd_verify_repeat(isa, *args, repeats), lib, 1, repeats)


def main():
    records = {r["name"]: r for r in certify.read_catalog()}
    native.ensure_build()
    lib = native.library()
    native.cross_check(records.values(), lib)
    print("kernel           path        Python ns       C ns   xPython   xScalar")
    for n in (12, 20, 24):
        transform(lib, records[f"Paley I-{n}"])
    for name in ("Paley II-36", "symmetric-18", "PG(2,5)", "shrikhande"):
        gram(lib, records[name])
    kib = getrusage(RUSAGE_SELF).ru_maxrss
    if sys.platform == "darwin":
        kib //= 1024
    print(f"peak RSS {kib} KiB")


if __name__ == "__main__":
    main()
