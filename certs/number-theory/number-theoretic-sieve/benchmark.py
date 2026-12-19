"""Single-threaded wall-clock medians over the same inputs used for verification."""

from pathlib import Path
import resource
from statistics import median
import sys
from time import perf_counter_ns

sys.path.insert(0, str(Path(__file__).resolve().parent))
from src import native, oracle, proofs

REPEATS = 5


def compare(label, count, lib, compute, run):
    expected = compute()
    paths = [isa for isa in native.paths(lib) if isa != -1]
    tasks = {"python": compute}
    for isa in paths:
        tasks[native.NAMES[isa]] = run(isa, expected)

    times = {name: [] for name in tasks}
    order = list(tasks)
    for _ in range(REPEATS):
        for name in order:
            start = perf_counter_ns()
            result = tasks[name]()
            times[name].append(perf_counter_ns() - start)
            del result
        order = order[1:] + order[:1]
    ns = {name: median(samples) for name, samples in times.items()}
    print(f"Verified {label} on {len(paths)} native paths", flush=True)
    for name, elapsed in ns.items():
        print(f"{label:8} {name:9} {elapsed / 1e6:9.3f} {count * 1000 / elapsed:10.3f}"
              f" {ns['python'] / elapsed:9.2f} {ns['scalar'] / elapsed:9.2f}", file=sys.stderr)


def main():
    lib = native.load()
    n = oracle.LIMIT
    values = oracle.candidates()
    print(f"Median of {REPEATS}, sieve n={n}, Miller-Rabin batch={len(values)}", flush=True)
    print("Work     Path             ms    Mitems/s  x Python  x scalar", file=sys.stderr)

    def sieve_task(isa, table):
        batch = native.SieveBatch(lib, n)
        batch.run(isa)
        batch.check(table)
        return lambda: batch.run(isa)

    compare("sieve", n, lib, lambda: oracle.sieve(n), sieve_task)

    for bases in (7, 12):
        def mr_task(isa, flags):
            batch = native.PrimeBatch(lib, values)
            batch.run(isa, bases)
            batch.check(flags)
            return lambda: batch.run(isa, bases)

        compare(f"mr{bases}", len(values), lib,
                lambda: bytes(proofs.is_prime64(k, bases) for k in values), mr_task)

    print("Peak RSS (Linux KiB)", resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, file=sys.stderr)


if __name__ == "__main__":
    main()
