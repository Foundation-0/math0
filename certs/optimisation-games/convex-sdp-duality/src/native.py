"""Integer oracle, bit comparison and single-thread native timing harness."""

import argparse
import ctypes as ct
from itertools import combinations
from pathlib import Path
from random import Random
import resource
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

LIBRARY = Path(__file__).resolve().parents[1] / "build" / "libkernels.so"
PATHS = ("Scalar", "AVX2", "AVX-512F", "Auto")
SIZES = (257, 257, 257, 257, 129, 65, 33, 17, 9, 9)
WORD = ct.c_int64


def shared_library(path):
    """Build missing local artifacts for direct, isolated script invocations."""
    root = LIBRARY.parents[1]
    if path in (LIBRARY, LIBRARY.with_name("libscalar.so"), LIBRARY.with_name("libpair.so")):
        if not path.exists():
            subprocess.run(["make", "-s", str(path.relative_to(root))], cwd=root, check=True)
    return ct.CDLL(str(path))


def load(path=LIBRARY):
    lib = shared_library(path)
    lib.sdp_supported.argtypes = [ct.c_int]
    lib.sdp_supported.restype = ct.c_int
    lib.sdp_batch.argtypes = [
        ct.c_int, ct.c_uint, ct.c_size_t, ct.POINTER(WORD), ct.POINTER(WORD)
    ]
    lib.sdp_batch.restype = ct.c_int
    return lib


def paths(lib):
    return [i for i in range(len(PATHS)) if lib.sdp_supported(i)]


def minors(a):
    """Laplace expansion on arbitrary submatrices. Check all principal subsets."""
    n = len(a)
    values = {((), ()): 1}

    def det(rows, cols):
        key = rows, cols
        if key not in values:
            row = a[rows[0]]
            values[key] = sum(
                (-1 if k % 2 else 1) * row[j] * det(rows[1:], cols[:k] + cols[k+1:])
                for k, j in enumerate(cols) if row[j]
            )
        return values[key]

    ix = tuple(range(n))
    leading = [det(ix[:k], ix[:k]) for k in range(1, n+1)]
    psd = all(d >= 0 for d in leading) and all(
        det(subset, subset) >= 0
        for k in range(1, n)
        for subset in combinations(ix, k)
    )
    values.clear()
    return leading + [int(psd)]


def multiply(a, b):
    columns = tuple(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def flatten(a):
    return [v for row in a for v in row]


def oracle(record):
    x, s, c, t = record
    congruence = multiply(multiply(t, x), tuple(zip(*t)))
    trace = sum(u*v for u, v in zip(flatten(c), flatten(x)))
    return flatten(congruence) + flatten(multiply(x, s)) + [trace] + minors(x) + minors(s)


def samples(n, count):
    """Reproducible dense, rank-deficient, indefinite and complementary inputs."""
    rng = Random(317 + n)
    limit = 4 if n < 7 else 1

    def dense(radius):
        return [[rng.randint(-radius, radius) for _ in range(n)] for _ in range(n)]

    def symmetric(radius):
        m = dense(radius)
        return [[m[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)]

    def gram():
        b = dense(limit)
        return multiply(b, tuple(zip(*b)))

    records = []
    for r in range(count):
        x = symmetric(4*limit) if r % 3 == 0 else gram()
        s = symmetric(4*limit) if r % 3 == 1 else gram()
        if r % 7 == 0:
            # Projector up to scale and its orthogonal complement.
            v = dense(limit)[0]
            norm = sum(u*u for u in v)
            x = [[u*w for w in v] for u in v]
            s = [[(i == j)*norm - x[i][j] for j in range(n)] for i in range(n)]
        elif r % 5 == 0:
            for j in range(n):
                x[0][j] = x[j][0] = 0
        elif n > 1 and r % 4 == 0:
            x[0][0] = 0
            x[1][0] = x[0][1] = 1
        records.append((x, s, symmetric(8192), dense(8192)))
    return records


class Batch:
    """Prepare plane-major buffers once for repeated kernel calls."""

    def __init__(self, records):
        if not records or not records[0]:
            raise ValueError("empty batch or record")
        if not records or not records[0]:
            raise ValueError("expected a nonempty batch")
        n = len(records[0][0])
        if not 1 <= n <= 10:
            raise ValueError("invalid order")
        if any(len(record) != 4 or any(
            len(m) != n or any(len(row) != n for row in m) for m in record
        ) for record in records):
            raise ValueError("inconsistent shape")
        rows = [[v for m in record for v in flatten(m)] for record in records]
        if any(type(v) is not int or not -(1 << 63) <= v < 1 << 63
               for row in rows for v in row):
            raise ValueError("expected signed 64-bit integers")
        self.n = n
        self.count = len(records)
        self.inputs = (WORD * (4*n*n*self.count))(*flatten(zip(*rows)))
        self.outputs = (WORD * ((2*n*n+2*n+3)*self.count))()

    def run(self, lib, isa):
        if type(isa) is not int or isa not in range(len(PATHS)):
            raise ValueError("invalid ISA")
        status = lib.sdp_batch(isa, self.n, self.count, self.inputs, self.outputs)
        if status:
            raise ValueError(f"native status {status} in {PATHS[isa]}")


def check(lib, records):
    """Compare every output bit, including zero words and signed high bits."""
    batch = Batch(records)
    expected = flatten(zip(*(oracle(record) for record in records)))
    for isa in paths(lib):
        # Poison all output words to detect missing stores on every path.
        for i, word in enumerate(expected):
            batch.outputs[i] = ~word
        batch.run(lib, isa)
        for i, (want, got) in enumerate(zip(expected, batch.outputs, strict=True)):
            if want != got:
                plane, item = divmod(i, batch.count)
                changed = ((want ^ got) & ((1 << 64) - 1)).bit_count()
                raise ArithmeticError(
                    f"{PATHS[isa]} n={batch.n} item={item} plane={plane} "
                    f"expected {want}, got {got}, differing bits={changed}"
                )
    return batch


def parity(lib):
    words = 0
    for n, count in enumerate(SIZES, 1):
        words += len(check(lib, samples(n, count)).outputs)
    return sum(SIZES), words


def timing(call, loops):
    observations = []
    for _ in range(5):
        start = perf_counter_ns()
        for _ in range(loops):
            call()
        observations.append((perf_counter_ns() - start) / loops)
    return median(observations)


def benchmark(lib):
    records = samples(4, 2049)
    batch = check(lib, records)
    python = timing(lambda: [oracle(rec) for rec in records], 1)
    print(f"n={batch.n} batch={batch.count} Python oracle {python / 1e6:.3f} ms")
    times = {}
    for isa in paths(lib):
        if PATHS[isa] == "Auto":
            continue
        t = timing(lambda: batch.run(lib, isa), 50)
        times[isa] = t
        print(f"{PATHS[isa]} {t / 1e6:.3f} ms, {python/t:.2f}x Python, "
              f"{times[0]/t:.3f}x scalar")


def peak_mib():
    # On Linux ru_maxrss can include memory from before exec.
    status = Path("/proc/self/status")
    if sys.platform.startswith("linux") and status.exists():
        for line in status.read_text(encoding="utf-8").splitlines():
            if line.startswith("VmHWM:"):
                return int(line.split()[1]) / 1024
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return rss / (1024**2 if sys.platform == "darwin" else 1024)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="also time a verified batch")
    parser.add_argument("--scalar-only", action="store_true", help="load the portable build")
    args = parser.parse_args()
    lib = load(LIBRARY.with_name("libscalar.so") if args.scalar_only else LIBRARY)
    if args.scalar_only and paths(lib) != [0, 3]:
        raise RuntimeError("unexpected SIMD support in portable build")
    count, words = parity(lib)
    names = ", ".join(PATHS[i] for i in paths(lib))
    print(f"{count} items, {words} words/path, 0 differing bits ({names})")
    if args.bench:
        benchmark(lib)
        print(f"Peak process RSS {peak_mib():.2f} MiB")


if __name__ == "__main__":
    main()
