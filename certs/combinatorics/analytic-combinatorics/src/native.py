"""Compare every native residue and the centered CRT lift with exact integers."""

from __future__ import annotations

import argparse
import ctypes as ct
from math import prod
from operator import mul
from pathlib import Path
import resource
from statistics import median
import subprocess
import sys
from timeit import repeat

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from partitions import partitions, pentagonal

LIBRARY = Path(__file__).resolve().parents[1] / "build" / "libcerts.so"
PRIMES = (
    1073741789, 1073741783, 1073741741, 1073741723,
    1073741719, 1073741717, 1073741689, 1073741671,
)
LANES = len(PRIMES)
MODULUS = prod(PRIMES)
# Weight j is 1 modulo prime j and 0 modulo every other prime.
CRT_FACTORS = tuple(
    (MODULUS // p) * pow(MODULUS // p, -1, p) for p in PRIMES
)
PATHS = ("scalar", "AVX2", "AVX-512F")
LIMIT = 1000
Word = ct.c_uint32


def buffer_for(count: int) -> ct.Array:
    if not 1 <= count <= 65536:
        raise ValueError("coefficient count out of range")
    return (Word * (LANES * count))()


def pack(values: list[int]) -> ct.Array:
    out = buffer_for(len(values))
    out[:] = [value % p for value in values for p in PRIMES]
    return out


def lift(table: ct.Array) -> list[int]:
    """Recover the unique integer in the open interval (-M/2, M/2)."""
    if not table or len(table) % LANES:
        raise ValueError("incomplete residue table")
    half = MODULUS // 2
    return [
        (sum(map(mul, table[i:i + LANES], CRT_FACTORS)) + half) % MODULUS - half
        for i in range(0, len(table), LANES)
    ]


def check_table(kernels: Kernels, label: str, table: ct.Array, exact: list[int]) -> None:
    if len(table) != LANES * len(exact):
        raise ValueError(f"{label} has the wrong length")
    for i, value in enumerate(exact):
        if 2 * abs(value) >= MODULUS:
            raise ValueError(f"{label} exceeds the CRT range at coefficient {i}")
        for j, p in enumerate(PRIMES):
            residue = table[i * LANES + j]
            if residue != value % p:
                raise ValueError(
                    f"{label}[{i}] mod {p} returned {residue}, expected {value % p}"
                )
    if lift(table) != exact or kernels.reconstruct(table) != exact:
        raise ValueError(f"{label} failed CRT reconstruction")


class Kernels:
    """Explicit ISA selection lets the same oracle check every available path."""

    def __init__(self, library: Path = LIBRARY):
        if library in (LIBRARY, LIBRARY.with_name("scalar.so")) and not library.exists():
            # A direct script invocation also works in a fresh checkout.
            subprocess.run(["make", "-s", f"build/{library.name}"],
                           cwd=LIBRARY.parents[1], check=True)
        self.lib = ct.CDLL(str(library))
        pointer = ct.POINTER(Word)
        self.lib.ac_prime.argtypes = [ct.c_uint]
        self.lib.ac_prime.restype = Word
        self.lib.ac_supported.argtypes = [ct.c_int]
        self.lib.ac_supported.restype = ct.c_int
        self.lib.ac_partitions.argtypes = [ct.c_int, ct.c_size_t, pointer]
        self.lib.ac_partitions.restype = ct.c_int
        self.lib.ac_convolve.argtypes = [ct.c_int, ct.c_size_t, pointer, pointer, pointer]
        self.lib.ac_convolve.restype = ct.c_int
        self.lib.ac_reconstruct.argtypes = [ct.c_size_t, pointer, ct.POINTER(ct.c_uint64)]
        self.lib.ac_reconstruct.restype = ct.c_int
        if tuple(map(self.lib.ac_prime, range(LANES + 1))) != PRIMES + (0,):
            raise RuntimeError("unexpected native prime table")
        self.paths = tuple(i for i in range(len(PATHS)) if self.lib.ac_supported(i))
        if 0 not in self.paths:
            raise RuntimeError("missing scalar implementation")

    def partitions(self, isa: int, count: int) -> ct.Array:
        out = buffer_for(count)
        status = self.lib.ac_partitions(isa, count, out)
        if status:
            raise ValueError(f"ac_partitions returned {status}")
        return out

    def convolve(self, isa: int, a: ct.Array, b: ct.Array) -> ct.Array:
        if len(a) != len(b) or len(a) % LANES:
            raise ValueError("coefficient buffers must have matching whole rows")
        count = len(a) // LANES
        out = buffer_for(count)
        status = self.lib.ac_convolve(isa, count, a, b, out)
        if status:
            raise ValueError(f"ac_convolve returned {status}")
        return out

    def reconstruct(self, table: ct.Array) -> list[int]:
        if len(table) % LANES or not 1 <= len(table) // LANES <= 65536:
            raise ValueError("invalid CRT buffer length")
        count = len(table) // LANES
        limbs = (ct.c_uint64 * (4 * count))()
        status = self.lib.ac_reconstruct(count, table, limbs)
        if status:
            raise ValueError(f"ac_reconstruct returned {status}")
        result = []
        for i in range(0, len(limbs), 4):
            x = (limbs[i] | limbs[i + 1] << 64 | limbs[i + 2] << 128 | limbs[i + 3] << 192)
            if x >= MODULUS:
                raise ValueError("native CRT result is out of range")
            result.append(x - MODULUS if 2 * x > MODULUS else x)
        return result


def recurrence(limit: int) -> list[int]:
    """Same recurrence as the measured kernel, with arbitrary precision entries."""
    offsets = [(i, c) for i, c in enumerate(pentagonal(limit)) if i and c]
    result = [1]
    for degree in range(1, limit + 1):
        value = 0
        for offset, sign in offsets:
            if offset > degree:
                break
            if sign < 0:
                value += result[degree - offset]
            else:
                value -= result[degree - offset]
        result.append(value)
    return result


def product(a: list[int], b: list[int]) -> list[int]:
    """Truncate the ordinary integer product to the common number of coefficients."""
    if len(a) != len(b):
        raise ValueError("unequal lengths")
    return [sum(map(mul, a[:i + 1], b[i::-1])) for i in range(len(a))]


def verify(kernels: Kernels) -> list[int]:
    p = partitions(LIMIT)
    if recurrence(LIMIT) != p:
        raise ValueError("pentagonal recurrence disagrees with partition counts")
    # Every coefficient of P^2 or P times the Euler product has at most
    # len(p) summands of magnitude <= max(p)^2. This also bounds P itself.
    if 2 * len(p) * max(p) ** 2 >= MODULUS:
        raise ValueError("the CRT modulus cannot guarantee unique recovery")
    packed = pack(p)
    square = product(p, p)
    euler = pack(pentagonal(LIMIT))
    for isa in kernels.paths:
        path = PATHS[isa]
        check_table(kernels, f"{path} P", kernels.partitions(isa, len(p)), p)
        check_table(kernels, f"{path} P^2", kernels.convolve(isa, packed, packed), square)
        check_table(kernels, f"{path} P E", kernels.convolve(isa, packed, euler), [1] + [0] * LIMIT)
    return p


def milliseconds(function, batch: int) -> float:
    return 1000 * median(repeat(function, repeat=7, number=batch)) / batch


def benchmark(kernels: Kernels, p: list[int]) -> None:
    packed = pack(p)
    print(f"Median ms per call over 7 batches of {len(p)}-coefficient problems")
    print("Native kernel includes output allocation and call. Full includes packing and CRT.")
    print("operation  path         kernel  Python/kernel  scalar/kernel     full  Python/full")
    for name, baseline, batch, kernel, full in (
        ("P", lambda: recurrence(LIMIT), 8,
         lambda i: kernels.partitions(i, len(p)),
         lambda i: kernels.reconstruct(kernels.partitions(i, len(p)))),
        ("P^2", lambda: product(p, p), 1,
         lambda i: kernels.convolve(i, packed, packed),
         lambda i: kernels.reconstruct(kernels.convolve(i, pack(p), pack(p)))),
    ):
        python = milliseconds(baseline, batch)
        print(f"{name:10} {'Python':10} {python:8.3f}")
        for isa in kernels.paths:
            elapsed = milliseconds(lambda: kernel(isa), batch * 10)
            total = milliseconds(lambda: full(isa), batch)
            if isa == 0:
                scalar = elapsed
            print(f"{name:10} {PATHS[isa]:10} {elapsed:8.3f} {python/elapsed:13.2f}x"
                  f" {scalar/elapsed:13.2f}x {total:8.3f} {python/total:11.2f}x")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Peak RSS {peak / (2**20 if sys.platform == 'darwin' else 1024):.2f} MiB")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="time the verified kernels")
    parser.add_argument("--scalar-only", action="store_true", help="validate the scalar build")
    args = parser.parse_args()
    kernels = Kernels(LIBRARY.with_name("scalar.so") if args.scalar_only else LIBRARY)
    if args.scalar_only and kernels.paths != (0,):
        raise RuntimeError("expected a scalar-only build")
    p = verify(kernels)
    counts = 3 * len(p) * len(kernels.paths)
    paths = ", ".join(PATHS[i] for i in kernels.paths)
    print(f"{paths} matched {counts * LANES} residues and {counts} exact coefficients")
    if args.bench:
        benchmark(kernels, p)


if __name__ == "__main__":
    main()
