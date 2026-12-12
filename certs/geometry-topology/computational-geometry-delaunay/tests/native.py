"""Compare every bounded integer backend byte-for-byte with the exact oracle."""

import ctypes
import subprocess
import sys
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert.predicates import incircle, orient2d


LIMIT = 14000
PATHS = ("auto", "scalar", "avx2", "avx512f")
I32 = ctypes.c_int32


def load_library():
    subprocess.run(["make", "-s", "--no-print-directory", "build/libpredicates.so"],
                   cwd=ROOT, check=True)
    lib = ctypes.CDLL(str(ROOT / "build" / "libpredicates.so"))
    lib.dc_resolve.argtypes = (ctypes.c_int,)
    lib.dc_resolve.restype = ctypes.c_int
    lib.dc_batch.argtypes = (ctypes.c_int, ctypes.c_int, ctypes.c_size_t,
                             ctypes.POINTER(I32), ctypes.POINTER(I32))
    lib.dc_batch.restype = ctypes.c_int
    paths = [0]
    for i in range(1, len(PATHS)):
        status = lib.dc_resolve(i)
        if status == i:
            paths.append(i)
        elif status != -2 or i == 1:
            raise RuntimeError(f"bad dispatch for {PATHS[i]}")
    if lib.dc_resolve(0) != paths[-1]:
        raise RuntimeError("automatic dispatch failed")
    return lib, paths


def mesh(side):
    """Every face and every shared edge of a square lattice triangulation."""
    faces = []
    for x, y in product(range(side - 1), repeat=2):
        a, b, c, d = (x, y), (x+1, y), (x+1, y+1), (x, y+1)
        faces.extend(((a, b, c), (c, d, a)))
    boundary = {}
    edges = []
    for face in faces:
        for i in range(3):
            a, b, c = face[i:] + face[:i]
            if (b, a) in boundary:
                edges.append((a, b, c, boundary.pop((b, a))))
            else:
                boundary[a, b] = c
    if len(boundary) != 4*(side-1) or len(edges) != (side-1)*(3*side-5):
        raise RuntimeError("invalid mesh edge count")
    return faces, edges


def batches(arity):
    rng = Random(721 + arity)
    for size in (*range(34), 63, 64, 65, 1023, 2048, 4097, 16385):
        yield [tuple((rng.randint(-LIMIT, LIMIT), rng.randint(-LIMIT, LIMIT))
                     for _ in range(arity)) for _ in range(size)]
    # Include every degeneracy, ordering and cancellation on a 3x3 lattice.
    grid = tuple(product((-LIMIT, 0, LIMIT), repeat=2))
    yield list(product(grid, repeat=arity))
    # Unit orientation determinants, nearly circular and exactly circular quads.
    lo, hi = -LIMIT, LIMIT
    cases = [((lo, lo), (hi, hi-1), (hi-1, hi-2), (lo, hi)),
             ((lo, lo), (hi, lo), (hi, hi), (lo, hi)),
             ((lo, lo), (hi, lo), (hi, hi), (lo, hi-1))]
    yield [row for case in cases for row in permutations(case, arity)]
    for side in (2, 4, 9, 17):
        yield mesh(side)[arity-3]


def oracle(fn, row, use_rational):
    determinant = fn(*row)
    if use_rational:
        # Uniform scaling multiplies orientation by s² and incircle by s⁴.
        scaled = [(Fraction(x, 7), Fraction(y, 7)) for x, y in row]
        if fn(*scaled) * (49 if fn is orient2d else 2401) != determinant:
            raise ArithmeticError(f"rational scale law failed for {row}")
    return (determinant > 0) - (determinant < 0)


def compare(lib, paths, fn, arity, rows):
    n = len(rows)
    flat = [row[j][k] for j in range(arity) for k in (0, 1) for row in rows]
    columns = (I32 * (2 * arity * n))(*flat)
    expected = (I32 * n)(*(oracle(fn, row, i < 16) for i, row in enumerate(rows)))
    for path in paths:
        output = (I32 * n)()
        ctypes.memset(output, 0x55, ctypes.sizeof(output))
        code = lib.dc_batch(arity, path, n, columns, output)
        if code:
            raise RuntimeError(f"{fn.__name__} {PATHS[path]} returned {code}")
        if bytes(output) != bytes(expected):
            i = next(i for i in range(n) if output[i] != expected[i])
            raise ArithmeticError(f"{fn.__name__} {PATHS[path]} {rows[i]} "
                                  f"expected {expected[i]}, got {output[i]}")


def main():
    lib, paths = load_library()
    print("Native paths", ", ".join(PATHS[i] for i in paths))
    for arity, fn in ((3, orient2d), (4, incircle)):
        count = total = 0
        for rows in batches(arity):
            compare(lib, paths, fn, arity, rows)
            count += 1
            total += len(rows)
        print(f"{fn.__name__} {count} batches, {total} signs per path, 0 differing bits")


if __name__ == "__main__":
    main()
