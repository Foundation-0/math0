"""Compare native shells, parity classes, and rational screening to Python."""

import ctypes as ct
import itertools
import json
import math
import resource
import statistics
import subprocess
import sys
import unittest
from array import array
from fractions import Fraction
from pathlib import Path
from time import perf_counter_ns


BASE = Path(__file__).resolve().parents[1]
ROOTS = json.loads((BASE / "data/roots.json").read_text(encoding="utf-8"))
PORTABLE = "--portable" in sys.argv
if PORTABLE:
    sys.argv.remove("--portable")
LIBRARY = "build/libgram-portable.so" if PORTABLE else "build/libgram.so"
if not (BASE / LIBRARY).is_file():
    subprocess.run(["make", "-s", LIBRARY], cwd=BASE, check=True)
LIB = ct.CDLL(str(BASE / LIBRARY))
I64, SIZE, INT = ct.c_int64, ct.c_size_t, ct.c_int
PTR = ct.POINTER(I64)
OK, INVALID, RANGE, UNSUPPORTED, FULL, MISMATCH = range(6)
SCALAR, AVX2, AVX512F, AUTO = range(4)
NAMES = ("scalar", "AVX2", "AVX-512F", "auto")
LIB.gram_available.argtypes = [INT]
LIB.gram_eval.argtypes = [INT, SIZE, PTR, SIZE, PTR, PTR]
LIB.gram_enumerate.argtypes = [SIZE, PTR, I64, SIZE, PTR, ct.POINTER(SIZE)]
LIB.gram_verify.argtypes = [INT, SIZE, PTR, I64, ct.c_uint, INT, INT, SIZE, PTR]
LIB.gram_babai.argtypes = [INT, SIZE, PTR, SIZE, PTR, I64, I64, PTR, PTR,
                           ct.POINTER(ct.c_uint8)]
MODES = tuple(mode for mode in range(4) if LIB.gram_available(mode))


def pack(rows, n, *, transpose=False):
    if any(len(v) != n for v in rows):
        raise ValueError("wrong vector dimension")
    values = list(itertools.chain.from_iterable(zip(*rows) if transpose else rows))
    if any(type(x) is not int or not -(1 << 63) <= x < 1 << 63 for x in values):
        raise ValueError("expected signed 64-bit integers")
    return (I64 * len(values)).from_buffer(array("q", values))


def quadratic(g, rows):
    terms = [(i, j, c) for i, row in enumerate(g) for j, c in enumerate(row) if c]
    return [sum(c * v[i] * v[j] for i, j, c in terms) for v in rows]


def evaluate(g, rows, mode):
    n = len(g)
    q = (I64 * len(rows))()
    rc = LIB.gram_eval(mode, n, pack(g, n), len(rows), pack(rows, n, transpose=True), q)
    return rc, list(q)


def verify(g, rows, target, mode=AUTO, *, mask=0, minimal=True, relevant=False):
    n = len(g)
    return LIB.gram_verify(mode, n, pack(g, n), target, mask, minimal, relevant,
                           len(rows), pack(rows, n))


def enumerate_ball(g, target, cap):
    n = len(g)
    rows = (I64 * (cap * n))()
    count = SIZE()
    rc = LIB.gram_enumerate(n, pack(g, n), target, cap, rows, ct.byref(count))
    return rc, sorted(rows[i*n:(i+1)*n] for i in range(count.value))


def babai(g, rows, h, threshold, mode):
    n, m = len(g), len(rows)
    z, q, hit = (I64 * (m*n))(), (I64 * m)(), (ct.c_uint8 * m)()
    rc = LIB.gram_babai(mode, n, pack(g, n), m, pack(rows, n, transpose=True),
                        h, threshold, z, q, hit)
    return rc, [z[j::m] for j in range(m)], list(q), list(hit)


def nearest_planes(g, rows, h):
    # Orthogonalize basis-coordinate unit vectors in the g inner product.
    def inner(a, b):
        return sum(a[i]*g[i][j]*b[j] for i in range(n) for j in range(n))

    n = len(g)
    orthogonal, norms = [], []
    for i in range(n):
        u = [Fraction(i == j) for j in range(n)]
        for v, norm in zip(orthogonal, norms):
            c = inner(u, v) / norm
            u = [x-c*y for x, y in zip(u, v)]
        norms.append(inner(u, u))
        orthogonal.append(u)
    planes = [[sum(g[i][j]*u[j] for j in range(n)) / norm for i in range(n)]
              for u, norm in zip(orthogonal, norms)]
    solutions, residuals = [], []
    for row in rows:
        z, r = [0] * n, list(row)
        for k in reversed(range(n)):
            x = sum(v*y for v, y in zip(r, planes[k])) / h
            z[k] = math.floor(x + Fraction(1, 2))
            r[k] -= h*z[k]
        solutions.append(z)
        residuals.append(r)
    return solutions, quadratic(g, residuals)


def batch(n, count):
    return [[((k+23)*(i+17)*(k+91*i+3) % 200003) - 100001
             for i in range(n)] for k in range(count)]


DENSE = [[(i+1)*(j+1) + int(i == j) for j in range(8)] for i in range(8)]


class NativeTests(unittest.TestCase):
    def test_dispatch(self):
        if PORTABLE:
            self.assertEqual(MODES, (SCALAR, AUTO))
        self.assertIn(SCALAR, MODES)
        self.assertIn(AUTO, MODES)
        for mode in (-1, AVX2, AVX512F, 4):
            if mode not in MODES:
                self.assertEqual(evaluate([[1]], [[2]], mode)[0], UNSUPPORTED)
                self.assertEqual(babai([[1]], [[1]], 2, 1, mode)[0], UNSUPPORTED)

    def check_shell(self, g, rows, value, minimal):
        oracle = quadratic(g, rows)
        self.assertEqual(oracle, [value]*len(rows))
        for mode in MODES:
            self.assertEqual(evaluate(g, rows, mode), (OK, oracle))
            self.assertEqual(verify(g, rows, value, mode, minimal=minimal), OK)

    def test_roots(self):
        self.assertEqual([len(x["roots"]) for x in ROOTS], [6, 12, 24, 72, 126, 240])
        for record in ROOTS:
            self.check_shell(record["gram"], record["roots"], 2, True)
        e8 = ROOTS[-1]
        self.assertEqual(len(e8["norm4"]), 2160)
        self.check_shell(e8["gram"], e8["norm4"], 4, False)

    def test_duals(self):
        for record in ROOTS:
            dual = record["dual"]

            def scaled(value):
                x = Fraction(value) * record["determinant"]
                self.assertEqual(x.denominator, 1)
                return x.numerator

            g = [[scaled(x) for x in row] for row in dual["gram"]]
            self.check_shell(g, dual["vectors"], scaled(dual["minimum"]), True)

    def test_complete_balls(self):
        for record in ROOTS:
            g = record["gram"]
            expected = sorted(record["roots"] + record.get("norm4", []) + [[0]*len(g)])
            limit = 4 if "norm4" in record else 2
            self.assertEqual(enumerate_ball(g, limit, len(expected)), (OK, expected))

    def test_skew_ball(self):
        # Inverse diagonal entries <= 11/10 bound all |coordinates| by 3.
        g = [[5, 4, -2], [4, 5, -3], [-2, -3, 3]]
        box = list(itertools.product(range(-3, 4), repeat=3))
        q = quadratic(g, box)
        for limit in range(9):
            expected = [list(v) for v, value in zip(box, q) if value <= limit]
            self.assertEqual(enumerate_ball(g, limit, len(expected)), (OK, expected))

    def test_cosets(self):
        for record in ROOTS[:3]:
            g = record["gram"]
            classes = record["cosets"]
            self.assertEqual([c["mask"] for c in classes], list(range(1, 1 << len(g))))
            for c in classes:
                rows = c["vectors"]
                parity = {sum((x & 1) << i for i, x in enumerate(v)) for v in rows}
                self.assertEqual(parity, {c["mask"]})
                self.assertEqual(quadratic(g, rows), [c["minimum"]] * len(rows))
                for mode in MODES:
                    self.assertEqual(verify(g, rows, c["minimum"], mode, mask=c["mask"],
                                            relevant=c["relevant"]), OK)

    def test_forged_claims(self):
        g, rows = ROOTS[0]["gram"], ROOTS[0]["roots"]
        for bad in (rows[:-1], rows[::-1], [rows[1]] + rows[1:], [[0, 0]]):
            self.assertEqual(verify(g, bad, 2), MISMATCH)
        self.assertEqual(verify(g, [[-3, 0], [3, 0]], 18, mask=1, relevant=True), MISMATCH)
        self.assertEqual(verify(g, [[-1, 0], [1, 0]], 2, mask=2, relevant=True), MISMATCH)
        self.assertEqual(verify([[1]], [[-2], [2]], 4), MISMATCH)
        tied = [[-1, -1], [-1, 1], [1, -1], [1, 1]]
        g = [[1, 0], [0, 1]]
        self.assertEqual(verify(g, tied, 2, mask=3, relevant=True), MISMATCH)
        self.assertEqual(verify(g, tied[1:3], 2, mask=3, relevant=True), MISMATCH)
        self.assertEqual(verify(g, tied, 2, mask=3), OK)

    def test_dense_and_tails(self):
        for g in [DENSE] + [r["gram"] for r in ROOTS]:
            rows = batch(len(g), 16387 if g == DENSE else 1031)
            oracle = quadratic(g, rows)
            for mode in MODES:
                self.assertEqual(evaluate(g, rows, mode), (OK, oracle))
        for m in range(17):
            rows = batch(8, m)
            for mode in MODES:
                self.assertEqual(evaluate(DENSE, rows, mode), (OK, quadratic(DENSE, rows)))

    def test_integer_bounds(self):
        top = (1 << 31) - 1
        for mode in MODES:
            for sign in (-1, 1):
                g = [[sign, 0], [0, sign]]
                rows = [[top, -top]] * 17
                self.assertEqual(evaluate(g, rows, mode), (OK, [sign*2*top**2]*17))
            for g, rows in (([[2]], [[top]]), ([[1]], [[-(1 << 63)]]),
                            ([[1 << 31]], [[0]]), ([[-(1 << 63)]], [[1]]),
                            ([[top, 1], [1, top]], [[0, 0]]),
                            ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [[top]*3])):
                self.assertEqual(evaluate(g, rows, mode)[0], RANGE)

    def test_invalid_inputs(self):
        for g in ([], [[0]], [[-1]], [[1, 1], [1, 1]], [[2, 0], [1, 2]],
                  [[1]*9 for _ in range(9)]):
            self.assertEqual(enumerate_ball(g, 2, 1)[0], INVALID)
        for g in ([[1 << 21]], [[2048, 0], [0, 2048]]):
            self.assertEqual(enumerate_ball(g, 2, 1)[0], RANGE)
        for limit in (-1, 4097):
            self.assertEqual(enumerate_ball([[1]], limit, 1)[0], RANGE)
        self.assertEqual(enumerate_ball([[1]], 1, 2)[0], FULL)
        self.assertEqual(verify([[1]], [[1]], 1, mask=2), INVALID)
        self.assertEqual(verify([[1]], [[1]], 1, mask=1, minimal=False), INVALID)
        self.assertEqual(verify([[1]], [], 1), INVALID)
        self.assertEqual(LIB.gram_eval(AUTO, 1, None, 1, None, None), INVALID)

    def test_babai(self):
        for g in ([[1]], DENSE, *(r["gram"] for r in ROOTS)):
            n = len(g)
            rows = batch(n, 129) + [[17]*n, [-17]*n]
            for h in (31, 34):
                z, q = nearest_planes(g, rows, h)
                threshold = sorted(q)[len(rows)//2]
                hit = [int(value <= threshold) for value in q]
                for mode in MODES:
                    self.assertEqual(babai(g, rows, h, threshold, mode), (OK, z, q, hit))

    def test_invalid_babai(self):
        for h, t, rc in ((0, 1, INVALID), (1, -1, INVALID), (1 << 31, 1, RANGE)):
            self.assertEqual(babai([[1]], [[1]], h, t, AUTO)[0], rc)
        self.assertEqual(babai([[1]], [[1 << 31]], 2, 1, AUTO)[0], RANGE)
        self.assertEqual(babai([[0]], [[1]], 2, 1, AUTO)[0], INVALID)


def benchmark():
    def median_ns(call, repetitions):
        samples = []
        for _ in range(5):
            start = perf_counter_ns()
            for _ in range(repetitions):
                call()
            samples.append((perf_counter_ns() - start) / repetitions)
        return statistics.median(samples) / count

    for screen, count in [(False, 65539), (True, 4099)]:
        rows = batch(8, count)
        matrix = pack(DENSE, 8)
        inputs = pack(rows, 8, transpose=True)
        q = (I64 * count)()
        if screen:
            label = "Babai"
            h = 34
            solutions, expected = nearest_planes(DENSE, rows, h)
            threshold = sorted(expected)[count//2]
            hits = [int(value <= threshold) for value in expected]
            z, hit = (I64 * (8 * count))(), (ct.c_uint8 * count)()

            def screen_python():
                points, values = nearest_planes(DENSE, rows, h)
                return points, values, [int(v <= threshold) for v in values]

            python_ns = median_ns(screen_python, 1)
        else:
            label = "Gram"
            expected = quadratic(DENSE, rows)
            python_ns = median_ns(lambda: quadratic(DENSE, rows), 1)
        print(f"{label} dense 8D batch of {count} vectors, Python {python_ns:.2f} ns/vector")
        timings = {}
        for mode in MODES:
            if mode == AUTO:
                continue

            def call():
                if screen:
                    rc = LIB.gram_babai(mode, 8, matrix, count, inputs, h, threshold, z, q, hit)
                else:
                    rc = LIB.gram_eval(mode, 8, matrix, count, inputs, q)
                if rc != OK:
                    raise RuntimeError("range or dispatch failure")

            call()
            timings[mode] = median_ns(call, 8)
            if list(q) != expected:
                raise RuntimeError("native benchmark disagrees with Python")
            if screen and (list(hit) != hits or list(z) != list(pack(solutions, 8, transpose=True))):
                raise RuntimeError("incorrect nearest-plane screening")
            ns = timings[mode]
            print(f"{NAMES[mode]} {ns:.2f} ns/vector, {python_ns/ns:.2f}x vs Python, "
                  f"{timings[SCALAR]/ns:.2f}x vs scalar")
    divisor = 1024 if sys.platform == "darwin" else 1
    print(f"Peak RSS {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // divisor} KiB")


if __name__ == "__main__":
    if sys.argv[1:] == ["--bench"]:
        benchmark()
    else:
        print("Testing paths", ", ".join(NAMES[i] for i in MODES))
        unittest.main()
