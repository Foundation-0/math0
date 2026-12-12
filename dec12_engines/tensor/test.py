"""Replay cut, lattice, compression and C11 checks under isolated Python."""

import math
import os
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import coding
import oracle

BINARY = Path(os.environ.get("ENGINE_BIN", HERE)).resolve() / "tensor"


def run_c(*args, samples=(), invalid=False):
    data = "\n".join(" ".join(map(str, row)) for row in samples)
    result = subprocess.run([str(BINARY), *map(str, args)], text=True, input=data,
                            capture_output=True, check=False)
    if result.returncode != (2 if invalid else 0):
        raise RuntimeError(f"Unexpected tensor {args} status {result.returncode} {result.stderr}")
    return result.stdout


def rank(matrix):
    basis = {}
    for row in matrix:
        for j in range(len(row)):
            entry = row[j]
            if entry:
                if j not in basis:
                    basis[j] = [x / entry for x in row]
                    break
                row = [x - entry * y for x, y in zip(row, basis[j])]
    return len(basis)


class Cut(unittest.TestCase):
    def test_ceil(self):
        for r, b, q, num, den in [(30, 6, 4, 0, 1), (32, 8, 4, 1, 16),
                                  (22, 7, 1, 99, 100), (55, 0, 9, 1, 3)]:
            e = num / den
            u = 1 - e * e
            estimate = u * r * (q - math.log2(1 + e / math.sqrt(u))) / (q + b)
            value = float(run_c("bound", r, b, q, num, den))
            self.assertTrue(math.isclose(value, estimate, rel_tol=1e-13))
            self.assertEqual(oracle.lower_rank(r, b, q, Q(num, den)**2),
                             max(1, math.ceil(value)))
        for sign, expected in [(-1, 9), (0, 8), (1, 8)]:
            self.assertEqual(oracle.lower_rank(32, 1, 3, Q(1, 2) + Q(sign, 2**180)),
                             expected)

    def test_witness(self):
        found = []
        for r, q, tolerance, max_b in [(32, 4, Q(1, 256), 16), (12, 1, Q(1, 2), 4),
                                        (9, 10, Q(1, 3), 30), (7, 2, Q(0), 6)]:
            for b, lower, upper, grid, keep, achieved in oracle.frontier(r, q, tolerance, max_b):
                z, g, e = oracle.witness(r, grid, q, keep)
                self.assertLessEqual(grid, b)
                self.assertEqual(rank(z), upper)
                self.assertLessEqual(lower, upper)
                self.assertLessEqual(achieved, tolerance)
                self.assertEqual(sum(x*x for row in e for x in row), r * achieved)
                if r == 32 and lower == upper:
                    found.append((b, lower))
                native = run_c("witness", r, grid, q, keep)
                self.assertEqual(list(map(int, native.split())), [x*2**grid for row in z for x in row])
                for i in range(r):
                    for j in range(r):
                        self.assertEqual((g[i][j] / 2**q).denominator, 1)
                        self.assertEqual(z[i][j] + g[i][j] + e[i][j], int(i == j))
        self.assertEqual(found, [(0, 32), (4, 16), (8, 11), (12, 8), (16, 7)])

    def test_reject(self):
        for params in [(0, 2, 1, 0), (1, -1, 2, 0), (2, 2, 0, 0), (2, 0, 1, 1)]:
            with self.assertRaises(ValueError):
                oracle.lower_rank(*params)
        run_c("bound", 1, 1, 1, 1, 1, invalid=True)
        run_c("witness", 3, 31, 2, 2, invalid=True)
        run_c("witness", 2, 1, "2.5", 1, invalid=True)


class Codec(unittest.TestCase):
    def compare(self, data, f, b, q, k, modular):
        factors, wraps = coding.encode(data, f, b, q, k, modular)
        native = run_c("encode", len(data), len(data[0]), f, b, q, k, int(modular),
                       samples=data)
        rows = [list(map(int, row.split())) for row in native.splitlines()]
        self.assertEqual(rows, [v for pair in factors for v in pair] + wraps)
        return coding.measure(data, f, b, q, factors, wraps, modular)

    def test_native(self):
        m = 1 << 26
        for data, f, b, q, k in [([[0, 0]], 1, 1, 3, 1),
                                 ([[m, -m, 0], [m-1, m, -m]], 12, 12, 10, 2),
                                 ([[-1, 1, -3, 3]], 0, 0, 1, 0),
                                 (coding.synthetic(False, 11, n=9), 10, 6, 3, 4)]:
            for modular in (False, True):
                self.compare(data, f, b, q, k, modular)
        self.assertEqual(self.compare([[1024, 512], [256, 128]], 10, 6, 4, 1, True).error2, 0)
        for bad in [[], [[m + 1]], [[1, 2]], [["7" * 40]]]:
            run_c("encode", 1, 1, 10, 6, 4, 1, 1, samples=bad, invalid=True)

    def test_baselines(self):
        diag = [[0, 3], [4, 0]]
        self.assertEqual([p.error2 for p in coding.svd(diag)], [Q(9, 25), 0])
        self.assertEqual(coding.uniform([[0, 1, -1]], 2).error2, 0)
        self.assertEqual(coding.uniform([[1, 2]], 2).error2, Q(1, 5))

    def test_crossover(self):
        data = coding.synthetic(True, 16)
        winners = coding.best(coding.sweep(data), 2080)
        win = self.compare(data, 10, 10, 2, 2, True)
        self.assertEqual(winners["wrap"], win)
        self.assertEqual((win.bits, win.error2), (1207, Q(141175, 21433211028)))
        for method in ("uniform", "svd32", "plain-factor"):
            self.assertLess(win.error2, winners[method].error2)

        data = coding.synthetic(False, 16)
        points = list(coding.sweep(data))
        low, high = [coding.best(points, n) for n in (6176, 7200)]
        win = self.compare(data, 10, 10, 2, 8, True)
        self.assertEqual(low["wrap"], win)
        self.assertEqual(high["wrap"], win)
        self.assertLess(win.error2, low["uniform"].error2)
        self.assertGreater(win.error2, high["uniform"].error2)


if __name__ == "__main__":
    unittest.main()
