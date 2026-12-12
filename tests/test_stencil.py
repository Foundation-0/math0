"""Full-grid integer comparisons, including tails, corners and extreme inputs."""

import ctypes as ct
from fractions import Fraction
from pathlib import Path
import random
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from spectral import stencil


def setUpModule():
    subprocess.run(["make", "-s", "-f", "native.mk", "native"], cwd=ROOT, check=True)


class StencilTests(unittest.TestCase):
    def test_single_steps(self):
        rng = random.Random(991)
        paths = ("auto", *stencil.native_paths())
        shapes = [(1, 1), (1, 8), (7, 1), (2, 2), (9, 33), (17, 65), (41, 43)]
        shapes += [(5, cols) for cols in range(2, 21)]
        for rows, cols in shapes:
            values = [rng.randrange(-(1 << 31), 1 << 31) for _ in range(rows * cols)]
            values[::3] = [-(1 << 31)] * len(values[::3])
            values[1::3] = [(1 << 31) - 1] * len(values[1::3])
            for op in stencil.OPERATORS:
                for boundary in stencil.BOUNDARIES:
                    args = values, rows, cols, op, boundary
                    expected = stencil.python_step(*args)
                    for path in paths:
                        with self.subTest(shape=(rows, cols), op=op, bc=boundary, path=path):
                            self.assertEqual(stencil.NativeStep(*args, path).evaluate(), expected)

    def test_rollouts(self):
        rng = random.Random(412)
        for rows, cols in ((4, 6), (10, 10), (19, 29)):
            values = [rng.randint(-17, 17) for _ in range(rows * cols)]
            for op in stencil.OPERATORS:
                for boundary in stencil.BOUNDARIES:
                    args = values, rows, cols, op, boundary, 5
                    expected = stencil.rollout(*args, "python")
                    for path in stencil.native_paths():
                        with self.subTest(shape=(rows, cols), op=op, bc=boundary, path=path):
                            self.assertEqual(stencil.rollout(*args, path), expected)

    def test_known_values(self):
        # A zero exterior preserves a one-point grid only through the center.
        for path in ("python", *stencil.native_paths()):
            result = [stencil.rollout([1], 1, 1, op, "dirichlet", 1, path)[0]
                      for op in stencil.OPERATORS]
            self.assertEqual(result, [-4, Fraction(-10, 3), Fraction(11, 2),
                                      Fraction(1, 2), Fraction(1, 2)])
            impulse = [0] * 9
            impulse[4] = 16
            self.assertEqual(stencil.rollout(impulse, 3, 3, "advdiff", "periodic", 1, path),
                             [0, 3, 0, 1, 8, 3, 0, 1, 0])
            for boundary in ("neumann", "periodic"):
                for op in ("laplace5", "laplace9"):
                    self.assertEqual(stencil.rollout([2] * 40, 4, 10, op, boundary, 1, path),
                                     [0] * 40)

    def test_invalid_inputs(self):
        for path in ("python", "scalar"):
            for args in (([], 0, 1, "heat", "dirichlet", 1),
                         ([2], 1, 2, "heat", "dirichlet", 1),
                         ([1], 1, 1, "other", "neumann", 1),
                         ([1], 1, 1, "heat", "other", 1),
                         ([1], 1, 1, "heat", "neumann", 0)):
                with self.assertRaises(ValueError):
                    stencil.rollout(*args, path)
            with self.assertRaises(TypeError):
                stencil.rollout([True], 1, 1, "heat", "dirichlet", 1, path)
        for value in (-(1 << 31) - 1, 1 << 31):
            with self.assertRaises(OverflowError):
                stencil.rollout([value], 1, 1, "heat", "neumann", 1)
        with self.assertRaises(OverflowError):
            stencil.rollout([1 << 30], 1, 1, "laplace5", "dirichlet", 2)
        with self.assertRaises(ValueError):
            stencil.rollout([0], 1, 1, "heat", "dirichlet", 1, "unknown")

    def test_c_errors_preserve_output(self):
        lib = stencil._library()
        sample, output = ct.c_int32(1), ct.c_int64(-7)
        for args in ((0, 1, 0, 0, 0), (1, 0, 0, 0, 0), (2, ct.c_size_t(-1).value, 0, 0, 0),
                     (1, 1, -1, 0, 0), (1, 1, 5, 0, 0), (1, 1, 0, 3, 0)):
            self.assertEqual(lib.stencil_apply(*args, sample, output), -1)
        self.assertEqual(lib.stencil_apply(1, 1, 0, 0, 0, None, output), -1)
        self.assertEqual(lib.stencil_apply(1, 1, 0, 0, 0, sample, None), -1)
        self.assertEqual(lib.stencil_apply(1, 1, 0, 0, 99, sample, output), -2)
        for index in range(len(stencil.PATHS)):
            if not lib.stencil_supported(index):
                self.assertEqual(lib.stencil_apply(1, 1, 0, 0, index, sample, output), -2)
        self.assertEqual(output.value, -7)


if __name__ == "__main__":
    unittest.main()
