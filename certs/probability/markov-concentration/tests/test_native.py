"""Independent integer and Fraction checks of every supported kernel."""

import ctypes as ct
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from markovcert import native

S = native.SCALE
SIZES = (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 23, 31, 32, 33, 47, 63, 64, 65, 129)


def split(n, seed, total=S):
    """Deterministic unequal shares, including small low-bit remainders."""
    points = [0, total]
    for _ in range(n - 1):
        seed = (1664525 * seed + 1013904223) % (1 << 32)
        points.append(seed % (total + 1))
    points.sort()
    return tuple(y - x for x, y in zip(points, points[1:]))


def refresh(n):
    """Stay put or resample from a nonuniform stationary law with equal odds."""
    pi = tuple(2 * x for x in split(n, 71, S // 2))
    P = [[v // 2 + (S // 2 if i == j else 0) for j, v in enumerate(pi)]
         for i in range(n)]
    return P, pi


def cycle(n):
    return [[(S // 2 if j == i else S // 4 if (i - j) % n in (1, n - 1) else 0)
             for j in range(n)] for i in range(n)]


class KernelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.isas = native.available()
        if "scalar" not in cls.isas:
            raise RuntimeError("missing scalar fallback")

    def test_dense_rollouts(self):
        for n in SIZES:
            P = [split(n, i + 13) for i in range(n)]
            kernels = [native.Kernel(isa, P) for isa in self.isas]
            v = split(n, 97)
            for _ in range(9):
                raw = native.step(P, v)
                w = native.project(raw)
                self.assertEqual(sum(raw), S**2)
                self.assertEqual(sum(w), S)
                self.assertTrue(all(abs(a - b * S) < S for a, b in zip(raw, w)))
                for k in kernels:
                    self.assertEqual(k.step(v), raw)
                    self.assertEqual(k.project(raw), w)
                    self.assertEqual(k.l1(v, w), native.l1(v, w))
                v = w

    def test_exact_lazy_cycle_mixing(self):
        # Fifteen dyadic steps from a point mass fit in Q30 with zero rounding.
        n = 32
        kernels = [native.Kernel(isa, cycle(n)) for isa in self.isas]
        pi = (S // n,) * n
        v = (S,) + (0,) * (n - 1)
        law = [Fraction(x, S) for x in v]
        previous = Fraction(1)
        for _ in range(15):
            law = [(law[i - 1] + 2 * x + law[(i + 1) % n]) / 4
                   for i, x in enumerate(law)]
            tv = sum(abs(x - Fraction(1, n)) for x in law) / 2
            self.assertLess(tv, previous)
            previous = tv
            for k in kernels:
                raw = k.step(v)
                self.assertEqual([Fraction(x, S**2) for x in raw], law)
                self.assertTrue(all(x % S == 0 for x in raw))
                self.assertEqual(Fraction(k.l1(k.project(raw), pi), 2 * S), tv)
            v = tuple(int(x * S) for x in law)

    def test_extreme_values(self):
        for n in SIZES:
            v = (S,) + (0,) * (n - 1)
            w = v[::-1]
            P = [w] * n
            for isa in self.isas:
                k = native.Kernel(isa, P)
                self.assertEqual(k.step(v), (0,) * (n - 1) + (S**2,))
                self.assertEqual(k.l1(v, w), 0 if n == 1 else 2 * S)
                self.assertEqual(k.l1(w, w), 0)

    def test_cut_scans(self):
        for n in (2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 48, 63, 64):
            P, pi = refresh(n)
            full = (1 << n) - 1
            if n <= 9:
                masks = tuple(range(1, full))
            else:
                masks = (1, 1 << (n - 1), full ^ 1, full // 3, full // 2, full - 2)
            cuts = native.scan(P, pi, masks)
            for flow, mass in cuts:
                self.assertEqual(2 * flow, mass * (S - mass))
            for isa in self.isas:
                self.assertEqual(native.Kernel(isa, P).scan(pi, masks), cuts)

    def test_exhaustive_bottleneck(self):
        n = 8
        P = cycle(n)
        pi = [S // n] * n
        masks = range(1, (1 << n) - 1)
        for isa in self.isas:
            cuts = native.Kernel(isa, P).scan(pi, masks)
            self.assertEqual(native.bottleneck(masks, cuts), (Fraction(1, 8), 15))
        with self.assertRaises(ValueError):
            native.bottleneck([1], [])
        with self.assertRaises(ValueError):
            native.bottleneck([127], [(1, 7 * S // 8)])

    def test_reusable_calls_copy_inputs(self):
        for isa in self.isas:
            P, pi = refresh(9)
            k = native.Kernel(isa, P)
            v = list(pi)
            runner = k.prepare_step(v)
            P[0][0] = v[0] = 0
            self.assertEqual(tuple(runner()), tuple(x * S for x in pi))
            runner()[0] = 0
            self.assertEqual(tuple(runner()), tuple(x * S for x in pi))

    def test_invalid_sums_and_signs(self):
        for n in (2, 8, 9, 17):
            P, pi = refresh(n)
            invalid = [
                [S - 1] + [0] * (n - 1),
                [S + 1] + [0] * (n - 1),
                [-1, S + 1] + [0] * (n - 2),
                [S + 1] + [0] * (n - 2) + [-1],
                [-(1 << 31), (1 << 31) - 1] + [0] * (n - 2),
            ]
            if n >= 5:
                # A 32-bit row sum would accept this as one unit of mass.
                invalid.append([S] * 5 + [0] * (n - 5))
            for bad in invalid:
                altered = P[:-1] + [bad]
                with self.assertRaises(ValueError):
                    native.step(altered, pi)
                with self.assertRaises(ValueError):
                    native.l1(pi, bad)
                for isa in self.isas:
                    k = native.Kernel(isa, P)
                    with self.assertRaises(ValueError):
                        k.step(bad)
                    with self.assertRaises(ValueError):
                        k.l1(bad, pi)
                    with self.assertRaises(ValueError):
                        k.l1(pi, bad)
                    with self.assertRaises(ValueError):
                        native.Kernel(isa, altered).step(pi)

    def test_invalid_projection(self):
        k = native.Kernel("scalar", [[S, 0], [0, S]])
        for bad in ((-1, S**2 + 1), (S**2, 1 << 62), (0, S**2 - 1),
                    (S**2, (1 << 63) - 1), (0, S**2 + (1 << 64))):
            with self.assertRaises(ValueError):
                native.project(bad)
            with self.assertRaises(ValueError):
                k.project(bad)

    def test_invalid_scans(self):
        P, pi = refresh(9)
        for isa in self.isas:
            k = native.Kernel(isa, P)
            for masks in ([], [-1], [0], [511], [512], [1, 2, 512], [True], [2**64 + 1]):
                with self.assertRaises(ValueError):
                    k.scan(pi, masks)
                with self.assertRaises(ValueError):
                    native.scan(P, pi, masks)
            with self.assertRaises(ValueError):
                k.scan(pi[::-1], [1])
            with self.assertRaises(ValueError):
                native.Kernel(isa, [[S, 0], [0, S]]).scan([0, S], [1])
            with self.assertRaises(ValueError):
                native.Kernel(isa, cycle(65)).scan(split(65, 1), [1])

    def test_shape_and_type_guards(self):
        for P in ([], [[S, 0]], [[S], [S]]):
            with self.assertRaises(ValueError):
                native.Kernel("scalar", P)
        with self.assertRaises(ValueError):
            native.Kernel("unknown", [[S]])
        k = native.Kernel("scalar", [[S]])
        for v in ([], [S, 0], [S + 2**32], [S - 2**32], [float(S)], [True]):
            with self.assertRaises(ValueError):
                k.step(v)

    def test_c_argument_guards(self):
        lib = native._library()
        p = (ct.c_int32 * 1)(S)
        out = ct.c_int64()
        self.assertEqual(lib.mc_supported(123), 0)
        for isa, n, v in ((123, 1, p), (0, 0, p), (0, 4097, p), (0, 1, None)):
            self.assertEqual(lib.mc_step(isa, n, p, v, ct.byref(out)), 0)
            self.assertEqual(lib.mc_l1(isa, n, p, v, ct.byref(out)), 0)
        self.assertEqual(lib.mc_project(1, None, p), 0)


if __name__ == "__main__":
    unittest.main()
