"""Finite Fourier–Galerkin heat flow in an orthonormal periodic basis."""

from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from spectral import fourier


class FourierTests(unittest.TestCase):
    def test_sharp_cutoff(self):
        for cutoff in (1, 4, 7, 32):
            for delta in (Q(-1, 1000), 0, Q(1, 1000)):
                explicit, cn = fourier.heat_symbols(cutoff, Q(2 + delta) / cutoff**2)
                self.assertEqual(explicit[-1], -1 - delta)
                self.assertEqual(max(map(abs, explicit)) <= 1, delta <= 0)
                self.assertEqual(explicit, explicit[::-1])
                self.assertEqual(max(map(abs, cn)), 1)
                self.assertEqual(cn[cutoff], 1)

    def test_dissipation_identity(self):
        for dt in (Q(1, 8), Q(63, 500), 1000):
            _, cn = fourier.heat_symbols(4, dt)
            for k, gain in enumerate(cn, start=-4):
                self.assertEqual(1 - gain**2, dt * k**2 * (1 + gain)**2 / 2)

    def test_invalid_parameters(self):
        for args in ((0, 1), (True, 1), (2, 0.5), (2, -1)):
            with self.assertRaises(ValueError):
                fourier.heat_symbols(*args)


if __name__ == "__main__":
    unittest.main()
