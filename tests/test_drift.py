"""Cross-check binary64 examples against independent exact solvers."""

from fractions import Fraction as Q
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from spectral import drift, spatial, temporal


class ContrastTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.examples = {r["id"]: r for r in drift.records()}

    def test_heat_nyquist(self):
        r = self.examples["drift-heat"]
        nu = Q(r["ratio"])
        self.assertTrue(temporal.cfl("ftcs1", nu)["stable"])
        rounded = Q(float.fromhex(r["rounded_ratio"]))
        self.assertEqual(rounded - nu, Q(1, 2**53))
        self.assertFalse(temporal.cfl("ftcs1", rounded)["stable"])
        self.assertEqual(Q(float.fromhex(r["rounded_factor"])), -1 - Q(1, 2**51))

    def test_green_function_sign(self):
        r = self.examples["drift-grounded"]
        a = [list(map(Q, row)) for row in r["matrix"]]
        self.assertEqual([list(map(float, row)) for row in a], a)
        inv = spatial.inverse(a)
        self.assertEqual([row[-1] for row in inv], [2**49] * 3)
        self.assertEqual(float.fromhex(r["rounded_inverse_diagonal"]), -(2**51))
        self.assertTrue(all(x > 0 for row in inv for x in row))

    def test_scalar_cayley_drift(self):
        r = self.examples["drift-cayley"]
        self.assertEqual(temporal.cayley([[1]], 1)[0][0], list(map(Q, r["factor"])))
        self.assertEqual(r["steps"], 65536)
        self.assertEqual(r["norm2"], "1")
        self.assertEqual(Q(float.fromhex(r["norm2_error"])), Q(13845, 2**52))
        self.assertEqual(drift._power(3, 4, 3), (-117, 44))


if __name__ == "__main__":
    unittest.main()
