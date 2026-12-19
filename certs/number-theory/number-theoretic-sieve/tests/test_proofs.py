"""Check positive proofs, specific forgery mechanisms and exact rounding."""

import sys
import unittest
from copy import deepcopy
from math import gcd, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import proofs


class ProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(proofs.records())

    def test_all_proofs(self):
        self.assertEqual(len(self.rows), 17)
        for row in self.rows:
            with self.subTest(n=row["n"]):
                self.assertIsNone(proofs.verify(row))

    def test_word_widths_and_subtree(self):
        for kind in ("pratt", "pocklington"):
            widths = [r["n"].bit_length() for r in self.rows if r["kind"] == kind]
            self.assertEqual(widths, [64, 128])
        root, large = self.rows[:2]
        self.assertIn(root, [f["proof"] for f in large["factors"]])

    def test_forged_root_below_parent(self):
        bad = deepcopy(self.rows[1])
        child = bad["factors"][-1]["proof"]
        n = child["n"]
        child["g"] = pow(child["g"], 2, n)
        self.assertEqual(pow(child["g"], n - 1, n), 1)
        with self.assertRaisesRegex(ValueError, "non-primitive"):
            proofs.verify(bad)

    def test_incomplete_and_duplicate_pratt_factors(self):
        bad = proofs.pratt(17)
        factor = bad["factors"][0]
        factor["e"] = 2
        with self.assertRaises(ValueError):
            proofs.verify(bad)
        bad["factors"].append(deepcopy(factor))
        with self.assertRaises(ValueError):
            proofs.verify(bad)

    def test_wrong_known_factor(self):
        bad = deepcopy(self.rows[2])
        bad["factors"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            proofs.verify(bad)

    def test_insufficient_factor_bound(self):
        row = self.rows[4]
        self.assertEqual(row["n"], 13 * 19)
        self.assertLessEqual(row["F"], isqrt(row["n"]))
        bad = dict(row, kind="pocklington")
        del bad["divisor"]
        with self.assertRaisesRegex(ValueError, "insufficient F"):
            proofs.verify(bad)

    def test_pocklington_needs_gcd(self):
        bad = deepcopy(self.rows[4])
        bad["factors"][0]["a"] = 27
        self.assertEqual(pow(27, 246, 247), 1)
        x = pow(27, 123, 247)
        self.assertNotEqual(x, 1)
        self.assertEqual(gcd(x - 1, 247), 13)
        with self.assertRaisesRegex(ValueError, "Pocklington gcd"):
            proofs.verify(bad)

    def test_korselt_and_fermat(self):
        rows = [r for r in self.rows if r["kind"] == "carmichael"]
        self.assertEqual(sum(r["units"] for r in rows), 18744)
        for row in rows:
            n = row["n"]
            self.assertTrue(all((n - 1) % (p - 1) == 0 for p in row["primes"]))
            self.assertEqual(pow(2, n - 1, n), 1)
            self.assertFalse(proofs.strong(n, 2))

    def test_fermat_pseudoprime_is_not_enough(self):
        bad = dict(kind="carmichael", n=341, primes=[11, 31], units=300, witness=2)
        self.assertEqual(pow(2, 340, 341), 1)
        with self.assertRaisesRegex(ValueError, "Korselt"):
            proofs.verify(bad)

    def test_strong_obstructions(self):
        for index, n in enumerate((2047, 1373653, 25326001, 3215031751), start=1):
            for a in (2, 3, 5, 7)[:index]:
                self.assertTrue(proofs.strong(n, a))
            self.assertFalse(proofs.strong(n, (2, 3, 5, 7, 11)[index]))
            for bases in (7, 12):
                self.assertFalse(proofs.is_prime64(n, bases))

    def test_miller_rabin_bounds(self):
        for bad in (-1, 1 << 64, 3.0, True):
            with self.assertRaises(ValueError):
                proofs.is_prime64(bad)
        for count in (0, 1, 6, 7.0, 13):
            with self.assertRaises(ValueError):
                proofs.is_prime64(2, count)
        for bases in (7, 12):
            for n in range(1000):
                prime = n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))
                self.assertEqual(proofs.is_prime64(n, bases), prime)
            self.assertTrue(proofs.is_prime64(2**64 - 59, bases))
            self.assertFalse(proofs.is_prime64(2**64 - 1, bases))

    def test_exact_rounding_and_fermat_drift(self):
        row = self.rows[-1]
        n, g = row["n"], row["proof"]["g"]
        self.assertEqual(g * g, 9007219256389641)
        self.assertEqual((row["exact"], row["rounded"]), (4, 3))
        self.assertEqual(pow(g, n - 1, n), 1)
        self.assertEqual(row["fermat"], n - 1)
        # Exercise both directions of halfway rounding, including a carry.
        for product in (2**53 - 1, 2**53 + 1, 2**53 + 3, 2**54 - 1, 2**54 + 6):
            self.assertEqual(proofs._rounded_mul(product, 1, n), int(float(product)) % n)

    def test_strict_record_types(self):
        invalid = [None, [], {}, dict(self.rows[0], extra=0), dict(self.rows[0], n=3.0),
                   dict(proofs.pratt(2), g=True), dict(self.rows[-1], exact=4.0)]
        for bad in invalid:
            with self.assertRaises(ValueError):
                proofs.verify(bad)


if __name__ == "__main__":
    unittest.main()
