"""Independent identities for cyclotomic and period coefficients."""

from math import gcd
from unittest import TestCase

from galois.periods import cyclotomics, rows
from galois.poly import add, mul


class PeriodTests(TestCase):
    def test_degrees_and_reciprocity(self):
        phi = cyclotomics()
        self.assertEqual(tuple(phi), tuple(range(1, 31)))
        self.assertEqual(phi[1], (-1, 1))
        for n, f in phi.items():
            with self.subTest(n=n):
                self.assertEqual(len(f) - 1, sum(gcd(j, n) == 1 for j in range(n)))
                if n > 1:
                    self.assertEqual(f, f[::-1])
        self.assertEqual(phi[30], (1, 1, 0, -1, -1, -1, 0, 1, 1))
        with self.assertRaises(ValueError):
            cyclotomics(0)

    def test_real_period_polynomial(self):
        # z^8 m(z + 1/z) = Phi_17(z) in Z[z]. Evaluate after clearing
        # denominators to check every coefficient, including the leading one.
        line, = (s for s in rows() if s.startswith("PERIOD 2 "))
        coeffs = tuple(map(int, line.split()[3:]))
        self.assertEqual(len(coeffs), 9)
        result, power = (0,), (1,)
        for j, a in enumerate(coeffs):
            result = add(result, mul((0,) * (8 - j) + (a,), power))
            power = mul(power, (1, 0, 1))
        self.assertEqual(result, (1,) * 17)

    def test_period_tree(self):
        lines = list(rows())
        self.assertEqual(len(lines), 30 + 4 + 15)
        self.assertIn("PERIOD 8 2 -4 1 1", lines)
        self.assertIn("PERIOD 4 4 1 -1 -6 1 1", lines)
        self.assertIn("SPLIT 8 0 -4", lines)
        for j in range(2):
            self.assertIn(f"SPLIT 4 {j} -1 0", lines)
        # The two-term siblings multiply to the next four-term period.
        for j, coordinates in enumerate(("0 0 1 0", "0 0 0 1", "-1 -1 -1 -1", "0 1 0 0")):
            self.assertIn(f"SPLIT 2 {j} {coordinates}", lines)
        for j in range(8):
            self.assertIn(f"SPLIT 1 {j} 1 0 0 0 0 0 0 0", lines)
