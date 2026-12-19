"""Independent arithmetic checks for the multistep and binary32 witnesses."""

import struct
import sys
import unittest
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import obstructions


def _struct_round(value):
    return F(struct.unpack(">f", struct.pack(">f", value))[0])


class MultistepTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {row["id"]: row for row in obstructions.records()}

    def test_bdf_coefficients(self):
        numerators = {
            1: (1, [-1, 1]),
            2: (2, [1, -4, 3]),
            3: (6, [-2, 9, -18, 11]),
            7: (420, [-60, 490, -1764, 3675, -4900, 4410, -2940, 1089]),
        }
        for k, (scale, values) in numerators.items():
            row = self.rows[f"bdf{k}"]
            self.assertEqual([scale * F(c) for c in row["rho"]], values)
            self.assertEqual(row["sigma"], ["0"] * k + ["1"])
            self.assertEqual(row["defect"], ["0"] * (k + 1) + [str(F(-1, k + 1))])
            self.assertEqual(row["order"], k)

    def test_zero_stable_factorizations(self):
        for k, roots in ((1, ["1"]), (2, ["1", "1/3"])):
            row = self.rows[f"bdf{k}"]
            self.assertEqual(row["roots"], roots)
            self.assertTrue(row["zero_stable"])
            self.assertTrue(row["a_stable"])
        self.assertEqual(self.rows["bdf3"]["parasitic_modulus_squared"], "2/11")
        self.assertTrue(self.rows["bdf3"]["zero_stable"])
        self.assertFalse(self.rows["bdf7"]["zero_stable"])

    def test_positive_real_part(self):
        for x, y in [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(-1, 3), F(1, 2))]:
            values = [1 - x, (1 - x)**2 + (1 - x*x - y*y) / 2]
            for k, value in enumerate(values, 1):
                a, b, c, d = map(F, self.rows[f"bdf{k}"]["real_coefficients"])
                self.assertEqual(a + b*x + c*x*x + d*y*y, value)
                self.assertEqual(value == 0, x == 1 and y == 0)
                self.assertGreaterEqual(value, 0)

    def test_bdf3_instability(self):
        row = self.rows["bdf3"]
        x, y = map(F, row["zeta"])
        norm = x*x + y*y
        self.assertEqual(norm, F(18, 17))
        a, b = 1 - x/norm, y/norm  # 1 - 1/zeta
        real = a + (a*a - b*b)/2 + a**3/3 - a*b*b
        imag = b + a*b + a*a*b - b**3/3
        self.assertEqual(list(map(F, row["z"])), [real, imag])
        self.assertLess(real, 0)
        self.assertFalse(row["a_stable"])

    def test_bdf7_isolation_by_integer_expansion(self):
        # Independently expand 420*N^7*rho((c+t)/N), where |t| = 1.
        # All coefficients are Gaussian integers.
        disk = self.rows["bdf7"]["disk"]
        n = 10**6
        a, b = 76805, 1019329
        self.assertEqual(list(map(F, disk["center"])), [F(a, n), F(b, n)])
        self.assertEqual(F(disk["radius"]), F(1, n))
        self.assertEqual(F(disk["modulus_lower"]), F(b - 1, n))
        self.assertGreater(b - 1, n)
        powers = [(1, 0)]
        for _ in range(7):
            x, y = powers[-1]
            powers.append((a*x - b*y, a*y + b*x))

        poly = [int(420 * F(v)) for v in self.rows["bdf7"]["rho"]]
        remainder = linear = 0
        for j in range(8):
            real, imag = (
                sum(poly[k] * n**(7-k) * comb(k, j) * powers[k-j][i]
                    for k in range(j, 8)) for i in (0, 1)
            )
            if j == 1:
                linear = max(abs(real), abs(imag))
            else:
                remainder += abs(real) + abs(imag)

        self.assertEqual(F(linear, 420 * n**7), F(disk["linear_lower"]))
        self.assertEqual(F(remainder, 420 * n**7), F(disk["remainder_upper"]))
        self.assertGreater(linear, remainder)
        self.assertEqual(disk["root_count"], 1)

    def test_invalid_isolating_disks(self):
        row = self.rows["bdf7"]
        rho = list(map(F, row["rho"]))
        center = tuple(map(F, row["disk"]["center"]))
        for c, r in [
            (center, F(0)),
            (center, F(1, 10)),
            (center, F(1, 10**8)),
            ((F(0), F(2)), F(1, 10**6)),
        ]:
            with self.assertRaises(ValueError):
                obstructions._isolate_exterior_root(rho, c, r)

    def test_dahlquist_order_obstruction(self):
        row = self.rows["dahlquist"]
        a, b, c = map(F, row["required_cayley_coefficients"])
        # exp(a*s+b*s^2+c*s^3) has to agree with (1+s)/(1-s).
        self.assertEqual([a, b + a*a/2, c + a*b + a**3/6], [2, 2, 2])
        self.assertGreater(c, F(row["cubic_upper_bound_if_a_stable_and_quadratic_zero"]))
        self.assertEqual(row["max_a_stable_order"], 2)


class Binary32Tests(unittest.TestCase):
    def test_tie_and_range_handling(self):
        r = obstructions._binary32
        ulp = F(1, 2**23)
        self.assertEqual(r(1 + ulp/2), 1)
        self.assertEqual(r(-1 - 3*ulp/2), -1 - 2*ulp)
        self.assertEqual(r(F(1, 2**150)), 0)
        self.assertEqual(r(F(3, 2**150)), F(1, 2**148))
        self.assertEqual(r(2**128 - 2**104), 2**128 - 2**104)
        with self.assertRaises(OverflowError):
            r(2**128 - 2**103)
        with self.assertRaises(TypeError):
            r(1.5)

    def test_struct_rounding_replay(self):
        r = _struct_round
        for row in obstructions.records()[-2:]:
            h = F(row["step"])
            diagonal, off_diagonal = F(row["diagonal"]), F(row["off_diagonal"])
            self.assertEqual(diagonal - off_diagonal, 1 + h)
            self.assertEqual(diagonal + off_diagonal, 1 + h * 10**8)
            d, u, b = map(r, (diagonal, off_diagonal, 1 + h))
            self.assertEqual(d, F(row["rounded_diagonal"]))
            self.assertEqual(u, F(row["rounded_off_diagonal"]))
            m = r(u / d)
            p = r(d - r(m * u))
            s = r(-b - r(m * b))
            self.assertEqual([str(m), str(p), str(s)],
                             [row["multiplier"], row["pivot"], row["reduced_rhs"]])
            if h == 1:
                self.assertEqual((d, u, p, s), (50000000, 50000000, 0, -4))
                self.assertIsNone(row["rounded_solution"])
            else:
                y = r(s / p)
                x = r(r(b - r(u*y)) / d)
                self.assertEqual([str(x), str(y)], row["rounded_solution"])
                self.assertEqual(x - y, F(3, 2))
                self.assertEqual(row["relative_slow_error"], "1/4")


if __name__ == "__main__":
    unittest.main()
