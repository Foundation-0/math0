"""Local controls for multiplicity, smoothness and finite-field arithmetic."""

import sys
import unittest
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import curvecheck
from curves import artin_schreier, square
from field import Field
from frontier import annotate


def _trace_example():
    # Over F_9, Tr(x²)=0 at x=0 and x^4=-1. The other two fibres
    # have x²=-1 and x²=1. The first witness is (x^5+x)^6.
    high = [0] * 31
    high[6], high[18], high[30] = 1, 2, 1
    row = dict(kind="as", p=3, q=9, g=1, f=[0, 0, 1], branches=0)
    for group, label in (("raw", "baseline"), ("plain", "unshifted"), ("best", "optimized")):
        row[group] = [
            dict(target=0, coeffs=high.copy(), M=6, bound=5),
            dict(target=1, coeffs=[1, 0, 1], M=1, bound=2),
            dict(target=2, coeffs=[2, 0, 1], M=1, bound=2),
        ]
        row[label] = [16, 16]
    return row


class CurveReplayTests(unittest.TestCase):
    def test_artin_schreier_twists(self):
        # Nonzero solutions of Tr(x²)=0 satisfy x^(2p-2)=-1.
        for p, count in ((3, 16), (5, 6), (7, 92)):
            row = annotate(artin_schreier(p))
            self.assertEqual(curvecheck.verify(row), count)
            row["before_split"][0] += 1
            with self.assertRaisesRegex(ValueError, "projective interval"):
                curvecheck.verify(row)

    def test_custom_square_cover(self):
        row = annotate(square(11, 2, f=[1, 0, 3, 0, 0, 1]))
        self.assertEqual(curvecheck.verify(row), 18)
        with self.assertRaises(ValueError):
            square(11, 1, f=[0, 0, 0, 1])
        with self.assertRaises(ValueError):
            square(11, 1, max_shift=-1)
        with self.assertRaises(ValueError):
            square(131, 1)

    def test_sparse_reconstruction(self):
        row = annotate(square(11, 1))
        w = row["best"][0]
        # Scaling just the specialized polynomial preserves every root order.
        w["coeffs"] = [2 * c % 11 for c in w["coeffs"]]
        with self.assertRaisesRegex(ValueError, "specialization"):
            curvecheck.verify(row)
        row = annotate(square(11, 1))
        term = row["best"][0]["terms"][0]
        term[3] = term[3] % 10 + 1
        with self.assertRaisesRegex(ValueError, "diagonal"):
            curvecheck.verify(row)

    def test_collapsed_twist(self):
        row = annotate(square(89, 2))
        self.assertEqual(len(row["collapsed"]), 2)
        curvecheck.verify(row)
        row["collapsed"][0]["target"] *= -1
        with self.assertRaisesRegex(ValueError, "collapse"):
            curvecheck.verify(row)

    def test_obstruction(self):
        for key in ("budget", "wronskian"):
            row = annotate(square(11, 1))
            row["best"][0][key] = 0
            with self.subTest(key=key), self.assertRaises(ValueError):
                curvecheck.verify(row)

    def test_small_field_comparisons(self):
        row = dict(q=7, g=3, count=8, optimized=[1, 11], weil=[-7, 23],
                   serre=[-7, 23], ihara=22, oesterle=22, width_ratios=["1/3", "1/3"])
        curvecheck.check_comparisons(row)
        for key, value in (("oesterle", 23), ("ihara", 21), ("serre", [-8, 24]),
                           ("width_ratios", ["1/3", "1/2"])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                curvecheck.check_comparisons(dict(row, **{key: value}))

    def test_hasse_detects_invisible_perturbation(self):
        row = _trace_example()
        orders = {}
        self.assertEqual(curvecheck.verify(row, orders), 16)
        self.assertEqual(orders["best"], [6, 1, 1])
        # (X^9-X)^3 vanishes at every x, as do all its ordinary derivatives.
        c = row["best"][0]["coeffs"]
        c[27], c[3] = 1, 2
        with self.assertRaisesRegex(ValueError, "order 3"):
            curvecheck.verify(row)

    def test_reject_invalid_certificates(self):
        for key, value in (("coeffs", [0]), ("M", 0), ("bound", 4), ("target", 1)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = _trace_example()
                row["plain"][0][key] = value
                curvecheck.verify(row)
        for key, value in (("q", 3), ("g", 2), ("f", [1, 0, 0, 1]),
                           ("branches", 1), ("baseline", [15, 16])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = _trace_example()
                row[key] = value
                curvecheck.verify(row)

    def test_branch_points(self):
        # y²=x³-x over F_7 has three affine branch points and two
        # two-point fibres. Its nonsquare twist exchanges the two pairs.
        row = annotate(square(7, 1))
        self.assertEqual(row["branches"], 3)
        self.assertEqual(curvecheck.verify(row), 8)
        row["f"] = [0, 0, 0, 1]
        with self.assertRaisesRegex(ValueError, "singular"):
            curvecheck.verify(row)
        # The repeated factor of X(X²+1)² has no F_7-rational root.
        row.update(g=2, f=[0, 1, 0, 2, 0, 1])
        with self.assertRaisesRegex(ValueError, "singular"):
            curvecheck.verify(row)


class FieldTests(unittest.TestCase):
    def test_invalid_inputs(self):
        for n in (2, 9, 15):
            with self.assertRaises(ValueError):
                Field(n)
        with self.assertRaises(ValueError):
            Field(3).add(3, 0)
        with self.assertRaises(ValueError):
            Field(3).hasse([1], -1)

    def test_frobenius_and_inverses(self):
        for p in (3, 5, 7):
            field = Field(p, quadratic=True)
            for x in range(p * p):
                a, b = x % p, x // p
                self.assertEqual(field.power(x, p), a + p * (-b % p))
                self.assertEqual(field.add(x, field.neg(x)), 0)
                if x:
                    self.assertEqual(field.mul(x, field.inv(x)), 1)
            with self.assertRaises(ZeroDivisionError):
                field.inv(0)

    def test_characteristic_collapse(self):
        for p in (3, 7, 101):
            field = Field(p)
            xp = [0] * p + [1]
            self.assertEqual(field.hasse(xp, p), [1])
            for _ in range(p):
                xp = field.hasse(xp, 1)
            self.assertEqual(xp, [0])

    def test_hasse_translation(self):
        field = Field(3, quadratic=True)
        poly = [5, 2, 3, 7, 6, 1, 4, 0, 8]

        def evaluate(coeffs, a):
            value = 0
            for c in reversed(coeffs):
                value = field.add(c, field.mul(value, a))
            return value

        for x in range(9):
            shifted = [evaluate(field.hasse(poly, m), x) for m in range(len(poly))]
            for h in range(9):
                self.assertEqual(evaluate(shifted, h), evaluate(poly, field.add(x, h)))


if __name__ == "__main__":
    unittest.main()
