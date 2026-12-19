"""Independent checks of the two encodings and of the mathematical witnesses."""

from dataclasses import replace
from fractions import Fraction as F
import json
from math import factorial
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import certify
import rk


def solve(method, z):
    """Apply a scalar RK step by Gauss–Jordan elimination on the stage equations."""
    n = len(method.b)
    matrix = [[F(i == j) - z * a for j, a in enumerate(row)] + [F(1)]
              for i, row in enumerate(method.a)]
    for k in range(n):
        pivot = next(i for i in range(k, n) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        matrix[k] = [a / matrix[k][k] for a in matrix[k]]
        for i in range(n):
            if i != k:
                matrix[i] = [a - matrix[i][k] * b for a, b in zip(matrix[i], matrix[k])]
    return 1 + z * sum(b * row[-1] for b, row in zip(method.b, matrix))


class CertificateTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.all_rows = certify.records()
        cls.rows = {r["id"]: r for r in cls.all_rows}

    def test_canonical_file(self):
        self.assertEqual(len(self.rows), 25)
        with certify.DEFAULT.open("rb") as stream:
            certify.verify(stream, self.all_rows)
        self.assertEqual([json.loads(line) for line in certify.DEFAULT.read_bytes().splitlines()],
                         self.all_rows)

    def test_independent_c_derivation(self):
        binary = ROOT / "build" / "verify"
        if not binary.is_file():
            subprocess.run(["make", "build/verify"], cwd=ROOT, check=True)
        native = [json.loads(line) for line in subprocess.check_output([binary]).splitlines()]
        self.assertEqual([c["id"] for c in native], [m.name for m in rk.METHODS])
        for c in native:
            r = self.rows[c["id"]]
            d = c["d"]
            for name, vector in [("b", r["b"]), ("c", r["c"]),
                                 *((f"A{i}", v) for i, v in enumerate(r["A"]))]:
                self.assertEqual(c[name], [d*F(x) for x in vector])
            self.assertEqual(c["moments"], [d**k * F(r["moments"][tree])
                                           for tree, k, _ in rk.TREES])
            for poly in ("P", "Q"):
                self.assertEqual(c[poly], [d**k * F(x) for k, x in enumerate(r[poly])])
            self.assertEqual(c["E"], [d**(2*k) * F(x) for k, x in enumerate(r["E_in_y2"])])
            self.assertEqual(c["defect"], [factorial(k) * d**k * F(x)
                                           for k, x in enumerate(r["Q_exp_minus_P"])])
            self.assertEqual((c["a"], c["l"], c["psd"]),
                             (r["a_stable"], r["l_stable"], r["algebraic"]["psd"]))

    def test_stage_solves(self):
        for method in rk.METHODS:
            p, q = rk.stability(method)
            for z in (0, F(-1, 3), -1, -2, -3, -4, -8, -100, -1000):
                self.assertEqual(solve(method, z), rk.ratio(p, q, z), (method.name, z))

    def test_orders_and_defects(self):
        first = ["1/2", "1/6", "1/6", "1/120", "-1/2", "-1/12", "-1/12",
                 "1/72", "1/6", "-1/480"]
        orders = [1, 2, 2, 4, 1, 2, 2, 3, 2, 4]
        for method, p, leading in zip(rk.METHODS, orders, first, strict=True):
            r = self.rows[method.name]
            self.assertEqual(r["order"], p)
            self.assertEqual(r["Q_exp_minus_P"][:p+2], ["0"] * (p+1) + [leading])
            for tree, degree, target in rk.TREES:
                if degree <= p:
                    self.assertEqual(F(r["moments"][tree]), target)

    def test_poles_and_boundary(self):
        for method in rk.METHODS:
            r = self.rows[method.name]
            self.assertTrue(all(F(v) > 0 for v in r["hurwitz"]))
            self.assertEqual(len(r["hurwitz"]), len(r["Q"]) - 1)
            if r["a_stable"]:
                self.assertTrue(all(F(v) >= 0 for v in r["E_in_y2"]))
                self.assertIn(r["limit_minus_infinity"], ("0", "-1"))
                self.assertEqual(r["limit_minus_infinity"] == "0", r["l_stable"])
            else:
                self.assertLess(F(r["boundary_violation"]["value"]), 0)
                self.assertEqual(r["boundary_violation"]["y"], 4)
        self.assertEqual(self.rows["lobatto_iiic3"]["hurwitz"], ["1/4", "7/48", "7/48"])
        # E = 0 alone would erroneously accept (1-z)/(1+z).
        self.assertEqual(rk.e_polynomial([1, -1], [1, 1]), [0])
        self.assertEqual(rk.hurwitz_minors([1, 1]), [-1])
        self.assertLess(rk.hurwitz_minors([1, -1, 1, -2])[1], 0)

    def test_algebraic_factors(self):
        for method in rk.METHODS:
            a = self.rows[method.name]["algebraic"]
            indices = range(len(method.b))
            matrix = [list(map(F, row)) for row in a["M"]]
            if a["psd"]:
                lower = [list(map(F, row)) for row in a["lower"]]
                diag = list(map(F, a["diagonal"]))
                self.assertGreaterEqual(min(diag), 0)
                for i in indices:
                    self.assertEqual(lower[i][i:], [1] + [0] * (len(diag) - i - 1))
                    for j in indices:
                        self.assertEqual(sum(diag[k]*lower[i][k]*lower[j][k] for k in indices),
                                         matrix[i][j])
            else:
                x = a["direction"]
                value = sum(x[i]*matrix[i][j]*x[j] for i in indices for j in indices)
                self.assertEqual(value, F(a["quadratic_form"]))
                self.assertLess(value, 0)

    def test_trapezoidal_expansion(self):
        trap, gauss = self.rows["trapezoidal"], self.rows["gauss1"]
        for field in ("P", "Q", "E_in_y2"):
            self.assertEqual(trap[field], gauss[field])
        self.assertFalse(trap["algebraic"]["psd"])
        self.assertTrue(gauss["algebraic"]["psd"])
        example = self.rows["trapezoidal_expansion"]
        self.assertEqual(example["end"], [-3 * x for x in example["start"]])
        self.assertEqual(example["step"], 2)

    def test_stiff_modes(self):
        factors = {"euler": -99, "midpoint": 4901, "heun": 4901, "rk4": 4004901,
                   "backward_euler": F(1, 101), "radau2": F(-97, 5203)}
        for name, factor in factors.items():
            row = self.rows["stiff_" + name]
            self.assertEqual(list(map(F, row["amplitudes"])), [factor**k for k in range(5)])
            self.assertEqual(row["grows"], abs(factor) > 1)
        ring = self.rows["ringing"]
        self.assertEqual(F(ring["loss_per_step"]), F(2, 501))
        self.assertEqual(list(map(F, ring["amplitudes"])), [F(-499, 501)**k for k in range(9)])

    def test_invalid_tableaux(self):
        euler = rk.METHODS[0]
        for change in ({"a": ()}, {"a": ((),)}, {"c": (F(1),)}, {"b": (F(0),)},
                       {"b": (True,)}, {"a": ((0.0,),)}, {"order": True},
                       {"order": 2}, {"pade": (0, 1)}, {"pade": (1, False)}):
            with self.assertRaises(ValueError):
                rk.certificate(replace(euler, **change))


if __name__ == "__main__":
    unittest.main()
