"""Exercise the Gram, multiplier and support arguments independently."""

import unittest
from fractions import Fraction as F

if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import sos
from src.exact import ldl


class SOSTests(unittest.TestCase):
    def setUp(self):
        self.records = {r["id"]: r for r in sos.examples()}

    def test_all_claims(self):
        self.assertEqual(len(self.records), 7)
        for name, record in self.records.items():
            with self.subTest(name=name):
                sos.verify(record)

    def test_different_valid_gram(self):
        # Change Q[0,2] and compensate via Q[1,1]. This also changes the rank.
        r = self.records["quartic-one"]
        q = [[F(7, 3), F(-1, 3), F(2, 3)],
             [F(-1, 3), 2, -1],
             [F(2, 3), -1, 1]]
        lower, d = ldl(q)
        self.assertTrue(all(x > 0 for x in d))
        r.update(Q=[list(map(str, row)) for row in q],
                 L=[list(map(str, row)) for row in lower], d=list(map(str, d)))
        sos.verify(r)

    def test_changed_identity_valid_psd(self):
        r = self.records["motzkin-positive"]
        scale = 1 + F(1, 10**30)
        r["Q"] = [[str(F(c) * scale) for c in row] for row in r["Q"]]
        r["d"] = [str(F(c) * scale) for c in r["d"]]
        with self.assertRaisesRegex(ValueError, "residual"):
            sos.verify(r)

    def test_forged_motzkin_gram(self):
        # Q reproduces every coefficient exactly, including the negative diagonal.
        basis = [(0, 0), (1, 1), (2, 1), (1, 2)]
        d = ["1", "-3", "1", "1"]
        fake = {"d": d, "Q": [[v if i == j else "0" for i, v in enumerate(d)]
                              for j in range(4)],
                "L": [[str(int(i == j)) for i in range(4)] for j in range(4)]}
        with self.assertRaisesRegex(ValueError, "negative diagonal"):
            sos._verify_gram(fake, sos._MOTZKIN, basis)

    def test_wrong_multiplier_zero_set(self):
        r = self.records["motzkin-positive"]
        r["multiplier"][0][1] = "-1"
        with self.assertRaises(ValueError):
            sos.verify(r)

    def test_premature_diagonal_elimination(self):
        r = self.records["motzkin-obstruction"]
        # x^4 could still contain the cross term from x and x^3.
        r["forced_zero"][0], r["forced_zero"][2] = r["forced_zero"][2], r["forced_zero"][0]
        with self.assertRaisesRegex(ValueError, "other contributors"):
            sos.verify(r)

    def test_incomplete_elimination(self):
        r = self.records["motzkin-obstruction"]
        r["forced_zero"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            sos.verify(r)

    def test_missing_newton_face(self):
        r = self.records["motzkin-obstruction"]
        r["planes"][-1] = r["planes"][-2]
        with self.assertRaises(ValueError):
            sos.verify(r)

    def test_wrong_face_same_lattice_points(self):
        r = self.records["motzkin-obstruction"]
        r["planes"][0] = [-3, 1, 0]
        with self.assertRaisesRegex(ValueError, "invalid Newton face"):
            sos.verify(r)

    def test_diagonal_contradiction(self):
        r = self.records["motzkin-obstruction"]
        r["diagonal"] = "3"
        with self.assertRaisesRegex(ValueError, "PSD contradiction"):
            sos.verify(r)

    def test_separator_full_rank(self):
        r = self.records["motzkin-obstruction"]
        self.assertEqual(len(r["moments"]), 28)
        self.assertEqual(len(r["separator"]["d"]), 10)
        self.assertTrue(all(F(x) > 0 for x in r["separator"]["d"]))
        self.assertEqual(F(r["pairing"]), -1)

    def test_indefinite_moment_matrix_same_pairing(self):
        r = self.records["motzkin-obstruction"]
        r["moments"][21] = "-1"  # x^6 lies outside the target support.
        with self.assertRaisesRegex(ValueError, "reconstruction"):
            sos.verify(r)

    def test_nonseparating_positive_functional(self):
        r = self.records["motzkin-obstruction"]
        # Add evaluation at the origin. The matrix remains positive definite,
        # but the pairing with Motzkin becomes zero.
        r["moments"][0] = "4"
        r["pairing"] = "0"
        m = dict(zip(sos._xy_basis(6), map(F, r["moments"])))
        full = sos._xy_basis(3)
        r["separator"] = sos._factor([[m[sos._add(a, b)] for b in full] for a in full])
        with self.assertRaisesRegex(ValueError, "failed separation"):
            sos.verify(r)

    def test_malformed_powers(self):
        r = self.records["quartic-two"]
        for invalid in ([False, 0], [0, -1], [0, 0, 0], [1, 0], [0, 3], "0"):
            r["basis"][0] = invalid
            with self.subTest(power=invalid), self.assertRaises(ValueError):
                sos.verify(r)

    def test_duplicate_terms(self):
        r = self.records["quartic-cyclic"]
        r["polynomial"][1] = r["polynomial"][0]
        with self.assertRaises(ValueError):
            sos.verify(r)


if __name__ == "__main__":
    unittest.main()
