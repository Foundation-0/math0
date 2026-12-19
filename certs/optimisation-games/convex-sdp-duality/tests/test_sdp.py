"""Exact factor checks, optimality, failure of attainment and binary64 drift."""

import sys
import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import drift, graphs, sdp
from src.exact import decode, encode, ldl, verify_ldl


def wire(matrix):
    return [list(map(encode, row)) for row in matrix]


class ExactArithmetic(unittest.TestCase):
    def test_canonical_rationals(self):
        for q in (0, 5, F(-27, 33), F(2**193, 3**118)):
            self.assertEqual(decode(encode(q)), q)
        for invalid in ("", "00", "-0", "+1", "1/1", "6/4", "1/0", "1/-3", "1.0",
                        " 1", "1\n", "١", "1e1000000000", "1" * 161, 0, True, None):
            with self.subTest(s=invalid), self.assertRaises(ValueError):
                decode(invalid)

    def test_singular_with_later_positive_pivot(self):
        a = [[4, 2, 0], [2, 1, 0], [0, 0, 3]]
        lower, d = ldl(a)
        self.assertEqual(d, [4, 0, 3])
        self.assertEqual(lower[1][0], F(1, 2))
        self.assertTrue(all(type(x) is F for row in lower + [d] for x in row))
        verify_ldl(a, lower, d)

    def test_zero_pivot_cannot_hide_nonzero_column(self):
        # All leading minors vanish, but the trailing block is indefinite.
        with self.assertRaisesRegex(ValueError, "zero pivot"):
            ldl([[0, 0, 0], [0, 0, 1], [0, 1, 0]])

    def test_indefinite_fake_factor(self):
        a = [[1, 2], [2, 1]]
        lower = [[1, 0], [2, 1]]
        with self.assertRaisesRegex(ValueError, "negative pivot"):
            ldl(a)
        with self.assertRaisesRegex(ValueError, "negative diagonal"):
            verify_ldl(a, lower, [1, -3])
        with self.assertRaisesRegex(ValueError, "reconstruction"):
            verify_ldl(a, lower, [1, 3])

    def test_reject_invalid_triangles_and_shapes(self):
        a = [[1, 0], [0, 1]]
        for matrix in ([], [[1], [0]], [[1, 1], [0, 1]]):
            with self.subTest(matrix=matrix), self.assertRaises(ValueError):
                ldl(matrix)
        for lower, d in (([[2, 0], [0, 1]], [F(1, 4), 1]), ([[1, 1], [0, 1]], [1, 1]),
                         (a, [1]), (a, [True, 1]), ([[1, 0], [0, 1.0]], [1, 1])):
            with self.subTest(lower=lower, d=d), self.assertRaises(ValueError):
                verify_ldl(a, lower, d)

    def test_inexact_mixed_inputs(self):
        root = graphs._element("c5", (0, 1))
        for invalid in (True, 1.25, 1j, Decimal("1")):
            with self.subTest(value=invalid), self.assertRaises(ValueError):
                ldl([[root, 0], [0, invalid]])

    def test_rounded_decimal_reconstruction(self):
        # In this context 1.1 squared rounds to 1.2, hiding determinant -1/100.
        with localcontext() as ctx:
            ctx.prec = 2
            x = Decimal("1.1")
            with self.assertRaises(ValueError):
                verify_ldl([[1, x], [x, Decimal("1.2")]], [[1, 0], [x, 1]], [1, 0])


class PrimalDual(unittest.TestCase):
    def setUp(self):
        self.records = {r["id"]: r for r in sdp.examples()}

    def test_named_claims(self):
        values = {"fixed-diagonal": ("-6", "-6"), "trace-projector": ("1/3", "1/3"),
                  "rank-one": ("2/5", "2/5"), "finite-gap": ("1", "0"),
                  "reduced-face": ("1", "1")}
        self.assertEqual(set(self.records), set(values) | {"unattained"})
        for name, record in self.records.items():
            with self.subTest(name=name):
                sdp.verify(record)
                if name in values:
                    self.assertEqual((record["primal"], record["dual"]), values[name])

    def test_new_trace_model(self):
        # The least eigenvalue is two, with eigenvector (1, 1).
        a = [[[1, 0], [0, 1]]]
        c = [[3, -1], [-1, 3]]
        x = [[F(5, 6), F(5, 6)], [F(5, 6), F(5, 6)]]
        s = [[1, -1], [-1, 1]]
        sdp.verify_pair(a, [F(5, 3)], c, x, [2], ldl(x), ldl(s), F(10, 3), F(10, 3))

    def test_alternate_rank_one_optimum(self):
        # The projector onto (2, -1, 0) also annihilates (1, 2, -2).
        v = [2, -1, 0]
        x = [[F(i * j, 5) for i in v] for j in v]
        r = dict(self.records["trace-projector"], x=wire(x), x_ldl=sdp.pack_factor(x))
        sdp.verify(r)

    def test_feasible_pair_with_nonzero_product(self):
        x = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
        s = [[1, 0], [0, 0]]
        pair = ([[[1, 0], [0, 1]]], [1], s, x, [0], ldl(x), ldl(s), F(1, 2), 0)
        sdp.verify_pair(*pair, optimal=False)
        self.assertEqual(sdp.dot(x[1], [1, 0]), F(1, 2))
        with self.assertRaisesRegex(ValueError, "complementary"):
            sdp.verify_pair(*pair)
        for flag in (0, 1, None, ""):
            with self.subTest(mode=flag), self.assertRaises(ValueError):
                sdp.verify_pair(*pair, optimal=flag)

    def test_affine_constraints_and_objectives(self):
        pair = sdp.unpack_pair(self.records["fixed-diagonal"])
        for index, replacement in ((1, [4]), (1, [4, 8]), (4, [False, 0]),
                                   (7, -5), (8, -6.0)):
            altered = list(pair)
            altered[index] = replacement
            with self.subTest(index=index, value=replacement), self.assertRaises(ValueError):
                sdp.verify_pair(*altered)

    def test_malformed_shapes_on_wire(self):
        r = self.records["finite-gap"]
        for bad in (dict(r, x=["000", "010", "001"]), dict(r, y="00"),
                    dict(r, s_ldl=dict(r["s_ldl"], d="010")),
                    dict(r, primal_zero_row=False)):
            with self.assertRaises(ValueError):
                sdp.verify(bad)

    def test_forged_zero_gap(self):
        r = self.records["finite-gap"]
        with self.assertRaisesRegex(ValueError, "complementary"):
            sdp.verify_pair(*sdp.unpack_pair(r))
        with self.assertRaisesRegex(ValueError, "dual objective"):
            sdp.verify(dict(r, y=["0", "1"], dual="1"))
        # A putative dual objective one forces a principal minor of -1.
        a, _, c = sdp.unpack_pair(r)[:3]
        for first in (-10**30, 0, 5):
            s = sdp.slack(a, c, [first, 1])
            self.assertEqual(s[0][0] * s[2][2] - s[0][2] ** 2, -1)

    def test_reduced_face_and_exposing_vector(self):
        r = self.records["reduced-face"]
        x = [[1, 0], [0, 3]]
        sdp.verify(dict(r, x=wire(x), x_ldl=sdp.pack_factor(x)))
        for change in ({"exposer": ["0", "0"]}, {"exposer": ["1", "1"]},
                       {"support": [0, 2]}, {"support": [True, 2]}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                sdp.verify(dict(r, **change))
        x = [[1, 0], [0, 0]]
        with self.assertRaisesRegex(ValueError, "relative interior"):
            sdp.verify(dict(r, x=wire(x), x_ldl=sdp.pack_factor(x)))

    def test_unattained_laurent_identity(self):
        r = self.records["unattained"]
        path = [[list(map(decode, row)) for row in t] for t in r["path"]]
        # The determinant of k X(k) has five coefficients, all exactly zero.
        det = [0] * 5
        for i, a in enumerate(path):
            for j, b in enumerate(path):
                det[i + j] += a[0][0] * b[1][1] - a[0][1] * b[1][0]
        self.assertEqual(det, [0] * 5)
        self.assertEqual([t[0][0] for t in path], [1, 0, 0])
        self.assertEqual([t[0][1] for t in path], [0, 1, 0])
        self.assertEqual((r["infimum"], r["excluded_minor"]), ("0", "-1"))
        for k in (1, 13, 10**100):
            verify_ldl([[F(1, k), 1], [1, k]], [[1, 0], [k, 1]], [F(1, k), 0])
            with self.assertRaises(ValueError):
                ldl([[0, 1], [1, k]])

    def test_unattained_invalid_approach(self):
        r = self.records["unattained"]
        # Same objective and equality, but determinant -1/2 along the entire path.
        r["path"][2][1][1] = "1/2"
        with self.assertRaisesRegex(ValueError, "path factorization"):
            sdp.verify(r)

    def test_strict_point_dimension_and_rank(self):
        r = self.records["unattained"]
        for x in ([[2, 1, 0], [1, 2, 0], [0, 0, 1]], [[1, 1], [1, 1]], [[2, 0], [0, 2]]):
            with self.subTest(x=x), self.assertRaises(ValueError):
                sdp.verify(dict(r, interior=wire(x), interior_ldl=sdp.pack_factor(x)))


class Binary64Drift(unittest.TestCase):
    def test_false_psd_acceptance(self):
        determinant, exact, rounded, eigen = drift.borderline()
        self.assertEqual(determinant, F(-1, 10**14))
        self.assertEqual(exact, F(-1, 10**15))
        self.assertEqual(rounded, F(1, 2**49))
        self.assertEqual(eigen, 0)

    def test_spurious_complementarity_error(self):
        self.assertEqual(drift.cancellation(), [[-(2**54), 0], [0, -(2**54)]])


if __name__ == "__main__":
    unittest.main()
