# SPDX-License-Identifier: Apache-2.0
"""Independent expected values, invariance tests and fail-closed controls."""

from fractions import Fraction as Q
import itertools
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import f4_octonion_verify as f4


class AlgebraTests(unittest.TestCase):
    def test_basis_identities(self):
        for a, b, c in itertools.product(f4.E, repeat=3):
            def assoc(x, y, z):
                return f4.add(f4.mul(f4.mul(x, y), z), f4.scale(-1, f4.mul(x, f4.mul(y, z))))
            v = assoc(a, b, c)
            self.assertEqual(v, f4.scale(-1, assoc(b, a, c)))
            self.assertEqual(v, f4.scale(-1, assoc(a, c, b)))
        self.assertEqual(f4.jacobi(f4.E[2], f4.E[1], f4.E[4]), f4.scale(-12, f4.E[7]))

    def test_composition_commutants_and_jordan(self):
        r = f4.algebra_oracle()
        self.assertEqual(r["commutant_dimensions"], [4, 1])
        self.assertEqual(r["J3_rational_pairs"], 30)
        z = f4.jordanator(*f4.witness4())
        self.assertEqual(z[1][3], f4.scale(Q(-1, 2), f4.E[6]))
        self.assertEqual(z[3][1], f4.scale(Q(1, 2), f4.E[6]))
        self.assertEqual(sum(v != f4.ZERO for row in z for v in row), 2)

    def test_intrinsic_hessian(self):
        r = f4.geometry_oracle()
        self.assertEqual(r["root_unit_sphere_eigenvalues"], {"short": ["-2"] * 3, "long": ["2"] * 3})
        self.assertEqual(r["generic_rank"], 3)
        self.assertFalse(f4.radial_certificate(f4.J6, 6))
        for x in ((1, 0, 0, 0), (0, 1, -2, 3)):
            g, h, _ = f4.spherical_jet(f4.pmul(f4.P2, f4.P2), 4, x)
            self.assertFalse(any(g) or any(any(row) for row in h))

    def test_witness_controls(self):
        with self.assertRaisesRegex(ValueError, "^F4_J4_NON_JORDAN:"):
            f4.verify_jordan(*f4.witness4())
        with self.assertRaisesRegex(ValueError, "^F4_OCT_NON_ASSOC:"):
            f4.verify_associative(f4.E[1], f4.E[2], f4.E[4])
        f4.verify_associative(f4.E[1], f4.E[2], f4.E[3])
        with self.assertRaisesRegex(ValueError, "^F4_HESSIAN_ZERO_MODE:"):
            f4.nondegenerate(f4.P2, 2, (2, 0, 0, 0))
        f4.nondegenerate(f4.J6, 6, (2, 0, 0, 0))


class InvariantTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.groups, cls.moments, cls.series = f4.group_oracle()

    def test_molien_against_weighted_monomial_counts(self):
        degrees = {"F4": (2, 6, 8, 12), "B4": (2, 4, 6, 8), "S3": (2, 3), "S3_even": (2, 6)}
        for name, weights in degrees.items():
            with self.subTest(name=name):
                h = [1] + [0] * 8
                for k in weights:
                    for i in range(k, 9):
                        h[i] += h[i - k]
                self.assertEqual(h[1:], self.series["dimensions_1_to_8"][name])
                self.assertEqual(f4.math.prod(weights), len(set(self.groups[name])))

    def test_separators_and_antipodes(self):
        a, b = (5, 0, 0, 0), (4, 3, 0, 0)
        self.assertEqual(f4.dot(a, a), f4.dot(b, b))
        self.assertEqual((f4.value(f4.J6, a), f4.value(f4.J6, b)), (0, -3600))
        self.assertEqual(f4.value(f4.J6, (2, 2, 0, 0)), -128)
        self.assertEqual([f4.value(f4.P4, x) for x in ((2, 0, 0, 0), (1, 1, 1, 1))], [16, 4])
        x = (2, -1)
        signed = f4.feature_row(self.moments["S3"], x, False)
        self.assertEqual(signed[3], 2)
        self.assertEqual(f4.feature_row(self.moments["S3"], f4.scale(-1, x), False)[3], -2)
        even = self.moments["S3_even"]
        self.assertEqual(f4.feature_row(even, x, False), f4.feature_row(even, f4.scale(-1, x), False))

    def test_projected_kernel_against_direct_group_average(self):
        for name, x in (("F4", (3, 4, 1, -1)), ("B4", (3, 4, 1, -1)),
                        ("S3", (3, 2)), ("S3_even", (3, 2))):
            group = self.groups[name]
            vals = [f4.dot(g[0], x) for g in group]
            for d, p in enumerate(self.moments[name]):
                self.assertEqual(f4.value(p, x), sum(z ** d for z in vals) / len(group))

    def test_orbit_closure_and_phase_transitions(self):
        r = f4.benchmark(self.groups, self.moments)
        orbit = {f4.mv(g, (1, 1, 1, 0)) for g in self.groups["F4"]}
        self.assertEqual((sum(0 in x for x in orbit), len(orbit)), (32, 96))
        for task, cutoff, n in (("F4", 6, 3), ("B4", 4, 2), ("S3", 3, 2), ("S3_even", 6, 2)):
            records = r["tasks"][task]["seeds"]
            self.assertEqual([v["seed"] for v in records], list(range(8)))
            for v in records:
                self.assertEqual(v["hits_1_to_6"], [3] * (cutoff - 1) + [3 * n] * (7 - cutoff))
                self.assertEqual([s == "0" for s in v["feature_var_exact_1_to_6"]],
                                 [True] * (cutoff - 1) + [False] * (7 - cutoff))
                if task == "F4":
                    self.assertGreater(v["null_changed"], 0)

    def test_representation_and_table_controls(self):
        f4_grp = self.groups["F4"]
        with self.assertRaisesRegex(ValueError, "^F4_WF4_DEG4_NONINVARIANT:"):
            f4.verify_invariant(f4.P4, f4.generators()["F4"], "F4_WF4_DEG4_NONINVARIANT")
        f4.verify_table(f4_grp, f4_grp)
        for bad in (f4_grp[1:], f4_grp[:-1] + f4_grp[:1]):
            with self.assertRaisesRegex(ValueError, "^F4_GROUP_CLOSURE_INCOMPLETE:"):
                f4.verify_table(bad, f4_grp)
        dims = self.series["dimensions_1_to_8"]
        with self.assertRaisesRegex(ValueError, "^F4_REP_CONFLATION:"):
            f4.verify_cubic_claim(dims["S3"], 0)
        f4.verify_cubic_claim(dims["F4"], 0)
        self.assertEqual(len(f4.controls(self.groups, dims)), 6)


if __name__ == "__main__":
    unittest.main()
