"""Independent identities, forgery attempts and projected minimum checks."""

import json
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import reduction as red
import roots


def first_norm(b):
    return sum(row[0] ** 2 for row in b)


class ReductionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.grams = roots.grams()
        cls.rows = json.loads(json.dumps(red.records(cls.grams)))

    def record(self, name, algorithm="lll"):
        return next(r.copy() for r in self.rows
                    if r["name"] == name and r["algorithm"] == algorithm)

    def test_record_coverage(self):
        self.assertEqual(len(self.rows), 29)
        self.assertEqual([r["id"] for r in self.rows], red.ids(self.grams))
        self.assertEqual({r["det"] for r in self.rows}, {-1, 1})
        for r in self.rows:
            with self.subTest(record=r["id"]):
                red.verify(r)
                # Eliminate each leading column by a Schur complement. Enumerate
                # the resulting projected ball independently of the HKZ search.
                cols = list(zip(*r["reduced"]))
                gram = [[sum(a * b * x for a, row in zip(u, r["metric"])
                             for b, x in zip(v, row)) for v in cols] for u in cols]
                for count in r["projected_counts"]:
                    pivot = Q(gram[0][0])
                    ball = list(roots.ball(gram, pivot))
                    self.assertEqual(len(ball), count)
                    self.assertTrue(all(q == pivot for q, _ in ball))
                    gram = [[a - row[0] * b / pivot for a, b in zip(row[1:], gram[0][1:])]
                            for row in gram[1:]]
                if r["name"] in roots.TARGETS and r["algorithm"] == "hkz":
                    self.assertEqual(r["projected_counts"][0], roots.TARGETS[r["name"]][2])
                    self.assertEqual(r["projected_counts"][-1], 2)

    def test_nonunimodular_sublattice(self):
        # Doubling one orthonormal column gives a genuine reduced sublattice.
        # Its index is two, even though the first vector is still shortest.
        r = self.record("parallel")
        for key in ("reduced", "U"):
            r[key] = [[x, 2 * y] for x, y in r[key]]
        r.update(norms=["1", "4"], projected_counts=[2])
        (a, b), (c, d) = r["U"]
        self.assertEqual(abs(a * d - b * c), 2)
        with self.assertRaisesRegex(ValueError, "non-unimodular"):
            red.verify(r)

    def test_size_reduction_required(self):
        r = self.record("parallel")
        # Add the first column to the second and update the inverse by a row shear.
        for key in ("reduced", "U"):
            r[key] = [[x, x + y] for x, y in r[key]]
        x, y = r["inverse"]
        r.update(inverse=[[a - b for a, b in zip(x, y)], y],
                 mu=[["1", "0"], ["1", "1"]])
        with self.assertRaisesRegex(ValueError, "size reduction"):
            red.verify(r)

    def test_lovasz_failure_with_valid_transform(self):
        r = self.record("A2")
        # The initial columns have norms squared 26 and 2, with inner product -7.
        # This basis is size-reduced but the second column is too short.
        identity = [[1, 0], [0, 1]]
        r.update(reduced=r["basis"], U=identity, inverse=identity, det=1,
                 mu=[["1", "0"], ["-7/26", "1"]], norms=["26", "3/26"])
        with self.assertRaisesRegex(ValueError, "Lovasz"):
            red.verify(r)

    def test_delta_changes_result(self):
        b = [[3, 0], [0, 2], [0, 2]]
        self.assertEqual(first_norm(red.lll(b, delta=Q(3, 4))[0]), 9)
        self.assertEqual(first_norm(red.lll(b, delta=Q(99, 100))[0]), 8)
        self.assertEqual(first_norm(red.gauss(b)[0]), 8)

    def test_exact_fraction_input(self):
        b = [[Q(1, 3), Q(2, 3)], [Q(1, 2), Q(1)]]
        with self.assertRaisesRegex(ValueError, "positive definite"):
            red.hkz(b)
        b[1][1] += Q(1, 7)
        for method in (red.gauss, red.lll, red.hkz):
            reduced, _ = method(b)
            self.assertEqual(first_norm(reduced), Q(1, 49))

    def test_projection_beyond_lll(self):
        # Strong LLL leaves a shorter vector in the third column. HKZ must
        # complete its coefficient vector into a new unimodular basis.
        b = [[4, -3, -2], [0, 4, -2], [0, 0, 3]]
        reduced, _ = red.lll(b, delta=red.STRONG)
        self.assertEqual(first_norm(reduced), 16)
        g = [[sum(row[i] * row[j] for row in reduced) for j in range(3)]
             for i in range(3)]
        mu, norms = red.gram_schmidt(g)
        with self.assertRaisesRegex(ValueError, "shorter projected vector"):
            red._counts(mu, norms, "hkz", False)
        reduced, u = red.hkz(b)
        self.assertEqual(first_norm(reduced), 14)
        self.assertEqual(reduced, [[sum(x * y for x, y in zip(row, col))
                                    for col in zip(*u)] for row in b])

    def test_primitive_completion(self):
        for vector in ([0, 0, -1], [-6, 10, -15], [12, -5, 0]):
            u = red._completion(vector)
            self.assertEqual([row[0] for row in u], vector)
            (a, b, c), (d, e, f), (g, h, i) = u
            self.assertEqual(abs(a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)), 1)
        with self.assertRaises(ValueError):
            red._completion([6, 9, 12])

    def test_drift_recovery(self):
        expected = {"parallel": 1, "modular": 3, "knapsack": 3}
        for r in self.rows:
            if r["name"] in expected:
                self.assertEqual(first_norm(r["reduced"]), expected[r["name"]])
                self.assertGreaterEqual(r["projected_counts"][0], 2)
        drift = self.record("parallel")["drift"]
        self.assertEqual(drift["squared_norm_hex"], "0x0.0p+0")
        self.assertEqual(drift["exact_squared_norm"], "1/36028796750528513")
        for name in ("modular", "knapsack"):
            self.assertNotEqual(self.record(name)["drift"]["dot_hex"], "0x0.0p+0")

    def test_metric_pinning(self):
        r = self.record("A2")
        # Scaling the metric and every squared norm preserves the GS identities.
        r.update(metric=[[4, -2], [-2, 4]], norms=["4", "3"])
        with self.assertRaisesRegex(ValueError, "metric mismatch"):
            red.verify(r)

    def test_exact_type_checks(self):
        for delta in (Q(1, 4), Q(1), 0.75):
            with self.assertRaises(ValueError):
                red.lll([[1]], delta=delta)
        for matrix in ([[1, 0], [1, 1]], [[1.0]], [[True]], [[-1]]):
            with self.assertRaises(ValueError):
                red.gram_schmidt(matrix)
        with self.assertRaises(ValueError):
            red.gauss([[1]])


if __name__ == "__main__":
    unittest.main()
