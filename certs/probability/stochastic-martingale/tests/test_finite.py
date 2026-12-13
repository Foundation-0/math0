"""Small filtrations with hand-computed conditional means and sharp bounds."""

import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from martingale.finite import Filtration


ROOT = (0,) * 4
LEAVES = (0, 1, 2, 3)
ATOMS = (ROOT, (9, 4, 9, 4), LEAVES)
MASS = tuple(Q(k, 12) for k in (1, 3, 2, 6))
FAIR = ((Q(5, 2),) * 4, (1, 3, 1, 3), (5, -3, -1, 6))
ZERO = (ROOT,) * 3
TREE = Filtration(MASS, ATOMS)
BINARY = Filtration((Q(1, 4),) * 4, (ROOT, (0, 0, 1, 1), LEAVES))


class FiltrationTests(unittest.TestCase):
    def test_initial_and_terminal_atoms(self):
        labels = [[8, 8], [9, 9]]
        weights = [Q(2, 3), Q(1, 3)]
        tree = Filtration(weights, labels)
        labels[1][1] = 7
        weights.reverse()
        self.assertEqual(tree.horizon, 1)
        self.assertEqual(tree.conditional((3, 0), 1), (2, 2))
        with self.assertRaisesRegex(ValueError, "adapted"):
            tree.check(((2, 2), (3, 0)))

    def test_zero_horizon(self):
        tree = Filtration([1], [[0]])
        tree.check([[5]])
        self.assertEqual(tree.decompose([[5]]), (((0,),), ((0,),)))
        self.assertEqual(tree.optional([[5]], [0]), 5)
        self.assertEqual(tree.doob([[5]], 5), (1, 5, 5))
        self.assertEqual(tree.ville([[5]], 6), (0, 0, 5))
        self.assertEqual(tree.l2([[5]]), (25, 100))

    def test_bad_masses(self):
        for weights in ((), [0, 1], [-1, 2], [2], [Q(1, 3)], [True], [1.0], ["1"]):
            with self.subTest(weights=weights), self.assertRaises(ValueError):
                Filtration(weights, [[0] * len(weights)])

    def test_bad_filtrations(self):
        for labels in (
            (), (LEAVES,), (ROOT, LEAVES, ROOT), (ROOT, (0, 1, 0, 2), (0, 1, 1, 2)),
            (ROOT, (0,)), (ROOT, (1, 2, 3, -1)), ((0.0,) * 4,), ((False,) * 4,),
        ):
            with self.subTest(labels=labels), self.assertRaises(ValueError):
                Filtration(MASS, labels)

    def test_weighted_conditioning(self):
        terminal = FAIR[-1]
        self.assertEqual(TREE.expect(terminal), Q(5, 2))
        for t, expected in enumerate(FAIR):
            means = TREE.conditional(terminal, t)
            self.assertEqual(means, expected)
            self.assertEqual(TREE.expect(means), Q(5, 2))
            self.assertTrue(all(type(x) is Q for x in means))
        for t in (-1, 3, True, Q(1), 0.0):
            with self.assertRaises(ValueError):
                TREE.conditional(terminal, t)

    def test_bad_rows(self):
        for row in ([0] * 3, [0] * 5, (False,) * 4, (0.1,) * 4, None, "0000", {0, 1, 2, 3}):
            with self.assertRaises(ValueError):
                TREE.expect(row)
        for process in (FAIR[:2], (*FAIR, ROOT), (ROOT, ROOT, (0,)), (ROOT, LEAVES, ROOT)):
            with self.assertRaises(ValueError):
                TREE.check(process)

    def test_sub_and_supermartingale(self):
        for kind in ("martingale", "submartingale", "supermartingale"):
            TREE.check(FAIR, kind)
        for sign, valid, invalid in ((1, "submartingale", "supermartingale"),
                                     (-1, "supermartingale", "submartingale")):
            shifted = tuple(tuple(y + Q(sign * t, 3) for y in row) for t, row in enumerate(FAIR))
            TREE.check(shifted, valid)
            for kind in ("martingale", invalid):
                with self.assertRaises(ValueError):
                    TREE.check(shifted, kind)
        with self.assertRaises(ValueError):
            TREE.check(FAIR, "unknown")

    def test_global_mean_can_hide_opposite_local_drifts(self):
        flat_terminal = (*FAIR[:2], FAIR[0])
        self.assertEqual(TREE.expect(flat_terminal[-1]), FAIR[0][0])
        for kind in ("martingale", "submartingale", "supermartingale"):
            with self.assertRaisesRegex(ValueError, "time 1"):
                TREE.check(flat_terminal, kind)

    def test_decomposition(self):
        process = (FAIR[0], (Q(3, 2), Q(7, 2)) * 2, (Q(25, 4), Q(-7, 2), Q(1, 4), Q(11, 2)))
        martingale, drift = TREE.decompose(process)
        self.assertEqual(martingale, tuple(tuple(y - Q(5, 2) for y in row) for row in FAIR))
        self.assertEqual(drift, (ROOT, (Q(1, 2),) * 4, (Q(5, 4), Q(-1, 2)) * 2))
        TREE.check_decomposition(process, martingale, drift)
        with self.assertRaisesRegex(ValueError, "identity"):
            TREE.check_decomposition(process, martingale, ZERO)
        with self.assertRaisesRegex(ValueError, "start"):
            TREE.check_decomposition(process, FAIR, drift)
        with self.assertRaisesRegex(ValueError, "start"):
            TREE.check_decomposition(process, martingale, ((1,) * 4, *drift[1:]))

    def test_forged_decomposition(self):
        # Moving a fair fluctuation into A preserves both the sum and fairness of M.
        fluctuation = tuple(tuple(y - Q(5, 2) for y in row) for row in FAIR)
        TREE.check(fluctuation)
        with self.assertRaisesRegex(ValueError, "predictable"):
            TREE.check_decomposition(FAIR, ZERO, fluctuation)
        # A predictable, incorrect increment preserves the sum but breaks fairness.
        fake = (ROOT, ROOT, (1,) * 4)
        residual = (*fluctuation[:2], tuple(y - 1 for y in fluctuation[-1]))
        with self.assertRaisesRegex(ValueError, "martingale"):
            TREE.check_decomposition(FAIR, residual, fake)

    def test_stopping(self):
        for tau in (ROOT, (2,) * 4, (1, 2, 1, 2), (2, 1, 2, 1)):
            TREE.check_stop(tau)
            self.assertEqual(TREE.optional(FAIR, tau), Q(5, 2))
        for tau in ((), (1,) * 3, (True,) * 4, (Q(1),) * 4, (-1,) * 4, (3,) * 4, (1, 0, 1, 0)):
            with self.assertRaises(ValueError):
                TREE.check_stop(tau)
        with self.assertRaises(ValueError):
            TREE.optional((ROOT, ROOT, (1,) * 4), ROOT)

    def test_lookahead(self):
        tau = (2, 1, 1, 2)
        fake = TREE.expect(tuple(FAIR[t][i] for i, t in enumerate(tau)))
        self.assertEqual(fake, Q(13, 3))
        self.assertGreater(fake, Q(5, 2))
        with self.assertRaisesRegex(ValueError, "measurable at time 1"):
            TREE.optional(FAIR, tau)


class InequalityTests(unittest.TestCase):
    gamble = ((1,) * 4, (2, 2, 0, 0), (0, 4, 0, 0))
    supermartingale = ((4,) * 4, (5, 5, 3, 3), (6, 4, 2, 2))

    def test_crossing_equality(self):
        for method in (BINARY.doob, BINARY.ville):
            for c in (1, 2, 4):
                self.assertEqual(method(self.gamble, c), (Q(1, c), 1, 1))
            self.assertEqual(method(self.gamble, 5), (0, 0, 1))
            self.assertEqual(method(self.gamble, Q(3, 2)), (Q(1, 2), Q(3, 4), 1))

    def test_equality_with_strict_drift(self):
        rising = ((Q(1, 2),) * 4, *self.gamble[1:])
        falling = (*self.gamble[:2], ROOT)
        self.assertEqual(BINARY.doob(rising, 2), (Q(1, 2), 1, 1))
        self.assertEqual(BINARY.ville(falling, 2), (Q(1, 2), 1, 1))
        with self.assertRaises(ValueError):
            BINARY.doob(falling, 2)
        with self.assertRaises(ValueError):
            BINARY.ville(rising, 2)
        with self.assertRaises(ValueError):
            BINARY.l2(falling)

    def test_maximal_hypotheses(self):
        for method in (BINARY.doob, BINARY.ville):
            for c in (0, -1, True, 2.0):
                with self.assertRaises(ValueError):
                    method(self.gamble, c)
        for method in (TREE.doob, TREE.ville):
            with self.assertRaisesRegex(ValueError, "nonnegative"):
                method(FAIR, 2)
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            TREE.l2(FAIR)

    def test_quadratic_maximum(self):
        self.assertEqual(BINARY.l2(self.gamble), (Q(11, 2), 16))
        self.assertEqual(BINARY.l2(ZERO), (0, 0))

    def test_quadratic_ratio(self):
        # Each successful step raises the peak. The first loss freezes it at half value.
        n, r = 24, Q(6, 5)
        p = 1 / (2 * r - 1)
        masses = [p**k * (1 - p) for k in range(n)] + [p**n]
        atoms = [[min(k, t) for k in range(n + 1)] for t in range(n + 1)]
        process = [[r**t if k >= t else r**k / 2 for k in range(n + 1)] for t in range(n + 1)]
        tree = Filtration(masses, atoms)
        tree.check(process)
        lhs, rhs = tree.l2(process)
        s = p * r**2
        losses = (1 - p) * (s**n - 1) / (s - 1)
        self.assertEqual((lhs, rhs), (losses + s**n, losses + 4 * s**n))
        self.assertGreater(4 * lhs / rhs, Q(5, 2))
        self.assertLess(lhs, rhs)

    def test_azuma(self):
        prob, lo, hi = BINARY.azuma(self.supermartingale, (1, 1), 2)
        self.assertEqual(prob, Q(1, 4))
        self.assertGreater(lo, Q(367, 1000))
        self.assertLess(hi, Q(368, 1000))
        self.assertLess(lo, hi)
        self.assertLessEqual((hi - lo) * 2**40, lo)
        self.assertLess(prob, lo)
        large = 10**100
        self.assertEqual(BINARY.azuma(self.supermartingale, (1, 1), large),
                         (0, 0, 1 / (1 + Q(large**2, 4))))

    def test_azuma_rational_bounds(self):
        frozen = (ROOT, ROOT, (Q(1, 3), Q(-1, 3)) * 2)
        prob, lo, hi = BINARY.azuma(frozen, (0, Q(1, 3)), Q(1, 3))
        self.assertEqual(prob, Q(1, 2))
        self.assertGreater(lo, Q(606, 1000))
        self.assertLess(hi, Q(607, 1000))

    def test_azuma_hypotheses(self):
        for b in ((-1, 2), (1,), (0, 0), (2, 1, 1), (True, 1), (Q(1, 2), 1)):
            with self.assertRaises(ValueError):
                BINARY.azuma(self.supermartingale, b, 1)
        for d in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                BINARY.azuma(self.supermartingale, (1, 1), d)
        for terminal in ((6, 4, 1, 1), (6, 6, 2, 2)):
            with self.assertRaises(ValueError):
                BINARY.azuma((*self.supermartingale[:2], terminal), (1, 1), 1)


if __name__ == "__main__":
    unittest.main()
