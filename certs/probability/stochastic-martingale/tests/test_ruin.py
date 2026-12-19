"""Compare exact stopped walks with independent path enumeration."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from martingale.ruin import doubling, ruin, stopped_walk


class RuinTests(unittest.TestCase):
    def test_known_solutions(self):
        for a, n, hit, duration in (
            (0, 1, 0, 0),
            (1, 1, 1, 0),
            (1, 2, Q(1, 2), 1),
            (2, 5, Q(2, 5), 6),
            (3, 11, Q(3, 11), 24),
            (17, 20, Q(17, 20), 51),
        ):
            cert = ruin(a, n)
            self.assertEqual(cert["hit"], hit)
            self.assertEqual(cert["duration"], duration)
            self.assertEqual(cert["block_tail"], 1 - Q(1, 1 << n))
            self.assertTrue(all(type(value) is Q for value in cert.values()))

    def test_first_step_equations(self):
        for n in range(2, 12):
            profile = [ruin(i, n) for i in range(n + 1)]
            for left, here, right in zip(profile, profile[1:], profile[2:]):
                self.assertEqual(2 * here["hit"], left["hit"] + right["hit"])
                self.assertEqual(2 * here["duration"], 2 + left["duration"] + right["duration"])

    def test_path_enumeration(self):
        for a, n, t in ((2, 5, 0), (0, 5, 4), (5, 5, 3), (2, 5, 8), (3, 8, 10)):
            cert = stopped_walk(a, n, t)
            sums = dict.fromkeys(cert, 0)
            for path in product((-1, 1), repeat=t):
                x = a
                for move in path:
                    if x in (0, n):
                        break
                    x += move
                    sums["duration"] += 1
                sums["position"] += x
                sums["square"] += x**2
                sums["alive"] += 0 < x < n
                sums["hit"] += x == n
                sums["ruined"] += x == 0
            self.assertEqual(cert, {key: Q(total, 1 << t) for key, total in sums.items()})

    def test_stopped_moments_and_tail(self):
        for a, n in ((1, 3), (3, 7), (5, 8)):
            limit = ruin(a, n)
            for k in range(1, 7):
                cert = stopped_walk(a, n, k * n)
                self.assertEqual(cert["position"], a)
                self.assertEqual(cert["square"] - cert["duration"], a * a)
                self.assertLessEqual(cert["alive"], limit["block_tail"] ** k)
                self.assertLessEqual(cert["hit"], limit["hit"])
                self.assertLessEqual(limit["hit"], cert["hit"] + cert["alive"])
                gap = limit["duration"] - cert["duration"]
                self.assertGreaterEqual(gap, 0)
                self.assertLessEqual(gap, n * n * cert["alive"])

    def test_invalid_arguments(self):
        for a, n in ((True, 3), (1, False), (0, True), (Q(1), 3), (1, 3.0), (-1, 3), (4, 3), (0, 0)):
            with self.assertRaises(ValueError):
                ruin(a, n)
            with self.assertRaises(ValueError):
                stopped_walk(a, n, 1)
        for t in (True, Q(2), -1):
            with self.assertRaises(ValueError):
                stopped_walk(1, 3, t)


class DoublingTests(unittest.TestCase):
    def test_path_enumeration(self):
        for t in range(1, 9):
            gains = []
            for path in product((-1, 1), repeat=t):
                wealth, stake = 0, 1
                for flip in path:
                    wealth += stake * flip
                    if flip > 0:
                        break
                    stake *= 2
                gains.append(wealth)
            cert = doubling(t)
            self.assertEqual(cert["loss"], min(gains))
            self.assertEqual(cert["loss_prob"], Q(gains.count(min(gains)), len(gains)))
            self.assertEqual(cert["win_prob"], Q(gains.count(1), len(gains)))
            self.assertEqual(cert["mean"], Q(sum(gains), len(gains)))
            self.assertEqual(cert["mean"], 0)

    def test_large_tail_witness(self):
        for cutoff in (1, 100, 1 << 32, 1 << 512):
            cert = doubling(cutoff.bit_length() + 1)
            self.assertGreater(-cert["loss"], cutoff)
            self.assertEqual(cert["tail_mass"], -cert["loss"] * cert["loss_prob"])
            self.assertGreater(cert["tail_mass"], Q(1, 2))
            self.assertEqual(cert["mean"], 0)

    def test_invalid_steps(self):
        for t in (True, 0, -1, Q(1), 1.0, "2"):
            with self.assertRaises(ValueError):
                doubling(t)


if __name__ == "__main__":
    unittest.main()
