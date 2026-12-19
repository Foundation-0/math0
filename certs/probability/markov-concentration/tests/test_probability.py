"""Exact positive cases, domain limits and mathematical forgeries."""

import sys
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from markovcert import probability as prob
from markovcert.codec import decode, encode


def by_id(name):
    return next(w for w in prob.records() if w["id"] == name)


class ProbabilityTests(unittest.TestCase):
    def test_round_trip(self):
        records = prob.records()
        self.assertEqual([r["id"] for r in records], list(prob.CASES))
        for w in records:
            with self.subTest(name=w["id"]):
                prob.verify(decode(encode(w)))

        by_name = {w["id"]: w for w in records}
        by_name["moments-tight"]["weights"][0] = "0"
        prob.verify(by_name["moments-forged"])
        prob.verify(by_id("moments-tight"))

    def test_fair_ruin(self):
        for n in range(1, 24):
            wins, times = prob.ruin(n, Q(1, 2))
            for k in range(n + 1):
                self.assertEqual(n * wins[k], k)
                self.assertEqual(times[k], k * (n - k))

    def test_ruin_reflection(self):
        for p in (0, Q(1, 100), Q(2, 5), Q(1, 2), Q(99, 100), 1):
            wins, times = prob.ruin(13, p)
            mirrored, durations = prob.ruin(13, 1 - p)
            for i in range(14):
                self.assertEqual(wins[i] + mirrored[13 - i], 1)
                self.assertEqual(times[i], durations[13 - i])
                self.assertEqual(13 * wins[i] - i, (2 * p - 1) * times[i])

    def test_ruin_biased(self):
        wins, times = prob.ruin(8, Q(3, 5))
        self.assertEqual((wins[4], times[4]), (Q(81, 97), Q(1300, 97)))
        for name in ("duration", "win"):
            forged = by_id("ruin-biased")
            forged[name][4] = forged[name][3]
            self.assertRaises(ValueError, prob.verify, forged)

    def test_ruin_invalid_inputs(self):
        for n, p in ((0, 1), (False, 1), (2, -1), (1, Q(3, 2)), (1, 0.5), (1, True)):
            self.assertRaises(ValueError, prob.ruin, n, p)

    def test_doubling_stopped(self):
        w = by_id("doubling-stop")
        survivor = Q(w["survival"])
        self.assertEqual(survivor, Q(1, 1 << w["n"]))
        self.assertEqual(1 - survivor, -survivor * Q(w["loss"]))
        self.assertEqual((w["mean"], w["limit"]), ("0", "1"))
        # Endpoint evidence alone cannot establish the martingale property.
        self.assertRaises(ValueError, prob.verify, dict(w, loss_offset="0"))

    def test_lll_assignments(self):
        for row in prob.records():
            if row["kind"] != "lll":
                continue
            events = row["events"]
            n = max(abs(v) for event in events for v in event)
            feasible = 0
            for bits in product((0, 1), repeat=n):
                if row["problem"] == "sat":
                    ok = all(any(bits[abs(v) - 1] == (v > 0) for v in e) for e in events)
                else:
                    ok = all(len({bits[v - 1] for v in e}) == 2 for e in events)
                feasible += ok
            with self.subTest(name=row["id"]):
                if row["id"].endswith("failure"):
                    self.assertEqual(feasible, 0)
                    self.assertEqual(row["violations"], list(range(len(events))))
                else:
                    self.assertGreater(feasible, 0)
                    self.assertEqual(row["violations"], [])

    def test_lll_star(self):
        for problem in ("sat", "color"):
            w = by_id(f"lll-{problem}-asymmetric")
            self.assertEqual(w["rhs"], ["64/375", "2/15", "2/15", "2/15"])
            # The center fails even at the maximizer of x(1-x)^3.
            rows = prob.lll(problem, w["events"], [Q(1, 4)] * 4)
            self.assertLess(rows[0][2], rows[0][1])
            w["neighbors"][0].pop()
            self.assertRaises(ValueError, prob.verify, w)

    def test_lll_invalid_witnesses(self):
        for problem, events, x in (
            ("sat", [[1, -1]], [Q(1, 2)]),
            ("sat", [[1, 0]], [Q(1, 2)]),
            ("color", [[-1, 2]], [Q(1, 2)]),
            ("color", [[]], [Q(1, 2)]),
            ("sat", [[1]], []),
            ("sat", [[1]], [0]),
            ("sat", [[1]], [1]),
        ):
            self.assertRaises(ValueError, prob.lll, problem, events, x)

    def test_cantelli_tight_and_forged(self):
        w = by_id("moments-tight")
        self.assertEqual(w["cantelli"], ["1/3", "1/3"])
        self.assertEqual(w["markov"], ["1/3", "1/3"])
        self.assertEqual(w["paley_zygmund"], ["1/3", "1/12"])
        forgery = by_id("moments-forged")
        self.assertLess(Q(forgery["forged_bound"]), Q(w["cantelli"][0]))
        w["variance"] = forgery["forged_variance"]
        w["cantelli"][1] = forgery["forged_bound"]
        self.assertRaises(ValueError, prob.verify, w)

    def test_degenerate_and_signed_laws(self):
        self.assertEqual(prob.moments([-1, 1], [Q(1, 2)] * 2), (0, 1, 1))
        claims = prob.concentration([2], [1], 2, 1, 0)
        self.assertEqual(claims["cantelli"], (0, 0))
        self.assertEqual(claims["paley_zygmund"], (1, 1))

    def test_invalid_laws(self):
        for xs, ps in (([], []), ([0], [0]), ([0, 1], [1]), ([0, 1], [-1, 2]), ([0.5], [1])):
            self.assertRaises(ValueError, prob.moments, xs, ps)
        for x, a, t, theta in ((-2, 1, 1, 0), (0, 1, 1, 0), (1, 0, 1, 0),
                               (1, 1, 0, 0), (1, 1, 1, 1), (1, 1, 1, -1)):
            self.assertRaises(ValueError, prob.concentration, [x], [1], a, t, theta)

    def test_taylor_monotonicity(self):
        self.assertEqual(prob.exp_upper(0, 8), 1)
        self.assertEqual(prob.exp_upper(1, 3), Q(3, 8))
        for k in range(12):
            self.assertGreater(prob.exp_upper(Q(4, 3), k), prob.exp_upper(Q(4, 3), k + 1))
        for x, k in ((-1, 8), (1, -1), (1, False)):
            self.assertRaises(ValueError, prob.exp_upper, x, k)

    def test_azuma_conditional_means(self):
        w = by_id("azuma-adaptive")
        self.assertEqual(w["tail"], "1/16")
        self.assertTrue(all(sum(map(Q, level)) == 0 for level in w["tree"]))
        # Permuting leaves preserves every unconditional moment.
        leaves = w["tree"][-1]
        leaves[0], leaves[-1] = leaves[-1], leaves[0]
        self.assertRaises(ValueError, prob.verify, w)

    def test_independent_sum(self):
        w = by_id("independent-coins")
        self.assertEqual(w["tail"], "53/576")
        self.assertEqual((w["hoeffding"][0], w["bernstein"][0]), ("4/3", "144/131"))
        # A true but needlessly weak bound fails the specified degree.
        w["bernstein"][1] = "1"
        self.assertRaises(ValueError, prob.verify, w)

    def test_unknown_and_untyped_claims(self):
        w = by_id("moments-tight")
        for bad in (None, {}, dict(w, id=[]), dict(w, extra="1"),
                    dict(w, mean=True), dict(w, second="6/2"), dict(w, variance=2)):
            self.assertRaises(ValueError, prob.verify, bad)


if __name__ == "__main__":
    unittest.main()
