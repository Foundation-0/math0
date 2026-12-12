"""Checks on the path witnesses independent of the stored corpus."""

import sys
import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import paths


class SimplexPaths(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.traces = {p["name"]: p for p in paths.records()}

    def test_replay(self):
        self.assertEqual(len(self.traces), 7)
        for name, trace in self.traces.items():
            with self.subTest(name=name):
                paths.verify(trace)

    def test_beale_cycle(self):
        for name in ("beale-dantzig", "beale-quarter-dantzig"):
            trace = self.traces[name]
            states = trace["states"]
            self.assertEqual(trace["period"], 6)
            self.assertEqual([s["enter"] for s in states[:-1]], [1, 2, 3, 4, 5, 6])
            self.assertEqual([s["leave"] for s in states[:-1]], [5, 6, 1, 2, 3, 4])
            self.assertEqual([s["step"] for s in states[:-1]], ["0"] * 6)
            self.assertEqual([s["objective"] for s in states], ["0"] * 7)
            self.assertEqual(states[0]["reduced"], states[-1]["reduced"])
            self.assertEqual(states[0]["basis"], states[-1]["basis"])

    def test_bland_exits(self):
        for name, entering, values, dual in (
            ("beale-bland", [1, 2, 3, 4, 5, 1, 3], ["0"] * 7 + ["1"], ["0", "18", "1"]),
            ("beale-quarter-bland", [1, 2, 3, 4, 1, 5], ["0"] * 5 + ["1/5", "5/4"],
             ["0", "3/2", "5/4"]),
        ):
            states = self.traces[name]["states"]
            self.assertEqual([s["enter"] for s in states[:-1]], entering)
            self.assertEqual([s["objective"] for s in states], values)
            self.assertEqual(states[-1]["x"], ["1", "0", "1", "0"])
            self.assertEqual(self.traces[name]["dual"], dual)

    def test_cube_gray_order(self):
        for d in (3, 4, 5):
            states = self.traces[f"klee-minty-{d}"]["states"]
            self.assertEqual(len(states), 1 << d)
            self.assertEqual(states[-1]["objective"], str(5 ** d))
            for k, state in enumerate(states):
                # Bit j selects the upper bound on coordinate j.
                bits = sum(1 << j for j, x in enumerate(state["x"]) if Fraction(x) > 0)
                self.assertEqual(bits, k ^ (k >> 1))

    def test_invalid_ratio_tie(self):
        for rule in ("bland", "dantzig"):
            trace = deepcopy(self.traces[f"beale-{rule}"])
            trace["states"][0]["leave"] = 6
            with self.assertRaisesRegex(ValueError, "leaving"):
                paths.verify(trace)

    def test_ambiguous_types(self):
        for field, wrong in (("enter", True), ("basis", [5.0, 6, 7]),
                             ("objective", 0), ("step", "0/1"), ("leave", 5.0)):
            trace = deepcopy(self.traces["beale-bland"])
            trace["states"][0][field] = wrong
            with self.assertRaises(ValueError):
                paths.verify(trace)
        trace = deepcopy(self.traces["klee-minty-5"])
        trace["period"] = False
        with self.assertRaises(ValueError):
            paths.verify(trace)

    def test_incomplete_and_padded_traces(self):
        for name, original in self.traces.items():
            with self.subTest(name=name):
                states = original["states"]
                for wrong in (states[:-1], states + [states[-1]]):
                    with self.assertRaises(ValueError):
                        paths.verify(dict(original, states=wrong))

    def test_corrupt_optimal_dual(self):
        for original in self.traces.values():
            if original["dual"] is not None:
                with self.assertRaises(ValueError):
                    paths.verify(dict(original, dual=["0"] * len(original["b"])))


if __name__ == "__main__":
    unittest.main()
