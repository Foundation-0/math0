"""Take exact rational certificates across the native integer boundary."""

from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from native import Network, build, supported


def _pack(r):
    caps = list(map(Fraction, r["capacities"]))
    flows = list(map(Fraction, r["flow"]))
    unit = lcm(*(x.denominator for x in caps + flows))
    arcs = [(u, v, int(c * unit), int(f * unit))
            for (u, v), c, f in zip(r["edges"], caps, flows)]
    return Network(r["n"], r["s"], r["t"], arcs, r["S"]), unit


class NativeRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build()
        with (ROOT / "data" / "certificates.jsonl").open(encoding="utf-8") as stream:
            cls.records = [json.loads(line) for line in stream]
        cls.modes = supported() + ("auto",)

    def test_scaled_optima(self):
        optima = [r for r in self.records if r["kind"] == "max_flow"]
        self.assertEqual(len(optima), 16)
        for record in optima:
            network, scale = _pack(record)
            for mode in self.modes:
                answer = network.evaluate(mode)
                self.assertTrue(answer.certified)
                self.assertNotIn(record["t"], answer.reachable)
                self.assertLessEqual(answer.reachable, set(record["S"]))
                self.assertEqual(Fraction(answer.cut, scale), Fraction(record["value"]))
                for (u, v), c, f in zip(record["edges"], record["capacities"], record["flow"]):
                    residual = answer.forward[u * record["n"] + v]
                    self.assertEqual(Fraction(residual, scale), Fraction(c) - Fraction(f))

    def test_unrounded_failures(self):
        failures = [r for r in self.records if r["kind"] == "drift"]
        self.assertEqual(len(failures), 4)
        for record in failures:
            network, scale = _pack(record)
            self.assertEqual(scale, 1)
            for mode in self.modes:
                result = network.evaluate(mode)
                self.assertFalse(result.certified)
                self.assertEqual(result.value, record["value"])
                if record["fault"] == "gap":
                    self.assertTrue(result.feasible)
                    self.assertEqual(result.cut - result.value, 1)
                    self.assertIn(record["t"], result.reachable)
                else:
                    self.assertEqual(result.cut, result.value)
                    self.assertFalse(result.feasible)
                    self.assertEqual(result.net[1], -1)

    def test_overflow_after_exact_wrap(self):
        # A lane ending at zero still overflowed on the way there.
        limit = 2**63 - 1
        amounts = [(1, limit), (9, limit), (17, 2)]
        for flow in (False, True):
            arcs = [(0, v, c, c if flow else 0) for v, c in amounts]
            network = Network(24, 0, 23, arcs, [0, 1, 9, 17] if flow else [0])
            for mode in self.modes:
                with self.assertRaises(OverflowError):
                    network.evaluate(mode)


if __name__ == "__main__":
    unittest.main()
