"""Closed-form checks on the counterexamples and the benchmark graphs."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import examples
import inference
import obstructions


class Examples(unittest.TestCase):
    def test_normalized_networks(self):
        for make in (examples.chain, examples.collider, examples.parity,
                     examples.diamond, examples.alarm, examples.asia):
            self.assertEqual(inference.brute_force(make(), {})[0], 1)

    def test_alarm_posterior(self):
        z, p = inference.brute_force(examples.alarm(), {"call1": 1, "call2": 1})
        self.assertEqual(z, Q(2084100239, 10**12))
        self.assertEqual(p["intrusion"][1], Q(592242590, 2084100239))

    def test_bad_network(self):
        for args in (("B", ("A",), [1]), ("B", (), [2]), ("B", (), [0.5])):
            with self.assertRaises(ValueError):
                examples.binary_cpt(*args)
        with self.assertRaises(ValueError):
            examples.bayes([("B", ("A",), [1, 0])])

    def test_fixed_point(self):
        result = obstructions.loopy(examples.ring())
        self.assertEqual(result["directed_updates"], 8)
        self.assertEqual(result["fixed_point_residual"], 0)
        self.assertEqual(result["exact"]["A"][0], Q(1037, 1297))
        self.assertEqual(result["beliefs"]["A"][0], Q(4, 5))
        self.assertEqual(result["z"] - result["bethe"], 1)

    def test_unrolled_cycle(self):
        result = obstructions.broken_rip(examples.ring())
        self.assertFalse(result["rip"])
        self.assertEqual(result["separators"][1], (1849, 484))
        self.assertEqual(result["path_z"], 2333)
        self.assertEqual(result["path_post"]["A"][0], Q(1555, 2333))
        self.assertLess(result["gap_a0"], 0)

    def test_hmm(self):
        result = obstructions.underflow()
        self.assertEqual(result["z"], Q(1, 2**360))
        self.assertEqual(result["terminal"], result["initial"])
        self.assertEqual(result["binary32"]["first_zero"], 25)
        self.assertEqual(result["max_scaled_error"], Q(1, 2**24))

    def test_native_binary32(self):
        subprocess.run(["make", "-s", "build/underflow"], cwd=ROOT, check=True)
        raw = subprocess.check_output([ROOT / "build" / "underflow"])
        self.assertEqual(json.loads(raw), obstructions.underflow()["binary32"])


if __name__ == "__main__":
    unittest.main()
