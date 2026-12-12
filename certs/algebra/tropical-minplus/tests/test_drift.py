"""Replay the committed binary32 cases using the C arithmetic path."""

from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import unittest


ROOT = Path(__file__).resolve().parents[1]
BINARY = ROOT / "build" / ("drift-san" if os.getenv("SANITIZE") == "1" else "drift")


def dyadic(value):
    x = Fraction(value)
    if x.denominator & (x.denominator - 1):
        raise ValueError("replay requires a dyadic rational")
    return f"{x.numerator:#x}p{1 - x.denominator.bit_length()}"


def replay(point, terms):
    args = [BINARY, str(len(point)), *map(dyadic, point)]
    for row in terms:
        args.extend(map(dyadic, row))
    winner, *scores = subprocess.check_output(args, text=True).split()
    # Widening binary32 to binary64 preserves every finite value exactly.
    return int(winner), [str(Fraction(float.fromhex(v))) for v in scores]


class DriftTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not BINARY.is_file():
            subprocess.run(["make", "-s", str(BINARY.relative_to(ROOT))], cwd=ROOT, check=True)

    def test_hardware_replay(self):
        events = []
        for line in (ROOT / "data" / "certificates.jsonl").read_text(encoding="utf-8").splitlines():
            case = json.loads(line)
            if case["kind"] != "binary32":
                continue
            winner, scores = replay(case["point"], case["terms"])
            self.assertEqual(scores, case["rounded"])
            self.assertEqual(winner, case["rounded_winner"])
            events.append(case["event"])
        self.assertCountEqual(events, ["tie", "flip", "stable"] * 2)

    def test_separate_rounding(self):
        # Just above the halfway point. A binary64 intermediate loses the
        # last bit and gives the tie to the first row.
        point = [1 + Fraction(1, 2**24) + Fraction(1, 2**100)]
        self.assertEqual(replay(point, [[0, 1], [1, 0]]), (1, ["1", "8388609/8388608"]))
        # The product 1 - 2^-46 rounds to 1 before bias subtraction.
        # A fused operation would leave the second row ahead.
        h = Fraction(1, 2**23)
        threshold = -h * h / 2
        self.assertEqual(replay([1 + h], [[1 - h, -1], [0, threshold]]),
                         (0, ["0", str(threshold)]))


if __name__ == "__main__":
    unittest.main()
