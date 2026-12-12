"""Wire format, independent reproduction and corpus-level checks."""

from collections import Counter
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import generate
import verify


class RecordTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = generate.DATA.read_bytes()
        cls.records = list(map(json.loads, cls.data.splitlines()))

    def test_reproduction(self):
        self.assertEqual(generate.render().encode("ascii"), self.data)
        self.assertEqual(len(set(self.data.splitlines())), len(self.records))

    def test_verification(self):
        self.assertEqual(verify.verify_file(generate.DATA),
                         Counter(tree=51, ruin=54, azuma=16, kelly=24,
                                 doubling=13, rounding=2, obstruction=3))

    def test_invalid_syntax(self):
        for line in ('{"kind":"tree","kind":"tree"}', '[]', 'false', '{}', 'null',
                     '{"kind":[]}', '{"kind":"fake"}', '{"kind":"kelly","p":NaN}',
                     '{"kind":"tree","level":1.0}', '[1e-200]', '1' * 65537, '[' * 2000):
            with self.subTest(line=line[:30]), self.assertRaises(ValueError):
                verify.verify_line(line)

    def test_schema(self):
        for r in self.records:
            with self.assertRaises(ValueError):
                verify.verify_line(json.dumps({**r, "extra": 1}))
            with self.assertRaises(ValueError):
                verify.verify_line(json.dumps({k: v for k, v in r.items() if k != "kind"}))
        tree = self.records[0]
        for key, value in (("process", []), ("relation", []), ("atoms", [False]),
                           ("law", ["1", "0"]), ("law", ["1/2"]), ("drift", None),
                           ("level", "0"), ("level", 1), ("hit", False)):
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                verify.verify_line(json.dumps({**tree, key: value}))

    def test_canonical_fractions(self):
        for invalid in ("+1", " 1", "2/2", "-0", "2/1", "01/4", "3/0", "1/-3", "2.3",
                        "1/03", "1e2", "2" * 101, None, 1, True, Q(1, 2)):
            with self.subTest(value=invalid), self.assertRaises(ValueError):
                verify.rational(invalid)
        for valid in ("-2/3", "0", "12345", "1/13"):
            self.assertEqual(verify.rational(valid), Q(valid))

    def test_line_errors(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "examples"
            path.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "empty"):
                verify.verify_file(path)
            for junk in (b"\xff", b" ", b"{}\n", b" " * 65537):
                path.write_bytes(self.data.splitlines(keepends=True)[0] + junk)
                with self.assertRaisesRegex(ValueError, "line 2"):
                    verify.verify_file(path)

    def test_azuma_scales(self):
        for d in (Q(1, 2**32), 1000):
            record = generate.azuma(3, d, 0)
            self.assertEqual(verify.verify_line(json.dumps(generate.wire(record))), "azuma")

    def test_anticipation_is_required_for_negative_examples(self):
        bad = next(r for r in self.records if r["kind"] == "obstruction")
        # Stopping at the horizon on both paths is honest and gives no gain.
        with self.assertRaisesRegex(ValueError, "lookahead"):
            verify.verify_line(json.dumps({**bad, "stop": [1, 1], "stopped": "0"}))
        with self.assertRaisesRegex(ValueError, "transfer"):
            verify.verify_line(json.dumps({**bad, "noise": bad["drift"], "drift": bad["noise"]}))

    def test_false_stopping_rules(self):
        tree = generate.wire(generate.tree(2, Q(1, 2), 0))
        # The mean alone cannot distinguish a different bounded stopping rule.
        with self.assertRaisesRegex(ValueError, "first crossing"):
            verify.verify_line(json.dumps({**tree, "stop": [2] * 4}))


if __name__ == "__main__":
    unittest.main()
