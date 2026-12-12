"""Check record validation independently of the ordered-file contract."""

from collections import Counter
from io import BytesIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import corpus, proofs


class CorpusTests(unittest.TestCase):
    def setUp(self):
        self.rows = [proofs.pratt(p) for p in (2, 3, 5)]
        self.lines = [corpus.encode(row) for row in self.rows]

    def check(self, lines):
        return corpus.check(BytesIO(b"".join(lines)), self.rows)

    def test_round_trip(self):
        self.assertEqual(self.check(self.lines), Counter(pratt=3))
        for row, line in zip(self.rows, self.lines):
            self.assertEqual(corpus.parse(line), row)

    def test_missing_duplicate_and_reordered(self):
        a, b, c = self.lines
        for lines in ([], [a, b], [a, c], [a, a, c], [b, a, c], [a, b, c, a], [a, b, c, b"\n"]):
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                self.check(lines)

    def test_other_valid_witness(self):
        other = corpus.encode(proofs.pratt(5, 3))
        self.assertEqual(corpus.parse(other)["g"], 3)
        with self.assertRaisesRegex(ValueError, "line 3"):
            self.check(self.lines[:2] + [other])

    def test_ambiguous_objects(self):
        for data in (b'{"n":2,"n":2}\n', b"false\n", b"null\n", b"{}\n",
                     self.lines[1].replace(b'"e":1', b'"e":true'),
                     self.lines[0].replace(b'"g":1', b'"g":1.0'),
                     self.lines[0].replace(b'"g":1', b'"g":1,"g":1')):
            with self.subTest(data=data), self.assertRaises(ValueError):
                corpus.parse(data)

    def test_input_bounds(self):
        for row in (dict(kind="sieve", n=2**32), dict(kind="dirichlet", n=10001),
                    dict(kind="miller_rabin", n=-1), dict(self.rows[2], n=2**128)):
            with self.assertRaises(ValueError):
                corpus.parse(corpus.encode(row))
        deep = b"[" * 4096 + b"]" * 4096 + b"\n"
        with self.assertRaises(ValueError):
            corpus.parse(deep)
        with self.assertRaisesRegex(ValueError, "record too large"):
            self.check([b" " * (corpus.MAX_ROW + 1)])

    def test_exponent_bound(self):
        row = self.rows[-1]
        row["factors"][0]["e"] = 2**120
        with self.assertRaises(ValueError):
            corpus.parse(corpus.encode(row))


if __name__ == "__main__":
    unittest.main()
