"""Validation boundaries for serialized proofs and the independent C checker."""

import sys
import unittest
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

if __name__ == "__main__" and not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import crosscheck, records, sdp


class Collection(unittest.TestCase):
    def test_collection(self):
        proofs = records.read_all()
        self.assertEqual(len(proofs), 24)
        self.assertEqual({r["id"] for r in proofs}, records.NAMES)

    def test_identical_generation(self):
        self.assertEqual(records.generate(), records.CORPUS.read_bytes())

    def test_duplicate_or_incomplete(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "proofs.jsonl"
            raw = records.CORPUS.read_bytes()
            first, rest = raw.split(b"\n", 1)
            path.write_bytes(rest)
            with self.assertRaisesRegex(ValueError, "incomplete"):
                records.read_all(path)
            path.write_bytes(raw + first)
            with self.assertRaisesRegex(ValueError, "repeated"):
                records.read_all(path)

    def test_nested_duplicate_keys(self):
        first = records.CORPUS.read_bytes().splitlines()[0]
        bad = first.replace(b'"x_ldl":{', b'"x_ldl":{"d":[],')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            records.read_one(bad)

    def test_bounded_reader(self):
        for raw in (b"[1]", b"{}", b"[" * 2000, b" " * (records.LIMIT+1),
                    b"[1e0]", b'{"x":1234567890}', b"[[]" + b",[]"*65 + b"]",
                    b'{"kind":[],"id":[]}', b"[NaN]", b'{"id":"\\udcff"}'):
            with self.assertRaises(ValueError):
                records.read_one(raw)

    def test_model_binding(self):
        r = sdp.examples()[0]
        r["c"][0][0] = "7"
        r["y"][0] = "25/4"
        r["primal"] = r["dual"] = "22"
        # Both slacks and the gap are unchanged. This is a different problem.
        with self.assertRaisesRegex(ValueError, "changed problem"):
            records.read_one(records.serialize(r))

    def test_alternative_serialized_witness(self):
        r = next(z for z in sdp.examples() if z["id"] == "finite-gap")
        r["x"][2][2] = r["x_ldl"]["d"][2] = "999/1000"
        self.assertEqual(records.read_one(records.serialize(r)), r)


class NativeCertificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus = records.read_all()
        cls.run_c = staticmethod(crosscheck.checker())
        cls.pairs = {key: (pair, mode)
                     for key, pair, mode in crosscheck.rational_pairs(cls.corpus)}

    def test_complete_rational_coverage(self):
        excluded = {p + cycle for cycle in ("c5", "c7", "c9") for p in ("gw-", "theta-")}
        self.assertEqual(set(self.pairs), records.NAMES - excluded)
        self.assertEqual(crosscheck.verify(self.corpus), 18)

    def test_noncomplementary_pairs(self):
        for name in ("unattained", "finite-gap"):
            pair, mode = self.pairs[name]
            self.assertFalse(mode)
            self.assertTrue(self.run_c(*crosscheck.frame(pair), False))
            self.assertFalse(self.run_c(*crosscheck.frame(pair)))

    def test_unbounded_python_values(self):
        self.assertFalse(self.run_c(1, 0, 1, [2**64]))
        self.assertFalse(self.run_c(2**64+1, 0, 1, [0]*8))
        pair, _ = self.pairs["fixed-diagonal"]
        for q in (Fraction(1, 10**8), 10**20, 1.25, True):
            with self.assertRaises(ValueError):
                crosscheck.frame((*pair[:-1], q))

    def test_bad_lengths_and_scales(self):
        n, m, scale, words = crosscheck.frame(self.pairs["gw-k4"][0])
        for buf in ([], words[1:], words + [1]):
            self.assertFalse(self.run_c(n, m, scale, buf))
        for invalid in (0, -1, 10**7+1):
            self.assertFalse(self.run_c(n, m, invalid, words))
        for invalid in (-10**7-1, 10**7+1, -(2**63), 2**63-1):
            self.assertFalse(self.run_c(n, m, scale, [invalid, *words[1:]]))

    def test_indefinite_gram(self):
        q = [[1, 2], [2, 1]]
        eye = [[1, 0], [0, 1]]
        zero = [[0, 0], [0, 0]]
        for pivots in ([1, -3], [1, 3]):
            pair = ([], [], zero, q, [], ([[1, 0], [2, 1]], pivots), (eye, [0, 0]), 0, 0)
            self.assertFalse(self.run_c(*crosscheck.frame(pair)))

    def test_dual_slack_reconstructed(self):
        pair, _ = self.pairs["reduced-face"]
        # Change an active dual multiplier on the reduced face.
        forged = (*pair[:4], [0, 0], *pair[5:-1], 0)
        self.assertFalse(self.run_c(*crosscheck.frame(forged), False))

    def test_upper_triangle_not_ignored(self):
        n, m, scale, words = crosscheck.frame(self.pairs["trace-projector"][0])
        words[1] += 1
        words[n] -= 1
        # A skew change has zero inner product with a symmetric X.
        self.assertFalse(self.run_c(n, m, scale, words))

    def test_nonunit_factor(self):
        pair, _ = self.pairs["fixed-diagonal"]
        lower, diagonal = pair[5]
        lower_copy = [[row[0]*2, row[1]] for row in lower]
        factor = lower_copy, [diagonal[0]/4, diagonal[1]]
        bad = (*pair[:5], factor, *pair[6:])
        self.assertFalse(self.run_c(*crosscheck.frame(bad)))


if __name__ == "__main__":
    unittest.main()
