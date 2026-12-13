"""Integrity and interface checks beyond the individual record proofs."""

from collections import Counter
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import certify


class CatalogTests(unittest.TestCase):
    def test_canonical_bytes(self):
        records = certify.read_catalog()
        expected = "".join(certify.encode(r) + "\n" for r in certify.generate())
        self.assertEqual(certify.DATA.read_bytes(), expected.encode("ascii"))
        self.assertEqual(len({r["name"] for r in records}), len(records))
        self.assertEqual(Counter(r["kind"] for r in records), {
            "hadamard": 10, "conference": 8, "divisibility": 6, "design": 8,
            "brc": 2, "fisher": 1, "srg": 5, "srg_obstruction": 2, "nonisomorphic": 1,
        })

    def test_incomplete_or_reordered_catalog(self):
        lines = certify.DATA.read_bytes().splitlines(keepends=True)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "candidate"
            for bad in (lines[:-1], lines + lines[:1], lines[1:] + lines[:1],
                        [lines[0]] + lines[:-1], [b"\xff\n"] + lines[1:]):
                path.write_bytes(b"".join(bad))
                with self.assertRaises(ValueError):
                    certify.read_catalog(path)

    def test_dispatch_failures(self):
        for line in ('{"kind":"design","name":"petersen"}',
                     '{"kind":"srg","name":"unknown"}',
                     '{"kind":"other","name":"PG(2,2)"}',
                     '{"kind":[],"name":"x"}', '{"kind":"design","name":""}'):
            with self.assertRaises(ValueError):
                certify.verify_line(line)


if __name__ == "__main__":
    unittest.main()
