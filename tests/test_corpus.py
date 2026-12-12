"""Wire format and corpus integrity tests."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import certify


class CorpusTests(unittest.TestCase):
    def test_wire_format(self):
        for raw in [b'{"a":1,"a":1}', b'{"a":{"b":0,"b":false}}', b'[1.0]', b'1e0',
                    b'NaN', b'Infinity', b'-Infinity', b'-0', b'[', b'\xff',
                    b'8' * 257, b' ' * (2**20 + 1), b'[' * 2000 + b']' * 2000]:
            with self.assertRaises(ValueError):
                certify.decode(raw)

    def test_missing_duplicate_or_swapped(self):
        rows = certify.read(certify.ROOT / "data", "roots")
        for bad in [rows[:-1], rows + rows[:1], [rows[0]] * len(rows), rows[::-1], {}, None]:
            with self.assertRaises(ValueError):
                certify.verify_file("roots", bad)

    def test_schema(self):
        for group in certify.inventory():
            cases = {}
            for row in certify.read(certify.ROOT / "data", group):
                cases[row["kind"]] = row
            for row in cases.values():
                for bad in [dict(row, kind=3), dict(row, kind="other"), dict(row, id="other"),
                            dict(row, extra=0), {k: v for k, v in row.items() if k != "kind"}]:
                    with self.assertRaises(ValueError):
                        certify.verify_record(bad)

    def test_inventory(self):
        labels = [label for ids in certify.inventory().values() for label in ids]
        self.assertEqual(len(set(labels)), 68)
        self.assertEqual(len(labels), len(set(labels)))


if __name__ == "__main__":
    unittest.main()
