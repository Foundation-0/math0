"""Adversarial changes to complete certificate streams and native records."""

from copy import deepcopy
from io import BytesIO
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from matroid.core import CertificateError
from matroid.corpus import records
from matroid.replay import check_stream, encode, native_input


TARGETS = {
    "matroid": ("rank", "ranks", "submodular_pairs"),
    "greedy": ("basis", "value", "optimal_bases"),
    "minor": ("columns", "square_minors", "operation"),
    "intersection": ("set", "parts", "dual"),
    "duality": ("complements", "masks", "name"),
    "greedy-failure": ("exchange", "greedy", "best_value"),
    "U24": ("searches", "columns_F3_and_Q", "name"),
    "F7": ("determinants", "lines", "forced_line"),
    "F7-dual": ("columns_F2", "rank_masks", "required_characteristic"),
    "Non-Pappus": ("lines", "forced_basis_on_line", "degree_bounds"),
    "binary32": ("determinant", "exact_second_pivot", "binary32_rank"),
}


def change(value):
    if isinstance(value, (list, dict)):
        key = 0 if isinstance(value, list) else sorted(value)[-1]
        value[key] = change(value[key])
        return value
    if type(value) is int:
        return value ^ 1
    if value in ("delete", "contract"):
        return "contract" if value == "delete" else "delete"
    return "0" if value != "0" else "1"


class ReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (ROOT / "build/check").exists():
            subprocess.run(["make", "-s", "build/check"], cwd=ROOT, check=True)
        cls.rows = list(records())
        cls.expected = tuple(map(encode, cls.rows))
        cls.payload = (ROOT / "data" / "certificates.jsonl").read_bytes()
        check_stream(BytesIO(cls.payload), cls.expected)
        cls.native = list(native_input(cls.rows))

    def test_edited_claims(self):
        rejected = offset = 0
        for number, (row, line) in enumerate(zip(self.rows, self.expected, strict=True), 1):
            key = row["kind"] if row["kind"] != "obstruction" else row["name"]
            changes = set()
            for field in TARGETS[key]:
                forged = deepcopy(row)
                forged[field] = change(forged[field])
                replacement = encode(forged)
                self.assertNotEqual(line, replacement)
                changes.add(replacement)
                bad = self.payload[:offset] + replacement + self.payload[offset+len(line):]
                with self.assertRaisesRegex(CertificateError, f"record {number}$"):
                    check_stream(BytesIO(bad), self.expected)
                rejected += 1
            self.assertEqual(len(changes), 3)
            offset += len(line)
        self.assertEqual(rejected, 1005)
        self.assertEqual(offset, len(self.payload))

    def test_framing_and_encoding(self):
        first, second, *tail = self.expected
        body = b"".join(tail)
        full = self.payload
        cases = (
            b"", full[:-1], full[:-len(tail[-1])], full + first, full + b"\n",
            b"\xef\xbb\xbf" + full, full.replace(b"\n", b"\r\n"),
            second + first + body, first + first + body, second + body,
            b'{"rank":0,' + full[1:], full.replace(b'"rank":0', b'"rank":false', 1),
            full.replace(b'"rank":0', b'"rank":0.0', 1),
            full.replace(b'"rank":0', b'"rank":NaN', 1),
            full.replace(b'"rank":0', b'"rank":' + b"9" * 10000, 1),
            b"\xff" + full[1:], full + b"\x00", b" " + full,
        )
        self.assertEqual(len(set(cases)), 18)
        for payload in cases:
            with self.assertRaises(CertificateError):
                check_stream(BytesIO(payload), self.expected)

    def test_native_replay(self):
        output = subprocess.check_output([ROOT / "build/check"], input=b"".join(self.native))
        self.assertEqual(output, b"tables=47 intersections=9\n")

    def test_native_failures(self):
        single = bytes([1, 2, 0, 1, 1, 1])
        pair = next(row for row in self.native if row[0] == 2)
        gap = self.native[-1]
        self.assertEqual(gap[0], 3)
        cases = (
            b"", b"\x01", b"\x00\x02", b"\x04\x00", b"\x01\x0b",
            single[:-1], single + b"\xff", bytes([1, 1, 1, 1]), bytes([1, 1, 0, 2]),
            bytes([1, 2, 0, 1, 1, 0]), bytes([1, 2, 0, 1, 0, 2]),
            bytes([1, 3, 0, 1, 1, 1, 1, 1, 2, 2]),  # Hereditary exchange failure.
            pair[:-1], pair[:-6] + bytes(2) + pair[-4:], pair[:-6] + b"\xff" * 6,
            pair[:-4] + bytes(4), pair[:-2] + pair[-4:-2], gap[:-8] + bytes(2) + gap[-6:],
            gap[:-6] + bytes([1, 0, 2, 0, 12, 0]),  # Valid partition, loose bound.
            bytes([3, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0]),  # No gap.
        )
        self.assertEqual(len(set(cases)), 20)
        for payload in cases:
            result = subprocess.run([ROOT / "build/check"], input=payload, capture_output=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertFalse(result.stdout)


if __name__ == "__main__":
    unittest.main()
