"""Reject malformed framing and canonical but scientifically altered records."""

from collections import Counter
import hashlib
from io import BytesIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import certify


def alterations(value):
    """Yield every single-leaf alteration, keeping all other fields intact."""
    if isinstance(value, dict):
        for key, child in value.items():
            for changed in alterations(child):
                yield {**value, key: changed}
    elif isinstance(value, list):
        for i, child in enumerate(value):
            for changed in alterations(child):
                yield value[:i] + [changed] + value[i+1:]
    elif isinstance(value, bool):
        yield not value
    elif isinstance(value, int):
        yield value + 1
    elif value is None:
        yield []
    else:
        yield "0" if value != "0" else "1"


def corruptions(rows):
    lines = list(map(certify.encode, rows))
    for i, row in enumerate(rows):
        prefix, line, suffix = b"".join(lines[:i]), lines[i], b"".join(lines[i+1:])
        for changed in alterations(row):
            yield "leaf", prefix + certify.encode(changed) + suffix
        for key in row:
            short = {k: v for k, v in row.items() if k != key}
            yield "missing_field", prefix + certify.encode(short) + suffix
        yield "extra_field", prefix + certify.encode({**row, "extra": 0}) + suffix
        yield "missing_row", prefix + suffix
        yield "duplicate_row", prefix + line + line + suffix
        yield "duplicate_key", prefix + b'{"id":null,' + line[1:] + suffix
        yield "bad_utf8", prefix + b"\xff" + line[1:] + suffix
        yield "truncated", prefix + line[:len(line)//2]
        yield "nonfinite", prefix + b'{"x":NaN,' + line[1:] + suffix
        if i:
            yield "reordered", prefix[:-len(lines[i-1])] + line + lines[i-1] + suffix
    raw = b"".join(lines)
    for data in (b"", raw + b"\n", raw[:-1], b"\x00" + raw, raw.replace(b"\n", b"\r\n"),
                 raw + b"{}", b" " * 1_000_000, b"[" * 100_000, raw + b"\x00"):
        yield "framing", data


class CorruptionTests(unittest.TestCase):
    def test_rejections(self):
        rows = certify.records()
        certify.verify(BytesIO(certify.DEFAULT.read_bytes()), rows)
        counts, seen = Counter(), set()
        for group, data in corruptions(rows):
            digest = hashlib.sha256(data).digest()
            self.assertNotIn(digest, seen, group)
            seen.add(digest)
            with self.assertRaises(ValueError, msg=group):
                certify.verify(BytesIO(data), rows)
            counts[group] += 1
        self.assertGreaterEqual(counts["leaf"], 500)
        self.assertEqual(sum(counts.values()), len(seen))
        print(f"Corruptions rejected {len(seen)}/{len(seen)}", dict(counts))


if __name__ == "__main__":
    unittest.main()
