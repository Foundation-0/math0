"""Challenge the same bounded byte verifier used by the command line."""

from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from certificates import COUNTS, DATA, encode, reference, verify_stream


def corruptions(line):
    row = json.loads(line)
    value = row["value"]
    field = next(iter(value))
    old = value[field]
    for delta in (-1, 1):
        if isinstance(old, list):
            changed = old[:-1] + [old[-1] + delta] if old else [delta]
        else:
            changed = old + delta
        yield encode(dict(row, value={**value, field: changed}))
    yield encode(dict(row, value={**value, field: True}))
    yield encode(dict(row, value=None))
    yield encode({k: v for k, v in row.items() if k != "value"})
    yield encode(dict(row, extra=1))
    yield encode(dict(row, index=str(row["index"])))
    yield encode(dict(row, index=row["index"] + 1))
    yield encode(dict(row, index=float(row["index"])))
    yield encode(dict(row, family=row["family"].upper()))
    yield b'{"index":-1,' + line[1:]  # a last-key-wins decoder would accept this
    yield b'{"value":NaN,' + line[1:]
    yield b"\xff" + line
    yield line[:-1] + b"\x00\n"
    yield line[:-2] + b"\n"
    yield b" " + line
    yield line[:-1] + b"\r\n"
    yield line[:-1] + b"{}\n"
    yield b""
    yield line * 2


def consistent_forgery(lines, kind):
    """Preserve a local relation while contradicting another certificate."""
    result = []
    for line in lines:
        row = json.loads(line)
        family, n, value = row["family"], row["index"], row["value"]
        if kind == "divisible":
            # p(999) lies on two progressions. Keep both quotients integral.
            if family == "euler" and n == 999:
                value["p"] += 35
            if family in ("ramanujan_5", "ramanujan_7") and value["index"] == 999:
                value["p"] += 35
                value["quotient"] += 35 // int(family[-1])
        if kind == "inverse" and family == "stirling":
            # The swapped matrices still multiply to I in both orders.
            value["first"], value["second"] = value["second"], value["first"]
        if kind == "peaks" and family == "paths" and n == 40:
            # Preserve both the ordinary and 2^k-weighted row sums.
            for k, delta in enumerate((2, -3, 1), 1):
                value["narayana"][k] += delta
        if kind == "glaisher" and family == "glaisher" and n == 250:
            value["odd"] += 1
            value["distinct"] += 1
        result.append(encode(row))
    return b"".join(result)


def candidates(lines):
    # Change both endpoints of every family, including the singleton constant
    # coefficients and the largest integer witnesses.
    positions = {}
    for i, line in enumerate(lines):
        positions.setdefault(json.loads(line)["family"], []).append(i)
    for family in COUNTS:
        for i in (positions[family][0], positions[family][-1]):
            prefix, suffix = b"".join(lines[:i]), b"".join(lines[i+1:])
            for bad in corruptions(lines[i]):
                yield prefix + bad + suffix
    data = b"".join(lines)
    yield b""
    yield data[:-1]
    yield b"\xef\xbb\xbf" + data
    yield b"".join(reversed(lines))
    yield data + b"\n"
    yield data + lines[0]
    yield data + b"\x00"
    yield b"9" * (1 << 20) + data
    for kind in ("divisible", "inverse", "peaks", "glaisher"):
        yield consistent_forgery(lines, kind)


class VerificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.expected = reference()

    def test_canonical(self):
        with DATA.open("rb") as stream:
            verify_stream(stream, self.expected)
        self.assertEqual(len(self.expected), 2561)
        self.assertEqual(len(COUNTS), 19)
        for line in self.expected:
            self.assertEqual(line, encode(json.loads(line)))

    def test_corrupt_records(self):
        seen = set()
        for count, fixture in enumerate(candidates(self.expected), 1):
            digest = sha256(fixture).digest()
            self.assertNotIn(digest, seen)
            seen.add(digest)
            with self.subTest(case=count), self.assertRaises(ValueError):
                verify_stream(BytesIO(fixture), self.expected)
        self.assertEqual(len(seen), 772)
        print(f"Corruptions checked {len(seen)}/772")


if __name__ == "__main__":
    unittest.main()
