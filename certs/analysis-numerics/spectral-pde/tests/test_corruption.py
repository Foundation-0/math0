"""Alter proof contents before verification, independently of file hashes."""

from copy import deepcopy
from fractions import Fraction as Q
from io import BytesIO
from pathlib import Path
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from spectral import corpus, projection


def _leaves(value, path):
    if type(value) is list and value:
        for i, child in enumerate(value):
            yield from _leaves(child, (*path, i))
    else:
        yield path, value


def _edits(value):
    if type(value) is bool:
        return (not value, int(value))
    if type(value) is int:
        return (value + 1, value - 1)
    if type(value) is list:
        return (["1"], None)
    if re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value):
        return (str(Q(value) + 1), str(Q(value) - 1))
    if "0x" in value:
        return ((float.fromhex(value) + 1).hex(), (float.fromhex(value) - 1).hex())
    return (value.upper(), "")


def _corruptions(record):
    # Reach different mathematical claims before revisiting a field.
    preferred = ["matrix", "lower", "pivots", "sturm", "characteristic", "intervals",
                 "inverse", "faces", "potential", "rows", "rayleigh", "gershgorin"]
    keys = sorted(record.keys() - {"id"},
                  key=lambda k: (preferred.index(k) if k in preferred else len(preferred), k))
    leaves = [list(_leaves(record[k], (k,))) for k in keys]
    count = 0
    for alternative in range(2):
        for offset in range(2):
            for field in leaves:
                if offset >= len(field):
                    continue
                path, old = field[offset]
                changed = deepcopy(record)
                parent = changed
                for key in path[:-1]:
                    parent = parent[key]
                parent[path[-1]] = _edits(old)[alternative]
                yield corpus.encode(changed)
                count += 1
                if count == 12:
                    break
            if count == 12:
                break
        if count == 12:
            break
    # Four independent format and schema failures per record.
    yield corpus.encode(dict(record, unexpected=True))
    yield corpus.encode(dict(record, id=record["id"] + "-unknown"))
    del_field = dict(record)
    del del_field[keys[0]]
    yield corpus.encode(del_field)
    yield b'{"id":null,' + corpus.encode(record)[1:]


class CorruptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = corpus.DATA.read_bytes()
        cls.records = corpus.read(BytesIO(cls.raw))

    def test_corrupt_records(self):
        seen = set()
        for record in self.records:
            cases = list(_corruptions(record))
            self.assertEqual(len(cases), 16)
            for i, line in enumerate(cases):
                with self.subTest(record=record["id"], case=i):
                    self.assertNotIn(line, seen)
                    with self.assertRaises(ValueError):
                        corpus.decode(line)
                    seen.add(line)
        self.assertEqual(len(seen), 768)
        print(f"Corrupt JSON records rejected {len(seen)}/768")

    def test_integrity_of_collection(self):
        self.assertEqual(len(self.records), 48)
        self.assertEqual(corpus.generate(), self.raw)
        lines = self.raw.splitlines(keepends=True)
        for stream in (lines[1:], lines[:-1], lines + lines[-1:],
                       lines[:1] + lines, [lines[1], lines[0], *lines[2:]]):
            with self.assertRaises(ValueError):
                corpus.read(BytesIO(b"".join(stream)))

    def test_hostile_syntax(self):
        valid = corpus.encode(self.records[0])
        for line in (b"", b"\xff", b"[" * 2000 + b"]" * 2000,
                     b'{"a":true,"a":false}\n', b'{"a":999999999}\n', b"0.125\n",
                     b"NaN\n", b"Infinity\n", b"null\n", b" " * 16385,
                     valid.rstrip(), b" " + valid, valid[:-1] + b"\r\n"):
            with self.assertRaises(ValueError):
                corpus.decode(line)


class NativeProofTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["make", "-s", "build/proof"], cwd=ROOT, check=True)
        with corpus.DATA.open("rb") as stream:
            cls.lines = [line for r in corpus.read(stream) if (line := projection.project(r))]

    def run_checker(self, packet, expected):
        result = subprocess.run([str(ROOT / "build" / "proof")], input=packet, capture_output=True)
        self.assertEqual(result.returncode, expected, result.stderr)
        if expected:
            self.assertIn(b"proof ", result.stderr)
        return result

    def test_corrupt_projections(self):
        self.assertEqual(len(self.lines), 45)
        valid = self.run_checker(b"".join(self.lines), 0)
        self.assertEqual(valid.stdout, b"C proofs verified: 45\n")
        for i, line in enumerate(self.lines):
            fields = line.split()
            fields[-1] = str(Q(fields[-1].decode()) + 1).encode()
            with self.subTest(index=i):
                self.run_checker(b" ".join(fields) + b"\n", 1)

    def test_reject_invalid_native_inputs(self):
        for packet in (b"", b"\n", b"Z\n", b"S 10\n", b"S 2 1\n", b"T 1 0",
                       b"T 1 00\n", b"T 1 2/4\n", b"T 1 1/0\n", b"T 2 -0\n",
                       b"T 1 9223376836854775808\n", b"T 1 9223376836854775807\n",
                       b"S 1 1 159/20 159/20 159/20 589494432184819270/1671123977044692989\n",
                       b"M 1 1 0 1 1 0 0 1 1 0 0 1\n",
                       b"M 1 0 2 1 -1 2 0 -1 0 0 0 1\n",
                       b"S" * 32768 + b"\n", self.lines[0][:-1] + b" 0\n",
                       self.lines[1][:-1] + b"\x00\n"):
            self.run_checker(packet, 1)


if __name__ == "__main__":
    unittest.main()
