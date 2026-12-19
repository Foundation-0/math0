"""Wire format, adversarial corpus and independent numerical spot checks."""

import io
import sys
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from markovcert import codec, drift, suite


def leaves(value, path=()):
    if isinstance(value, (dict, list)):
        items = value.items() if isinstance(value, dict) else enumerate(value)
        for key, child in items:
            yield from leaves(child, path + (key,))
    else:
        yield path, value


def change(record, path, new):
    modified = deepcopy(record)
    node = modified
    for key in path[:-1]:
        node = node[key]
    node[path[-1]] = new
    return codec.encode(modified)


def shifted(value):
    if type(value) is int:
        return value + 1
    try:
        return str(codec.read_q(value) + Q(1, 97))
    except ValueError:
        return value + "!"


def corruptions(record):
    # Spread changes over the complete tree, including the last leaf. Give
    # each small specimen extra type changes to keep the same per-case budget.
    paths = [(path, v) for path, v in leaves(record) if path[0] not in ("id", "kind")]
    count = min(len(paths), 16)
    for i in range(count):
        path, value = paths[i * (len(paths) - 1) // (count - 1)]
        yield change(record, path, shifted(value))
    for i in range(16 - count):
        path, _ = paths[i % count]
        yield change(record, path, (None, False, [])[i // count])
    for key in ("id", "kind"):
        yield codec.encode({k: v for k, v in record.items() if k != key})
    yield codec.encode(dict(record, extra=[]))
    yield change(record, ("id",), False)
    raw = codec.encode(record)
    yield raw[:-2] + b',"id":"duplicate"}\n'
    yield raw.replace(b"{", b'{"x":NaN,', 1)
    yield raw.replace(b"{", b'{"x":1e9999,', 1)
    yield raw[:-2] + b'\xff\n'


class TestRecords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = suite.DEFAULT.read_bytes()
        cls.lines = cls.raw.splitlines(keepends=True)
        cls.items = {r["id"]: r for r in map(codec.decode, cls.lines)}

    def test_reproducible_corpus(self):
        self.assertEqual(len(suite.ORDER), 28)
        self.assertEqual(suite.verify_stream(io.BytesIO(self.raw)), 28)
        self.assertEqual(b"".join(suite.generate()), self.raw)

    def test_inventory(self):
        a, b, *tail = self.lines
        for malformed in (b"", a + a, b + a, b"".join(tail), self.raw[:-1], self.raw + b"\n"):
            with self.assertRaises(ValueError):
                suite.verify_stream(io.BytesIO(malformed))

    def test_corrupt_records(self):
        rejected = set()
        for name, item in self.items.items():
            cases = list(corruptions(item))
            self.assertEqual(len(cases), 24, name)
            for i, case in enumerate(cases):
                with self.subTest(name=name, case=i):
                    self.assertNotIn(case, rejected)
                    with self.assertRaises(ValueError):
                        suite.verify_record(codec.decode(case))
                    rejected.add(case)
        self.assertEqual(len(rejected), 672)
        print(f"Corrupt records rejected {len(rejected)}/672", flush=True)

    def test_numeric_syntax(self):
        for value in ("+1", "2/4", "-0", "03", "00/1", "1/0", "1/1", "0.1",
                      "1e5", "1/", "\u0660", "2/-3", "9" * 2049, 1, True, None):
            with self.assertRaises(ValueError):
                codec.read_q(value)
        self.assertEqual(codec.read_q("-3/2"), Q(-3, 2))
        self.assertFalse(codec.same({"a": [1]}, {"a": [True]}))

    def test_json_syntax(self):
        for raw in (b'{"v":1,"v":1}\n', b'{"x":1.0}\n', b'{"v":-0}\n',
                    b'{"v":1} \n', b'{"v":0}', b'[]\n', b"\x80", b'{"x":Infinity}\n',
                    b'{"v":' + b"2" * 2049 + b"}\n", b"[" * 5000,
                    b"x" * (codec.MAX_LINE + 1)):
            with self.assertRaises(ValueError):
                codec.decode(raw)

    def test_power_mass(self):
        r = self.items["drift-power"]
        stored = sum(Q(float.fromhex(x)) for x in r["binary64"])
        self.assertLess(stored, 1)
        self.assertEqual(stored - 1, Q(r["mass_error"]))
        self.assertEqual(Q(r["bridge"]), Q(1, 10**10))

    def test_barbell_residuals(self):
        p = drift.barbell(4, Q(1, 10**10))
        self.assertEqual(p[3][4], 1 - sum(p[3][:4]))
        self.assertEqual([sum(col) for col in zip(*p)], [1] * 8)
        for k, b in [(1, Q(1, 2)), (4, Q(1, 2)), (4, 0.1)]:
            with self.assertRaises(ValueError):
                drift.barbell(k, b)

    def test_rayleigh_sign(self):
        r = self.items["drift-rayleigh"]
        self.assertLess(float.fromhex(r["binary64"]), 0)
        self.assertEqual(Q(r["rayleigh_gap_upper"]), Q(1, 45 * 10**17))

    def test_ruin_underflow(self):
        r = self.items["drift-ruin"]
        self.assertEqual(Q(r["loss_penultimate"]), Q(98, 99**180 - 1))
        self.assertEqual(float.fromhex(r["binary64"]), 0.0)
        self.assertLess(Q(r["mass_error_1"]), 0)


if __name__ == "__main__":
    unittest.main()
