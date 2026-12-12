"""Independent record corruptions. Each case damages one proof in a valid bank."""

from copy import deepcopy
import json
from pathlib import Path
from random import Random
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verify import Catalog, DEFAULT, read


QUOTAS = {"integral": 192, "geometry": 144, "persistence": 216,
          "stability": 68, "contrast": 20}


def _leaves(value, path=()):
    if type(value) is list:
        for index, item in enumerate(value):
            yield from _leaves(item, path + (index,))
    elif type(value) is dict:
        for key, item in value.items():
            yield from _leaves(item, path + (key,))
    else:
        yield path, value


def _faults(key, proof):
    for path, old in _leaves(proof):
        field = path[0]
        # On the one-vertex dunce model d1=0. Any s0 solves both equations.
        if key == "geometry.dunce" and path[:2] == ("homotopy", 0):
            continue
        if field == "tree":
            yield path, -1
        elif field == "matching":
            yield path, proof[field][(path[1] + 1) % len(proof[field])]
        elif field == "hall":
            yield path, len(proof["matching"])
        elif field in ("R", "V"):
            # Change coefficients, keeping sparse rows sorted. An off-diagonal
            # entry of V could be a legitimate change by a cycle.
            if path[-1] == 1:
                j, pos = path[1:3]
                if field == "V" and proof[field][j][pos][0] != j:
                    continue
                if key.endswith(".F2"):
                    yield path[:-1], None  # delete the corresponding unit entry
                else:
                    yield path, old[1:] if old.startswith("-") else "-" + old
        elif type(old) is int:
            yield path, old + 1
        elif type(old) is str:
            yield path, "0" if old != "0" else "1"
        else:
            yield path, 0


def corruptions(records):
    """Sample without replacement, rotating through records and proof fields."""
    rng = Random(701)
    for kind, count in QUOTAS.items():
        buckets = {}
        for key, row in records.items():
            if key.split(".")[0] == kind:
                for path, replacement in _faults(key, row["proof"]):
                    buckets.setdefault((key, path[0]), []).append((path, replacement))
        for items in buckets.values():
            rng.shuffle(items)
        groups = list(buckets)
        rng.shuffle(groups)
        for i in range(count):
            group = groups.pop(0)
            key, _ = group
            path, replacement = buckets[group].pop()
            if buckets[group]:
                groups.append(group)
            row = deepcopy(records[key])
            obj = row["proof"]
            for step in path[:-1]:
                obj = obj[step]
            if replacement is None:
                del obj[path[-1]]
            else:
                obj[path[-1]] = replacement
            yield key, path, row


class BankTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = Catalog()
        cls.rows = read(DEFAULT)
        cls.catalog.check(cls.rows)

    def test_corruptions(self):
        seen = set()
        for key, path, row in corruptions(self.rows):
            with self.subTest(key=key, path=path):
                self.assertNotEqual(row, self.rows[key])
                seen.add(json.dumps(row, sort_keys=True))
                with self.assertRaises(ValueError):
                    self.catalog.check_one(key, row, self.rows)
        self.assertEqual(len(seen), 640)

    def test_regeneration(self):
        self.assertEqual(self.rows, self.catalog.generate())

    def test_input_binding(self):
        generated = self.catalog.generate()
        generated["persistence.rips.Q"]["input"][0][0] = "other"
        with self.assertRaisesRegex(ValueError, "input"):
            self.catalog.check(generated, use_native=False)

    def test_wrong_manifest_or_metadata(self):
        for bad in ({}, {**self.rows, "extra": {}}, dict(list(self.rows.items())[1:])):
            with self.assertRaisesRegex(ValueError, "record set"):
                self.catalog.check(bad)
        key = "contrast.55"
        row = deepcopy(self.rows[key])
        row["proof"]["qr_rank"] = True
        with self.assertRaisesRegex(ValueError, "exact integer"):
            self.catalog.check_one(key, row, self.rows)

    def test_parser(self):
        valid = '{"id":"k","proof":{},"input":[]}'
        invalid = ['{"id":"a","id":"b","proof":{},"input":[]}', '[]', valid + "\n" + valid]
        invalid.extend(valid.replace('{}', token) for token in ("1.0", "NaN", "Infinity"))
        with TemporaryDirectory() as folder:
            path = Path(folder) / "record"
            for text in invalid:
                path.write_text(text, encoding="utf-8")
                with self.subTest(text=text), self.assertRaises(ValueError):
                    read(path)


if __name__ == "__main__":
    unittest.main()
