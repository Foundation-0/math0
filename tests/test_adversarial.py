"""Reproducible arithmetic faults, false mathematical claims and damaged JSON."""

import io
import json
import sys
import unittest
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import product
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import certify
import semiring


def leaves(obj, path=()):
    if isinstance(obj, list):
        for i, child in enumerate(obj):
            yield from leaves(child, path + (i,))
    elif isinstance(obj, dict):
        for key, child in obj.items():
            yield from leaves(child, path + (key,))
    else:
        yield path, obj


def replace(obj, path, value):
    new = deepcopy(obj)
    parent = new
    for key in path[:-1]:
        parent = parent[key]
    parent[path[-1]] = value
    return new


def claims(record):
    """Change one mathematically constrained value while preserving its type."""
    fields = {
        "semiring": ("sums", "products"),
        "star": ("potential", "dist"),
        "negative": ("weight",),
        "karp": ("mean", "dp", "potential"),
        "eigen": ("vector", "value", "period", "transient"),
        "binary32": ("exact", "rounded", "winner", "rounded_winner"),
    }
    for path, value in leaves(record):
        if path[0] == "cells" and "inverse" in path:
            new = str(Fraction(value) + Fraction(1, 37))
            yield path, replace(record, path, new)
            continue
        if path[0] in ("numerator", "denominator"):
            if not ("terms" in path or "gap" in path or ("mix" in path and path[-1] == 1)):
                continue
        elif path[0] not in fields.get(record["kind"], ()):
            continue
        if value is None:
            continue
        if path[0] in ("winner", "rounded_winner"):
            new = (value + 1) % len(record["terms"])
        elif type(value) is int:
            new = value + 1
        else:
            new = str(Fraction(value) + Fraction(1, 37))
        yield path, replace(record, path, new)


def encode(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":")).encode("ascii")


def corruptions(record):
    """Systematic type confusion, field loss and raw stream damage."""
    data = encode(record)
    yield data[:-1]
    yield data + b"{}"
    yield data + b"\xff"
    yield b'{"kind":null,' + data[1:]
    yield encode(dict(record, extra=0))
    for field in record:
        yield encode({k: v for k, v in record.items() if k != field})
    for path, value in leaves(record):
        # No witness uses a boolean. In particular False must not pass for 0.
        yield encode(replace(record, path, False))
        if type(value) is str and value[:1] in "-0123456789":
            yield encode(replace(record, path, value + "/0"))


class Campaigns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with certify.CORPUS.open("rb") as stream:
            cls.rows = list(certify.read(stream))

    def test_corpus(self):
        self.assertEqual(set(r["kind"] for r in self.rows), set(certify.VERIFIERS))
        self.assertEqual(certify.CORPUS.read_bytes(), "".join(certify.generate()).encode("ascii"))

    def test_operator_mutations(self):
        # Replace one ordered input pair at a time inside the live implementation.
        # Verify the original tables so only the executable laws can kill a fault.
        tables = [r for r in self.rows if r["kind"] == "semiring"][:2]
        domain = [None if x is None else Fraction(x) for x in tables[0]["values"]]
        killed = 0
        for op, table in (("plus", tables[0]), ("plus", tables[1]), ("times", tables[0])):
            correct = getattr(semiring, op)
            for pair in product(domain, repeat=2):
                def faulty(a, b, **kw):
                    answer = correct(a, b, **kw)
                    targeted = op == "times" or kw["maximize"] == (table["order"] == "max")
                    if targeted and (a, b) == pair:
                        return 0 if answer is None else answer + 1
                    return answer

                with patch.object(semiring, op, faulty):
                    with self.assertRaisesRegex(ValueError, "semiring law failed",
                                                msg=(op, table["order"], pair)):
                        semiring.verify(table)
                killed += 1
        self.assertEqual(killed, 108)
        print(f"operator mutations killed={killed}/{killed}")

    def test_claim_mutations(self):
        counts = Counter()
        for i, r in enumerate(self.rows):
            for path, mutant in claims(r):
                with self.assertRaises(ValueError, msg=(i, path)):
                    certify.verify(mutant)
                counts[r["kind"]] += 1
        self.assertEqual(set(counts), set(certify.VERIFIERS))
        total = sum(counts.values())
        self.assertGreaterEqual(total, 100)
        print(f"claim mutations killed={total}/{total}",
              *(f"{k}={counts[k]}" for k in sorted(counts)))

    def test_corrupt_records(self):
        distinct = set()
        for r in self.rows:
            for payload in corruptions(r):
                if payload not in distinct:
                    with self.assertRaises(ValueError, msg=payload):
                        certify.decode(payload)
                    distinct.add(payload)
        total = len(distinct)
        self.assertGreaterEqual(total, 500)
        print(f"distinct corruptions rejected={total}/{total}")

    def test_parser(self):
        for value in (b"", b"\n", b"0", b"[]", b"[NaN]", b"Infinity", b"-0",
                      b"null", b"1.0", b"1e3", b'{"a":{"b":1,"b":2}}', b"1"*400,
                      b"["*2000 + b"]"*2000, b" "*(1 + certify.LINE_LIMIT)):
            with self.assertRaises(ValueError):
                list(certify.read(io.BytesIO(value)))
        with self.assertRaisesRegex(ValueError, "line 2"):
            list(certify.read(io.BytesIO(encode(self.rows[0]) + b"\nnull\n")))
        for bad in ("1e99999999", "-0", "1/1", "1/0", "000", "0.0", "+2", "１", " 2"):
            with self.assertRaises(ValueError):
                certify.verify(replace(self.rows[0], ("values", 1), bad))


if __name__ == "__main__":
    unittest.main()
