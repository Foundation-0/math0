"""Adversarial JSON Lines inputs for every certificate in the corpus."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import verify


FIELDS = {
    "optimal": "value", "infeasible": "contradiction", "unbounded": "slope",
    "drift": "bits", "forgery": "candidate", "path": "period", "tu": "bases",
}
EPS = Fraction(1, 2**80)


def _edit(record, *path, value=None):
    """Copy a record and perturb a single number, or replace the field explicitly."""
    changed = deepcopy(record)
    obj = changed
    for key in path[:-1]:
        obj = obj[key]
    key = path[-1]
    if value is None:
        old = obj[key]
        value = old + 1 if type(old) is int else str(Fraction(old) + EPS)
    obj[key] = value
    return changed


def _false_lp(r):
    kind = r["kind"]
    yield _edit(r, FIELDS[kind])
    if kind == "optimal":
        if not r["x"]:
            # No coordinates or rows to falsify on the empty LP.
            for value in ("-1", "1", "1/2", str(-EPS)):
                yield dict(r, value=value)
            return
        yield _edit(r, "x", 0, value="-1")
        yield _edit(r, "y", 0, value="-1")
        ax = sum(Fraction(a) * Fraction(x) for a, x in zip(r["A"][0], r["x"], strict=True))
        aty = sum(Fraction(row[0]) * Fraction(y) for row, y in zip(r["A"], r["y"], strict=True))
        yield _edit(r, "b", 0, value=str(ax - EPS))
        yield _edit(r, "c", 0, value=str(aty + EPS))
    elif kind == "infeasible":
        yield _edit(r, "y", 0, value="-1")
        yield dict(r, y=["0"] * len(r["y"]), contradiction="0")
        yield dict(r, b=["0"] * len(r["b"]), contradiction="0")
        if r["c"]:
            yield dict(r, A=[["-1", *row[1:]] for row in r["A"]])
        else:
            yield dict(r, b=["1"], contradiction="1")
    else:
        yield _edit(r, "x0", 0, value="-1")
        yield _edit(r, "d", 0, value="-1")
        yield dict(r, c=["0"] * len(r["c"]), slope="0")
        if r["A"]:
            # Keep x0 feasible and make the first constraint block the ray.
            tight = str(sum(map(Fraction, r["x0"])))
            yield dict(r, A=[["1"] * len(r["c"]), *r["A"][1:]], b=[tight, *r["b"][1:]])
        else:
            yield dict(r, d=["0"] * len(r["d"]), slope="0")


def _false_claims(r):
    kind = r["kind"]
    if kind == "drift":
        for key in ("determinant", "rounded_determinant", "exact_value"):
            yield _edit(r, "trial", key)
        for key in ("rounded_slack", "exact_slack"):
            yield _edit(r, "trial", key, 0)
    elif kind == "forgery":
        yield _edit(r, "candidate", "A", 0, 0)
        yield _edit(r, "candidate", "b", 0)
        yield _edit(r, "candidate", "y", 0)
        yield _edit(r, "candidate", FIELDS[r["candidate"]["kind"]])
        reason = "farkas-bound" if r["failure"] == "duality-gap" else "duality-gap"
        yield dict(r, failure=reason)
    elif kind == "path":
        yield _edit(r, "period")
        yield _edit(r, "states", 0, "enter")
        yield _edit(r, "states", 0, "step")
        yield _edit(r, "states", 0, "reduced", 0)
        yield _edit(r, "states", -1, "objective")
    elif kind == "tu":
        yield dict(r, tu=not r["tu"])
        yield _edit(r, "minors", -1, 0)
        yield _edit(r, "vertices", 0, 0)
        yield _edit(r, "dual", 0)
        yield _edit(r, "integer_optimum")
    else:
        yield from _false_lp(r)


def _corruptions(record):
    line = verify.encode(record)
    field = FIELDS[record["kind"]]
    yield "syntax", line[:-1]
    yield "syntax", line + line
    # Duplicate an identical key so last-key-wins parsers would accept the record.
    yield "duplicate", '{"name":' + verify.encode(record["name"]) + ',' + line[1:]
    yield "schema", verify.encode(dict(record, extra="0"))
    yield "schema", verify.encode({k: v for k, v in record.items() if k != field})
    yield "type", verify.encode(_edit(record, field, value=False))
    for changed in _false_claims(record):
        yield "semantic", verify.encode(changed)


class CorruptRecords(unittest.TestCase):
    def test_rejection(self):
        records = verify.corpus()
        self.assertEqual(len(records), 65)
        self.assertEqual({r["kind"] for r in records}, set(FIELDS))
        seen = set()
        for record in records:
            original = verify.encode(record)
            self.assertNotIn(original, seen)
            self.assertEqual(verify.decode(original), record)
            seen.add(original)

        counts = Counter()
        for record in records:
            for index, (category, line) in enumerate(_corruptions(record)):
                with self.subTest(name=record["name"], category=category, index=index):
                    self.assertNotIn(line, seen)
                    seen.add(line)
                    with self.assertRaises(ValueError):
                        verify.decode(line)
                    counts[category] += 1
        self.assertEqual(counts, {
            "syntax": 130, "duplicate": 65, "schema": 130, "type": 65, "semantic": 325,
        })
        self.assertEqual(counts.total(), 715)


if __name__ == "__main__":
    unittest.main()
