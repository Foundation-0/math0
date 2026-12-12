"""Protocol acceptance, truncation, normalization and round trips."""

from fractions import Fraction as Q
from pathlib import Path
import ast
import unittest

from positivity.corpus import corpus, gram_record, lift_record, preordering_record, separator_record
from positivity.wire import MAX_LINE, verify_line
from tests.vectors import boundaries, overflows

ROOT = Path(__file__).resolve().parents[1]


class Interchange(unittest.TestCase):
    def test_domains(self):
        for line, expected in boundaries():
            with self.subTest(line=line[:60]):
                self.assertEqual(verify_line(line), expected)
        self.assertEqual(verify_line(1), "INVALID")
        self.assertEqual(verify_line(" " * MAX_LINE + "D 1 1 1"), "INVALID")
        self.assertEqual([verify_line(s) for s in overflows()],
                         ["PASS", "FAIL", "PASS", "FAIL", "FAIL",
                          "FAIL", "FAIL", "PASS", "FAIL", "PASS"])

    def test_rational_round_trips(self):
        examples = [
            gram_record(1, {(2,): Q(3, 5)}, [(1,)], [[Q(3, 5)]]),
            lift_record(1, {(2,): Q(2, 27)}, 0, [(Q(2, 3), {(1,): Q(1, 3)})]),
            preordering_record(1, {(3,): Q(2, 81)}, [{(1,): Q(1, 3)}],
                               [(Q(2, 3), 1, {(1,): Q(1, 3)})]),
            separator_record(1, 1, {(0,): Q(-1, 3)}, {(0,): Q(1, 7)}),
        ]
        for line in examples:
            self.assertEqual(verify_line(line), "PASS")

    def test_population(self):
        rows = corpus()
        self.assertEqual(len(rows), 34)
        self.assertEqual(sum(row.expected == "PASS" for row in rows), 22)
        self.assertEqual(len({x.line for x in rows}), len(rows))
        for row in rows:
            with self.subTest(name=row.name):
                self.assertEqual(verify_line(row.line.rsplit(" ", 1)[0]), "INVALID")
                self.assertEqual(verify_line(row.line + " 0"), "INVALID")

    def test_exact_source(self):
        for folder in (ROOT / "tests", ROOT / "positivity", ROOT):
            for path in folder.glob("*.py"):
                for node in ast.walk(ast.parse(path.read_bytes())):
                    self.assertNotIsInstance(node, ast.Assert, path)
                    if isinstance(node, ast.Constant):
                        self.assertNotIsInstance(node.value, (float, complex), path)
