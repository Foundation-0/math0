#!/usr/bin/env python3
"""Run exact tests and emit deterministic JSON to standard output."""
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location('certifier', Path(__file__).with_name('certify_budnitz_inertia.py'))
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

class ExactTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = c.run()

    def test_cases_and_published_inertias(self):
        rows = self.result['results']
        self.assertEqual(len(rows), 28)
        k6 = {r['case']: tuple(r['graph_inertia']) for r in rows if r['k'] == 6}
        for case, expected in [('full_empty', (16,0,5)), ('full_one', (16,0,5)), ('full_two', (15,1,5)), ('omit_one_empty', (15,0,5)), ('omit_one_one', (15,0,5))]:
            self.assertEqual(k6[case], expected)

    def test_boundary_and_witnesses(self):
        rows = self.result['results']
        for k, expected in [(5, {'full_one', 'omit_one_empty'}), (6, {'full_two', 'omit_one_empty', 'omit_one_one'}), (7, {'full_two', 'omit_one_empty', 'omit_one_one'}), (8, {'full_two', 'omit_one_empty', 'omit_one_one'})]:
            self.assertEqual({r['case'] for r in rows if r['k'] == k and r['equality']}, expected)
            row = next(r for r in rows if r['k'] == k and r['case'] == 'degree2_path')
            self.assertLess(F(row['negative_witness']['quadratic_value']), 0)

    def test_hyperbolic_and_singular(self):
        self.assertEqual(c.inertia([[0, 2], [2, 0]]), (1, 0, 1))
        self.assertEqual(c.inertia([[0, 0], [0, 0]]), (0, 2, 0))
        self.assertEqual(c.inertia([[1, -1], [-1, 1]]), (1, 1, 0))

    def test_corruptions(self):
        matrix = [[F(0), F(2)], [F(2), F(0)]]
        _, (order, lower, diagonal) = c.factor(matrix)
        changed = [row[:] for row in matrix]
        changed[0][1] += 1
        with self.assertRaises(ValueError):
            c.verify_ldl(changed, order, lower, diagonal)
        diagonal[0][1] += 1
        with self.assertRaises(ValueError):
            c.verify_ldl(matrix, order, lower, diagonal)
        with self.assertRaises(ValueError):
            c.factor([[1, 2], [0, 1]])
        with self.assertRaises(ValueError):
            c.check(5, None, [((1, 2), (1, 3))], 'illegal')

if __name__ == '__main__':
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(unittest.defaultTestLoader.loadTestsFromTestCase(ExactTests))
    if not result.wasSuccessful():
        raise SystemExit(1)
    print(json.dumps(ExactTests.result, indent=2, sort_keys=True))
