"""First-order mutations of executable Python, separate from record damage.

Each source fragment must occur exactly once within its function. Compile one
replacement in memory, run it on a fixed witness, then restore the original.
Compilation failures, unexpected exceptions and missing sites fail the tests.
"""

from copy import deepcopy
import inspect
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import contrasts as c, integral as z, geometry as g, persistence as p, stability as s
from verify import Catalog, DEFAULT, read


def mutant(function, old, new):
    original = inspect.getsource(function)
    if original.count(old) != 1 or old == new:
        raise RuntimeError(f"ambiguous or missing mutation site in {function.__name__} ({old})")
    namespace = {}
    exec(compile(original.replace(old, new), "<mutation>", "exec"), function.__globals__, namespace)
    return patch.object(inspect.getmodule(function), function.__name__, namespace[function.__name__])


# Each tuple gives a witness, a function, the target expression and its replacements.
PRODUCERS = [
    ("integral.mixed", z.certify, "n - r[k] - r[k + 1]", "n - r[k]", "n - r[k + 1]",
     "n + r[k] - r[k + 1]", "n - r[k] + r[k + 1]"),
    ("integral.mixed", z.certify, "if x > 1", "if x > 2", "if x == 1"),
    ("integral.mixed", z.certify, "x % 2 == 0", "x % 2 == 1", "x % 3 == 0"),
    ("integral.mixed", z.certify, "(x // 2) * row[i]", "x * row[i]", "(x // 2) + row[i]",
     "(x // 2) * row[i-1]", "-(x // 2) * row[i]"),
    ("integral.mixed", z.certify, 'row[i] for row in f["V"]', 'row[i-1] for row in f["V"]',
     'row[i] for row in f["Vinv"]'),
    ("integral.mixed", z.certify, "b + t", "b - t", "b", "t"),
    ("integral.mixed", z.certify, "a + b", "a", "a - b", "b"),
    ("integral.rp2", z.certify, "[0] + tor", "tor + [0]", "[1] + tor"),
    ("integral.sphere", z.certify, "if x > 1", "if x >= 1"),
    ("integral.mixed", z.smith, "diag.append(a[k][k])", "diag.append(-a[k][k])",
     "diag.append(abs(a[k][k]) + 1)"),
    ("integral.mixed", z.smith, "_transpose(left.dual)", "left.dual", "left.transform"),
    ("integral.mixed", z.smith, "_transpose(right.transform)", "right.transform", "right.dual"),
    ("geometry.torus", g._cup, "u - v == 2", "u - v == 1", "u - v >= 1"),
    ("geometry.torus", g._cup, "v - u == 2", "v - u == 1", "v - u >= 1"),
    ("geometry.torus", g._cup, "seam(u % 3, v % 3)", "seam(v % 3, u % 3)", "seam(u // 3, v // 3)"),
    ("geometry.torus", g._cup, "seam(u // 3, v // 3)", "seam(v // 3, u // 3)", "seam(u % 3, v % 3)"),
    ("geometry.torus", g._cup, "_sign(t)", "-_sign(t)", "1"),
    ("geometry.wedge", g._cup, "(-1) ** (6 - sum(t))", "1", "2 * (-1) ** (6 - sum(t))"),
    ("geometry.wedge", g._cup, "int(e == marked)", "int(e != marked)", "-int(e == marked)"),
    ("geometry.torus", g._cup, "row[edges.index((u, w))] = -1",
     "row[edges.index((u, w))] = 1", "row[edges.index((u, w))] = 0"),
    ("geometry.torus", g.cup_product, "front[u] * back[v]",
     "front[u] + back[v]", "front[u] - back[v]", "front[v] * back[u]", "front[u] * back[u]"),
    ("geometry.torus", g._cup, "c % 2", "c", "c % 3", "(c + 1) % 2"),
    ("geometry.retraction", g._retraction, "[1].index((1, 3))", "[1].index((0, 3))",
     "[1].index((0, 1))"),
    ("geometry.retraction", g._retraction, "[0].index((3,))", "[0].index((0,))", "[0].index((1,))"),
    ("persistence.rational.Q", p.certify, "_add(basis[j], basis[k], scale, field)",
     "_add(basis[j], basis[k], -scale, field)", "_add(basis[j], basis[k], 1, field)", "pass"),
    ("persistence.rips.F2", p.certify, "max(column, default=-1)", "min(column, default=-1)",
     "max(column, default=0)"),
    ("persistence.rips.Q", p._intervals, "deaths.get(i)", "deaths.get(i + 1)", "None"),
    ("persistence.rips.Q", p._intervals, "pivot < 0", "pivot > 0", "pivot >= 0"),
    ("persistence.cubical.F2", p._intervals, "cells[i].degree", "cells[i].degree + 1", "0"),
    ("persistence.cubical.F2", p._intervals, "str(cells[j].time)", "str(cells[i].time)", "None"),
    ("contrast.80", c.observe, "a * d - b * c", "a * d + b * c", "a * d", "int(x * w - y * z)"),
    ("contrast.55", c.observe, "w - z", "d - c", "w + z"),
    ("contrast.55", c.observe, "y - (w / z) * x", "y + (w / z) * x", "y - (w / z)"),
    ("contrast.120", c.observe, "b - Fraction(d, c) * a", "b - Fraction(c, d) * a",
     "b - (d / c) * a", "b + Fraction(d, c) * a"),
]


# These faults make a checker reject a mathematically valid witness.
CHECKERS = [
    ("integral.mixed", z._multiply, "x * y", "x + y", "x - y", "-x * y"),
    ("integral.mixed", z._apply, "x * y", "x + y", "x - y", "x"),
    ("integral.mixed", z.verify_smith, "y % x == 0", "x % y == 0", "y % x != 0"),
    ("integral.mixed", z._verify_lifts, "2 * x", "x", "3 * x"),
    ("integral.mixed", z._verify_lifts, "factors[i] // 2", "factors[i]", "factors[i] % 2"),
    ("integral.rp2", z.verify, "b + t + previous_tor", "b + t", "b + previous_tor", "b - t + previous_tor"),
    ("integral.torus", z._euler, "sum(dimensions[::2]) - sum(dimensions[1::2])",
     "sum(dimensions)", "sum(dimensions[::2])", "sum(dimensions[1::2])"),
    ("geometry.retraction", g.verify_homotopy, "lhs += sd[i][j]", "lhs -= sd[i][j]", "pass"),
    ("geometry.retraction", g.verify_homotopy, "f[k][i][j] - g[k][i][j]",
     "f[k][i][j] + g[k][i][j]", "g[k][i][j] - f[k][i][j]"),
    ("geometry.torus", g._verify_cup, "z[k] * front * back", "front * back",
     "-z[k] * front * back", "z[k] * front + back"),
    ("geometry.torus", g._verify_cup, "z[k] & front & back & 1",
     "z[k] | front | back | 1", "front & 1", "front ^ back"),
    ("persistence.rational.Q", p._product, "matrix[k], value", "matrix[k], -value",
     "matrix[k], 1", "matrix[k], abs(value) * 2"),
    ("persistence.rips.F2", p.verify, "max(reduced[j], default=-1)", "min(reduced[j], default=-1)",
     "max(reduced[j], default=0)"),
    ("stability.cubical.Q", s.verify, "cost < d", "cost <= d", "cost > d"),
    ("stability.rips.F2", s._sup, "abs(c.time - times[c.name])", "abs(c.time + times[c.name])",
     "abs(c.time - times[c.name]) / 2"),
]


# One guard at a time is weakened. The associated forgery must then pass.
WEAKENINGS = [
    ("integral.rp2", z.verify, 'b == cert["betti"][k]', 'b <= cert["betti"][k]', ("betti",), [2, 1, 0]),
    ("integral.mixed", z.verify, 'cert["torsion"][k] == torsion', 'len(cert["torsion"][k]) == len(torsion)',
     ("torsion", 1, 1), 6),
    ("integral.klein", z.verify, 'uct["tensor"][k] == b + t', 'uct["tensor"][k] >= 0',
     ("uct", "tensor", 1), 1),
    ("integral.klein", z.verify, 'uct["tor"][k] == t', 'uct["tor"][k] >= 0', ("uct", "tor", 1), 0),
    ("integral.rp2", z.verify, 'uct["mod2"][k] == b', 'b', ("uct", "mod2", 2), 0),
    ("integral.rp2", z.verify, 'cert["euler"] == _euler(ranks)', '_euler(ranks)', ("euler",), 3),
    ("integral.rp2", z.verify_smith, "_multiply(u, inverse, size) == _identity(size)",
     "len(u) == size", ("smith", 1, "Uinv", 0, 0), 2),
    ("integral.dunce", z.verify_smith, "reduced == target", "len(reduced) == len(target)",
     ("smith", 1),
     {"U": [[-1]], "Uinv": [[-1]], "V": [[1]], "Vinv": [[1]], "diag": [1]}),
    ("geometry.retraction", g.verify_homotopy, "lhs == f[k][i][j] - g[k][i][j]",
     "True", ("homotopy", 1, 0, 4), 0),
    ("geometry.torus", g._verify_cup, "products[i][j][k] == front * back", "True",
     ("products", 0, 1, 0), 7),
    ("geometry.torus", g._verify_cup, 'cert["cup_f2"][i][j] == parity', "True",
     ("cup_f2", 0, 1), 0),
    ("persistence.rational.Q", p.verify, "v.get(j) != 1", "j not in v", ("V", 0, 0, 1), "2"),
    ("persistence.rational.Q", p.verify, "_product(matrix, v, field) != reduced[j]",
     "False", ("R", 4, 0, 1), "1"),
    ("persistence.rips.F2", p.verify, "bar != ref", "len(bar) != len(ref)", ("bars", 0, 3), "9"),
    ("stability.rips.F2", s.verify, "len(neighbors) >= len(hall)", "len(neighbors) > len(hall)",
     ("hall",), []),
    ("stability.cubical.Q", s.verify, 'cert["distance"] != str(d)', 'False', ("distance",), "0"),
]


def variants(entries):
    for key, function, old, *replacements in entries:
        for new in replacements:
            yield key, function, old, new


class MutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = Catalog()
        cls.rows = read(DEFAULT)
        cls.catalog.check(cls.rows, use_native=False)

    def check(self, key, row):
        self.catalog.check_one(key, row, self.rows)

    def test_producers(self):
        for key, function, old, new in variants(PRODUCERS):
            with self.subTest(key=key, function=function.__name__, replacement=new):
                args = self.catalog._arguments(key, self.rows)
                row = dict(self.rows[key])
                with mutant(function, old, new):
                    if key.startswith("geometry"):
                        proof = g.examples()[args[0]]
                    elif key.startswith("contrast"):
                        proof = c.observe(args[0])
                    else:
                        module = z if key.startswith("integral") else p
                        proof = module.certify(*args)
                row["proof"] = proof
                with self.assertRaises(ValueError):
                    self.check(key, row)

    def test_checkers(self):
        for key, function, old, new in variants(CHECKERS):
            with self.subTest(key=key, function=function.__name__, replacement=new):
                with mutant(function, old, new), self.assertRaises(ValueError):
                    self.check(key, self.rows[key])

    def test_weakenings(self):
        for key, function, old, new, path, invalid in WEAKENINGS:
            with self.subTest(key=key, path=path):
                row = deepcopy(self.rows[key])
                value = row["proof"]
                for k in path[:-1]:
                    value = value[k]
                value[path[-1]] = invalid
                with self.assertRaises(ValueError):
                    self.check(key, row)
                with mutant(function, old, new):
                    self.check(key, row)

    def test_unique_count(self):
        edits = list(variants(PRODUCERS + CHECKERS)) + [entry[:4] for entry in WEAKENINGS]
        self.assertEqual(len(edits), len({x[1:] for x in edits}))
        self.assertEqual(len(edits), 132)


if __name__ == "__main__":
    unittest.main()
