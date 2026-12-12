"""Execute targeted, single-site source mutants against the published records."""

import ast
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import certify
import rk
import obstructions


def input_mutants(tree):
    """Change each scalar of A, b, c, order and Padé degree separately."""
    for call in ast.walk(tree):
        if not isinstance(call, ast.Call) or not isinstance(call.func, ast.Name):
            continue
        if call.func.id != "tableau":
            continue
        name, order, degrees, rows, weights, nodes = call.args
        for site in [order, *degrees.elts]:
            site.value += 1
            yield "degrees", name.value, tree
            site.value -= 1
        for vector in [*rows.elts, weights, nodes]:
            old = vector.value
            for index in range(len(old.split())):
                parts = old.split()
                parts[index] = str(F(parts[index]) + F(1, 7))
                vector.value = " ".join(parts)
                yield "entries", name.value, tree
                vector.value = old


# Each replacement changes one mathematical operation, sign or bound.
FAULTS = {
    rk: (
        ("u * v for u", "u + v for u"),
        ("x**2 for x in c", "x**3 for x in c"),
        ("x**3 for x in c", "x**2 for x in c"),
        ("dot(b, ac)", "dot(b, c)"),
        ("dot(row, c2)", "dot(row, c)"),
        ("dot(row, ac)", "dot(row, c)"),
        ("(-1)**count", "1**count"),
        ("weights[j] - a[i][j]", "weights[j] + a[i][j]"),
        ("+ linear * term", "- linear * term"),
        ("coefficients(n, -1)", "coefficients(n, 1)"),
        ("comb(m + n, k)", "comb(m + n + 1, k)"),
        ("factorial(k - i)", "factorial(k + i)"),
        ("- (p[k] if k", "+ (p[k] if k"),
        ("(-1)**(k + i)", "(-1)**k"),
        ("norm(q, k) - norm", "norm(q, k) + norm"),
        ("2*j + 1 - i", "2*j + 1 + i"),
        ("- b[i]*b[j]", "+ b[i]*b[j]"),
        ("r / pivot", "r * pivot"),
        ("len(p) < len(q)", "len(p) <= len(q)"),
        ("p[-1] / q[-1]", "p[-1] * q[-1]"),
        ("a_stable and limit == 0", "a_stable or limit == 0"),
    ),
    obstructions: (
        ("(-1)**m * comb", "1**m * comb"),
        ("m * k**(m - 1)", "m * k**m"),
        ("F(1, 3)]", "F(1, 2)]"),
        ("[c, b, a, -a]", "[c, b, a, a]"),
        ("x * u - y * v", "x * u + y * v"),
        ("F(-205, 162)", "F(205, 162)"),
        ("76805, 10**6", "76806, 10**6"),
        ("center[1] - radius),", "center[1] + radius),"),
        ("2**j * comb", "3**j * comb"),
        ("exponent - 23", "exponent - 24"),
        ("fast = 10**8", "fast = 10**7"),
        ("r(d - r(multiplier", "r(d + r(multiplier"),
        ("r(-b - r(multiplier", "r(-b + r(multiplier"),
    ),
}


def mutants(module):
    source = Path(module.__file__).read_text(encoding="utf-8")
    if module is rk:
        yield from input_mutants(ast.parse(source))
    for before, after in FAULTS[module]:
        if source.count(before) != 1:
            raise RuntimeError(f"ambiguous mutation site {before}")
        yield "formulas", before, ast.parse(source.replace(before, after))


class MutationTests(unittest.TestCase):
    def test_source_mutants(self):
        published = certify.DEFAULT.read_bytes().splitlines(keepends=True)
        total = Counter()
        killed = Counter()
        for module in FAULTS:
            baseline = list(map(certify.encode, module.records()))
            for line in baseline:
                self.assertIn(line, published)
            for group, site, tree in mutants(module):
                # Compile only the project's trusted source. A compilation or
                # import error fails the test and never counts as a kill.
                namespace = {"__name__": module.__name__}
                exec(compile(tree, module.__file__, "exec"), namespace)
                total[group] += 1
                try:
                    rows = namespace["records"]()
                except (ValueError, ArithmeticError):
                    killed["rejected"] += 1
                else:
                    self.assertNotEqual(list(map(certify.encode, rows)), baseline, site)
                    killed["disagreed"] += 1
        self.assertGreaterEqual(sum(total.values()), 100)
        self.assertEqual(sum(total.values()), sum(killed.values()))
        print(f"Mutations killed {sum(killed.values())}/{sum(total.values())}",
              dict(total), dict(killed))


if __name__ == "__main__":
    unittest.main()
