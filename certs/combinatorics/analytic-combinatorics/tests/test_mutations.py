"""Change live arithmetic in isolated module copies and exercise the identities."""

import ast
import inspect
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import partitions
import sequences

# Each target is a unique expression inside a named function. Keep all loops
# active but shrink the tables so testing a single change at a time is cheap.
SUITES = (
    (partitions, dict(LIMIT=40, PRODUCT_LIMIT=30, GLAISHER_LIMIT=30,
                      PROGRESSIONS=((5, 4, 7), (7, 5, 5), (11, 6, 3))), {
        "partitions": ["counts[n - part]"],
        "euler_product": ["coeffs[n - part]"],
        "pentagonal": ["-1 if k % 2 else 1"],
        "multiply": ["x * b[j]"],
        "odd_distinct": ["odd[n - k]", "distinct[n - k]"],
        "jacobi_product": ["power + shift", "sign * value"],
        "progression_records": ["quotient * modulus"],
        "product_records": ["(-1)**m", "2*m + 1"],
    }),
    (sequences, dict(PATH_LIMIT=8, HANKEL_LIMIT=4, TRIANGLE_LIMIT=7), {
        "catalan": ["comb(2 * n, n)"],
        "bareiss": ["pivot * a[i][j]", "a[i][k] * a[k][j]"],
        "_product": ["a[j] * b[n - j]"],
        "check_lagrange": ["Fraction(power, 2 * n + power)", "comb(2 * n + power, n)"],
        "_narayana_next": ["left * right"],
        "_path_records": [
            "comb(n, 2 * k) * c[k]", "term << (n - 2 * k)", "motzkin[-1]",
            "schroeder[-1]", "comb(n, k) * comb(n, k - 1)", "v << k",
        ],
        "stirling_tables": ["(n - 1) * a[k]", "k * b[k]"],
        "check_inverse": ["row[j] * right[j][k]"],
        "_bell_records": [
            "Fraction((-1) ** j, factorial(j))", "row[k] * comb(m, k) * factorial(k)",
            "Fraction(m**n, factorial(m))", "comb(n - 1, j) * second[j][k]",
            "comb(n - 1, j) * v",
        ],
        "_triangle_records": [
            "(n + k - 1) * prev[k]", "comb(n - 1, k - 1)", "(-1) ** n * v",
            "(n - 1) * (derangements[-1] + derangements[-2])",
            "Fraction((-1) ** n, factorial(n))", "comb(n, j) * derangements[j]",
        ],
        "_strip": ["d * profiles[n - j][mask]", "numerator[n] if n < len(numerator) else 0"],
    }),
)


def mutate(tree, function, expression, fault):
    definition = next(node for node in tree.body
                      if isinstance(node, ast.FunctionDef) and node.name == function)
    wanted = ast.dump(ast.parse(expression, mode="eval").body)
    target, = (node for node in ast.walk(definition)
               if isinstance(node, ast.expr) and ast.dump(node) == wanted)

    class Rewrite(ast.NodeTransformer):
        def visit(self, node):
            if node is not target:
                return super().visit(node)
            if fault == "negate":
                return ast.UnaryOp(ast.USub(), node)
            operator = ast.Add() if fault == "increment" else ast.Sub()
            return ast.BinOp(node, operator, ast.Constant(1))

    Rewrite().visit(definition)
    ast.fix_missing_locations(tree)


def isolated_records(tree, bounds):
    # Only the two local library sources above are compiled. No candidate
    # certificate or external input is interpolated into executable code.
    namespace = {}
    exec(compile(tree, "<arithmetic test>", "exec"), namespace)
    namespace.update(bounds)
    return namespace["records"]()


class ArithmeticMutations(unittest.TestCase):
    def test_mutated_formulas(self):
        killed = 0
        for module, bounds, sites in SUITES:
            source = inspect.getsource(module)
            self.assertTrue(list(isolated_records(ast.parse(source), bounds)))
            for function, targets in sites.items():
                for expression in targets:
                    for fault in ("negate", "increment", "decrement"):
                        with self.subTest(site=(function, expression), fault=fault):
                            tree = ast.parse(source)
                            mutate(tree, function, expression, fault)
                            records = isolated_records(tree, bounds)
                            with self.assertRaises((ValueError, ArithmeticError)) as error:
                                list(records)
                            # Syntax, indexing, type and division-by-zero errors
                            # do not count as detections by the identities.
                            self.assertIn(type(error.exception), (ValueError, ArithmeticError))
                            killed += 1
        self.assertEqual(killed, 120)
        print(f"Arithmetic mutations killed {killed}/120")


if __name__ == "__main__":
    unittest.main()
