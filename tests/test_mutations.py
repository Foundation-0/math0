"""Source-level fault injection against fixed, independently checked proof rows."""

import ast
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import certify
import interval
import torus

# Change one arithmetic operation at a time. Restrict this to finite formulas
# and bounded loops. Never edit a loop's progress variable or a record fixture.
TARGETS = {
    interval: {
        "logistic", "tent", "doubling", "_verify_logistic", "_check_cycle_identity",
        "_sub", "_scale", "_verify_critical",
        "_verify_chebyshev", "_verify_fold",
    },
    torus: {"_mul", "_verify_area", "_verify_split"},
}
REPLACE = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Sub, ast.Pow: ast.Mult}

# Removing one necessary condition must expose the associated forgery.
BYPASSES = {
    interval: {
        "wrong folded shift": ("fold", 1, -4, -2),
        "unreduced fraction": ("doubling", 2, 14, 3, 8),
        "false fixed point multiplier": ("logistic", 2, 1, 1, 1, 1, 2, 1, 1),
        "false two-cycle multiplier": ("logistic", 7, 2, 2, 3, 6, 7, 5, 4),
        "false primitive two-cycle": ("logistic", 7, 2, 3, 3, 6, 7, -5, 4),
        "bracket too wide or too narrow": ("threshold", 1, 999998, 1000002, 1000000),
        "return at a proper divisor": ("doubling", 1, 7, 6, 64),
        "wrong signed multiplier": ("tent", 2, 9, 3, 8),
        "false tent critical orbit": ("critical", 1, 2, 0, 1, 0, 1),
        "Chebyshev and logistic coefficients disagree": ("chebyshev", 2, 1, -8, 7),
    },
    torus: {
        "invalid integer inverse": ("area", 2, 1, 1, 1, 1, -1, -1, 3),
        "nonminimal order": ("cat", 8, 12, 24),
        "failed grid recurrence": ("cat", 8, 1, 2),
        "wrong partition or strip counts": ("baker", 2, 8, 5, 3),
        "no collision with zero": ("collision", 2, 0, 0, 1, 6, 2, 0),
        "expected a distinct grid point": ("collision", 2, 0, 0, 1, 6, 0, 0),
    },
}


def compile_verifier(tree, filename):
    # Only the local source module is compiled. Input records are always data.
    namespace = {}
    exec(compile(tree, filename, "exec"), namespace)
    return namespace["verify"]


def mutants(module):
    source = Path(module.__file__)
    tree = ast.parse(source.read_text(encoding="utf-8"))
    for function in tree.body:
        if not isinstance(function, ast.FunctionDef):
            continue
        for node in ast.walk(function):
            if not isinstance(node, (ast.BinOp, ast.Call)):
                continue
            location = (source.name, function.name, node.lineno, node.col_offset)
            if (function.name in TARGETS[module] and isinstance(node, ast.BinOp)
                    and type(node.op) in REPLACE):
                old = node.op
                node.op = REPLACE[type(old)]()
                yield (*location, type(old).__name__), compile_verifier(tree, source.name), None
                node.op = old
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == "_require" and len(node.args) == 2):
                reason = node.args[1].value
                if reason in BYPASSES[module]:
                    old = node.args[0]
                    node.args[0] = ast.copy_location(ast.Constant(True), old)
                    yield (*location, reason), compile_verifier(tree, source.name), BYPASSES[module][reason]
                    node.args[0] = old


class MutationTests(unittest.TestCase):
    def test_source_mutants(self):
        rows = [certify.decode(line) for line in certify.DEFAULT.read_bytes().splitlines(True)]
        killed = total = disabled = 0
        for module in TARGETS:
            valid = [row for row in rows if row[0] in module.KINDS]
            for row in valid:
                module.verify(row)
            for location, verify, forgery in mutants(module):
                total += 1
                with self.subTest(at=location):
                    if forgery:
                        disabled += 1
                        with self.assertRaises(ValueError):
                            module.verify(forgery)
                        self.assertIsNone(verify(forgery))
                    else:
                        with self.assertRaises(ValueError):
                            for row in valid:
                                verify(row)
                    killed += 1
        print(f"source mutants killed {killed}/{total} ({disabled} disabled checks)")
        self.assertEqual(disabled, sum(map(len, BYPASSES.values())))
        self.assertEqual(total, 111)
        self.assertEqual(killed, total)


if __name__ == "__main__":
    unittest.main()
