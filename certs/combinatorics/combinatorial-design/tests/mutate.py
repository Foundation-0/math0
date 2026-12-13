"""Run first-order source mutants against the unchanged domain tests."""

import ast
from importlib import import_module
from pathlib import Path
import sys
from types import ModuleType
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tests"))


# One replacement at a time. Keep arithmetic edits numeric, and leave
# construction routines, loop control and the tests themselves untouched.
TARGETS = {
    "matrices": {"bareiss", "gram", "check_matrix", "obstruction", "verify"},
    "designs": {"incidence", "_check_counts", "check_design", "_fisher", "_residue_witness", "_brc", "verify"},
    "graphs": {"_square_eigenvalue", "_spectral_data", "_check_adjacency",
               "check_srg", "check_isomorphism", "_local_cycles", "_pair_record", "verify"},
}
INVERSE = {
    ast.Eq: ast.NotEq, ast.NotEq: ast.Eq, ast.Lt: ast.GtE, ast.GtE: ast.Lt,
    ast.Gt: ast.LtE, ast.LtE: ast.Gt, ast.In: ast.NotIn, ast.NotIn: ast.In,
}
ARITHMETIC = {
    ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.Pow: ast.Mult,
    ast.Mod: ast.FloorDiv, ast.FloorDiv: ast.Mod,
}


def sites(tree, names):
    for function in tree.body:
        if not isinstance(function, ast.FunctionDef) or function.name not in names:
            continue
        for expr in ast.walk(function):
            if isinstance(expr, ast.Compare):
                for i, op in enumerate(expr.ops):
                    if type(op) in INVERSE:
                        yield expr, i, INVERSE[type(op)]
            if isinstance(expr, ast.BinOp) and type(expr.op) in ARITHMETIC:
                if not isinstance(expr.left, ast.List):
                    yield expr, None, ARITHMETIC[type(expr.op)]


def mutants(name, functions):
    path = ROOT / "src" / (name + ".py")
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node, i, replacement in sites(tree, functions):
        original = node.op if i is None else node.ops[i]
        if i is None:
            node.op = replacement()
        else:
            node.ops[i] = replacement()
        code = compile(tree, path.name, "exec")
        description = f"{path.name}:{node.lineno} {ast.unparse(node)}"
        if i is None:
            node.op = original
        else:
            node.ops[i] = original
        mutant = ModuleType(name)
        exec(code, vars(mutant))
        yield description, mutant


def passes(suite):
    tests = unittest.defaultTestLoader.loadTestsFromModule(suite)
    outcome = unittest.TestResult()
    outcome.failfast = True
    tests.run(outcome)
    return outcome.testsRun > 0 and outcome.wasSuccessful()


def main():
    counts = {}
    survived = []
    for name, functions in TARGETS.items():
        suite = import_module("test_" + name)
        if not passes(suite):
            raise RuntimeError(f"{name} baseline failed")
        counts[name] = 0
        for description, mutant in mutants(name, functions):
            counts[name] += 1
            with patch.object(suite, name, mutant):
                if passes(suite):
                    survived.append(description)
    total = sum(counts.values())
    print(f"source mutants killed {total-len(survived)}/{total} {counts}")
    if survived:
        raise SystemExit("surviving mutations\n" + "\n".join(survived))
    if total < 100:
        raise SystemExit("too few mutants")


if __name__ == "__main__":
    main()
