"""Single-site source mutants in arithmetic used by the certificate checks."""

import ast
from collections import Counter
import inspect
from pathlib import Path
import sys
from types import FunctionType

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import certificates
import cyclotomic
import forms
import pell

# These functions contain integer arithmetic only at the selected sites.
TARGETS = (forms.transform, forms._image, forms._check_product,
           pell.norm, pell._check_solutions, cyclotomic._verify_kummer)
SUBSTITUTIONS = {ast.Add: (ast.Sub,), ast.Sub: (ast.Add,),
                 ast.Mult: (ast.Add, ast.Sub)}


def mutants(func):
    """Compile each replacement in memory, leaving the imported module intact."""
    source = inspect.getsource(func)
    tree = ast.parse(source)
    for node in ast.walk(tree):
        if not isinstance(node, ast.BinOp):
            continue
        original = node.op
        for op in SUBSTITUTIONS.get(type(original), ()):
            node.op = op()
            code = compile(tree, func.__name__, "exec")
            body = next(c for c in code.co_consts if inspect.iscode(c))
            yield (node.lineno, node.col_offset, ast.unparse(node)), FunctionType(
                body, func.__globals__)
        node.op = original


def cases(func, records):
    if func in (forms.transform, forms._image):
        yield ([3, -1, 5], [2, 5, 3, 8]), [51, 269, 355]
        yield ([3, -1, 5], [5, -3, -3, 2]), [135, -169, 53]
    for r in reversed(records):
        if func is forms._check_product and r["kind"] == "class_group":
            for i, f in enumerate(r["forms"]):
                for j, g in enumerate(r["forms"]):
                    result = r["forms"][r["table"][i][j]]
                    yield (f, g, result, r["witnesses"][i][j], r["d"]), None
        if func is pell.norm and r["kind"] == "pell":
            yield (r["d"], *r["positive"]), 1
        if func is pell._check_solutions and r["kind"] == "pell":
            yield (r["d"], r["a0"], r["period"], r["convergents"],
                   r["positive"], r["negative"]), None
        if func is cyclotomic._verify_kummer and r["kind"] == "kummer":
            yield (r["n"], r["residues"], r["obstructions"], r["status"]), None


def detected(candidate, tests):
    for args, expected in tests:
        try:
            if candidate(*args) != expected:
                return True
        except ValueError:
            return True
    return False


def main():
    records = certificates.load()
    killed = Counter()
    for func in TARGETS:
        tests = list(cases(func, records))
        if not tests or detected(func, tests):
            raise RuntimeError(f"invalid baseline for {func.__name__}")
        for location, candidate in mutants(func):
            if not detected(candidate, tests):
                raise RuntimeError(f"surviving mutant {func.__name__} {location}")
            killed[func.__name__] += 1
    total = sum(killed.values())
    if total < 100:
        raise RuntimeError("too few mutations")
    print(f"Killed {total}/{total} source mutants", dict(killed))


if __name__ == "__main__":
    main()
