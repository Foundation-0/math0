"""Run single-operator mutations in memory against fixed certificate answers."""

import ast
from collections import Counter
from itertools import product
from pathlib import Path
import sys
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from delaunay_cert import drift, lawson, mesh, planar, predicates
from delaunay_cert.records import PREDICATES, encode, load, number, sites


# Only arithmetic and decision operators in the listed scientific routines
# are targets. Leave array indexing and list operations alone.
ARITHMETIC = {ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add,
              ast.FloorDiv: ast.Mult, ast.Pow: ast.Mult, ast.USub: ast.UAdd}
DECISIONS = {ast.Lt: ast.GtE, ast.GtE: ast.Lt, ast.Gt: ast.LtE, ast.LtE: ast.Gt,
             ast.Eq: ast.NotEq, ast.NotEq: ast.Eq}
TARGETS = {
    predicates: {"_det", "_bareiss"},
    planar: {"area2", "on_segment", "intersects", "verify_hull",
             "_integer_union", "_scan", "_scan_rows", "pick"},
    mesh: {"_distance2", "circumcenter", "certify"},
    lawson: {"_flip", "_seed"},
    drift: {"_delta", "_cross", "_incircle", "_walk"},
}


def operators(fn):
    for node in ast.walk(fn):
        if isinstance(node, (ast.BinOp, ast.AugAssign, ast.UnaryOp)):
            old = type(node.op)
            if fn.name in {"verify_hull", "_walk"} or ast.unparse(node) == "border + spans":
                continue
            if old not in ARITHMETIC:
                continue
            if fn.name == "_bareiss" and old in (ast.Sub, ast.Add, ast.USub):
                if old == ast.Add or (old == ast.Sub and isinstance(node.right, ast.Constant)):
                    continue
                if old == ast.USub and isinstance(node.operand, ast.Constant):
                    continue
            yield node, None, ARITHMETIC[old]
        if isinstance(node, ast.Compare):
            for index, op in enumerate(node.ops):
                if type(op) not in DECISIONS:
                    continue
                # Invert segment and half-plane decisions, strict legality
                # and equal-radius tests. Do not change input shape tests.
                if fn.name in {"on_segment", "intersects", "_flip", "_seed", "_walk"}:
                    yield node, index, DECISIONS[type(op)]
                elif fn.name == "verify_hull" and "orient2d" in ast.unparse(node):
                    yield node, index, DECISIONS[type(op)]
                elif fn.name == "certify" and "len(" not in ast.unparse(node):
                    yield node, index, DECISIONS[type(op)]


def mutants(module):
    path = Path(module.__file__)
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or fn.name not in TARGETS[module]:
            continue
        for node, index, replacement in operators(fn):
            if index is None:
                old, node.op = node.op, replacement()
            else:
                old, node.ops[index] = node.ops[index], replacement()
            code = compile(tree, path.name, "exec")
            if index is None:
                node.op = old
            else:
                node.ops[index] = old
            variant = ModuleType(module.__name__)
            variant.__package__ = module.__package__
            exec(code, vars(variant))
            label = (f"{path.name}:{node.lineno}:{node.col_offset} {fn.name} "
                     f"{type(old).__name__} -> {replacement.__name__} [{index}]")
            yield label, variant


def agrees(module, trial, cases):
    """A wrong answer or a rejection of a valid case kills the mutant."""
    if module is predicates:
        for r in cases:
            if r["kind"] in PREDICATES:
                if getattr(trial, r["kind"])(*sites(r)) != number(r["det"]):
                    return False
    elif module is drift:
        return trial.records() == [r for r in cases if r["kind"] == "drift"]
    elif module is planar:
        # Exercise axis selection far from the origin. Check the work bound
        # directly so a faulty guard cannot trigger a huge scan.
        for box in ([(11, 12), (12, 12), (12, 14)], [(11, 12), (13, 12), (13, 13)]):
            if trial._scan_rows(box) != planar._scan_rows(box):
                return False
        try:
            trial._scan_rows([(0, 0), (333330, 0), (0, 333330)])
        except ValueError:
            pass
        else:
            return False
        for r in cases:
            if r["kind"] == "hull":
                trial.verify_hull(sites(r), r["cycle"])
            if r["kind"] == "pick" and trial.pick(sites(r)) != r["counts"]:
                return False
        # Probe endpoint equality, overlap, strict crossings and misses.
        grid = [*product(range(2), repeat=2), (2, 0), (2, 2)]
        for args in product(grid, repeat=3):
            if trial.on_segment(*args) != planar.on_segment(*args):
                return False
        for args in product(grid, repeat=4):
            if trial.intersects(*args) != planar.intersects(*args):
                return False
    else:
        for r in cases:
            if r["kind"] != "mesh":
                continue
            points = sites(r)
            if module is mesh:
                if encode(trial.certify(points, r["final"])) != r["proof"]:
                    return False
            else:
                answer = trial.triangulate(points)
                if encode(answer) != [r["initial"], r["flips"], r["final"]]:
                    return False
    return True


def main():
    cases = list(load(ROOT / "data" / "certificates.jsonl"))
    kills, causes, survivors = Counter(), Counter(), []
    for module in TARGETS:
        if not agrees(module, module, cases):
            raise RuntimeError(f"baseline failure in {module.__name__}")
        for label, variant in mutants(module):
            try:
                if agrees(module, variant, cases):
                    survivors.append(label)
                    continue
                causes["changed answer"] += 1
            except ValueError:
                causes["valid input rejected"] += 1
            kills[module.__name__.split(".")[-1]] += 1
    killed = sum(kills.values())
    print("Mutants killed", dict(kills), dict(causes))
    print(f"Killed {killed}/{killed + len(survivors)} single-operator mutants")
    if survivors or killed < 100:
        raise SystemExit("mutation check failed\n" + "\n".join(survivors))


if __name__ == "__main__":
    main()
