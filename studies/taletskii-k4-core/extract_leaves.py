"""Read the four literal assignments for the independent C++ leaf audit."""

import argparse
import ast
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def triple(obj):
    return type(obj) is tuple and len(obj) == 3 and all(type(v) is int for v in obj)


def table(node):
    rows = ast.literal_eval(node)
    check(type(rows) is tuple and len(rows) == 4 and all(map(triple, rows)),
          "expected four triples of integers")
    flat = tuple(v for row in rows for v in row)
    check(max(map(abs, flat)) <= 2_000_000, "coefficient outside audit range")
    return flat


def extract(source):
    names = {"SCALE", "BOUND", "LEAF", "FLOW"}
    nodes = {}
    for stmt in ast.parse(source).body:
        if not isinstance(stmt, ast.Assign):
            continue
        check(len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name),
              "unexpected top-level assignment")
        key = stmt.targets[0].id
        if key in names:
            check(key not in nodes, f"duplicate assignment to {key}")
            nodes[key] = stmt.value
    check(nodes.keys() == names, "missing certificate data")
    scale = ast.literal_eval(nodes["SCALE"])
    check(type(scale) is int and scale == 1_000_000, "unexpected scale")
    flow = nodes["FLOW"]
    check(isinstance(flow, ast.Dict) and len(flow.keys) == 47, "expected 47 flow keys")
    rows = [(scale, len(flow.keys)), table(nodes["BOUND"]), table(nodes["LEAF"])]
    seen = set()
    for key, value in zip(flow.keys, flow.values, strict=True):
        check(key is not None, "dictionary unpacking is unsupported")
        entry = ast.literal_eval(key)
        check(triple(entry), "invalid flow key")
        c, i, j = entry
        check(0 <= c <= 4 and 0 <= i < j <= 5, "out-of-range flow key")
        check(entry not in seen, "duplicate flow key")
        seen.add(entry)
        rows.append(entry + table(value))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("verifier", type=Path)
    args = parser.parse_args()
    try:
        data = extract(args.verifier.read_text(encoding="utf-8"))
    except (OSError, SyntaxError, TypeError, ValueError) as exc:
        parser.error(str(exc))
    for row in data:
        print(*row)
