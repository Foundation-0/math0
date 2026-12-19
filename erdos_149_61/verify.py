"""Rebuild both calculations, compare the witnesses and replay the certificate."""

import ast
import hashlib
import json
import runpy
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def load(name):
    return runpy.run_path(str(ROOT.joinpath(name + ".py")))


def equal(lhs, rhs, label):
    if lhs != rhs:
        raise ValueError(f"disagreement in {label}")


def digest(data):
    if not isinstance(data, bytes):
        data = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def check_sources():
    for path in ROOT.glob("*.py"):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, (ast.Assert, ast.Div)) or (
                isinstance(node, ast.Constant) and type(node.value) in (float, complex)
            ):
                raise ValueError(f"inexact or removable check in {path.name}")


def rebuild():
    check_sources()
    direct, other = load("edges"), load("independent_edges")
    cases = direct["compute"]()
    equal(cases, other["compute"](), "exact colour costs")
    balanced = direct["balanced"]()
    equal(balanced, other["balanced"](), "two simultaneous cycle deletions")
    baseline = {"compute": cases, "balanced": balanced}
    colour = {
        "balanced_cases": len(balanced),
        "balanced_sha256": digest(balanced),
        "balanced_examples": balanced[-4:],
        "exact_cases": len(cases),
        "exact_sha256": digest(cases),
        "examples": cases[-12::3],
        "twice_gap_histogram": dict(
            sorted(Counter(2 * r[-2] - r[-1] for r in cases).items())
        ),
    }
    labelled = 0
    for name in ("exterior", "two_links"):
        rows, stream = direct[name]()
        baseline[name] = rows, stream
        equal((rows, stream), other["independent_" + name](), name)
        total = sum(row[-4] for row in rows)
        equal(2 * total, len(stream), "degree and palette stream")
        labelled += total
        colour[name] = {
            "patterns": total,
            "tight": sum(row[-3] for row in rows),
            "degree_palette_sha256": digest(stream),
        }

    alt = load("independent_quotients")
    small = load("quotients")["compute"]()
    profiles = [row for row, _ in small["products"]]
    equal(profiles, alt["compute"](), "small quotient products")
    paley = load("paley")
    paths = paley["check_graph"]()
    face = paley["face"]()
    second = load("independent_paley")["face"]()
    equal(face, second, "normalised face vertices")
    equal(len(face), len(set(face)), "distinct vertices")
    sums = paley["powers"](face)
    equal([r[:2] for r in sums], alt["paley_check"](second), "candidate counts")
    witness = {
        "oriented_extensions": paths,
        "vertices": len(face),
        "vertices_sha256": digest(face),
        "denominator_histogram": dict(sorted(Counter(x[-1] for x in face).items())),
        "power_bounds": sums,
    }
    # Count cases, not the number of arithmetic operations or unique graphs.
    common = labelled + len(cases) + len(balanced) + len(face)
    total = common + sum(r[2] for r in small["census"]) + sum(r[1] for r in sums)
    compared = common + len(profiles) + len(sums)
    report = {
        "colouring": colour,
        "small_quotients": small,
        "paley": witness,
        "checks": total,
        "crosschecks": compared,
    }
    return report, (baseline, small, paths, face, sums)


def main():
    report, controls = rebuild()
    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    if sys.argv[1:] == ["--emit"]:
        sys.stdout.buffer.write(encoded)
        return
    if sys.argv[1:]:
        raise SystemExit("usage: verify.py [--emit]")
    equal(encoded, ROOT.joinpath("certificate.json").read_bytes(), "certificate bytes")
    killed = load("mutations")["test"](ROOT, *controls)
    print(f"checks={report['checks']} crosschecks={report['crosschecks']} mutants={killed}")
    print(f"certificate_sha256={digest(encoded)}")


if __name__ == "__main__":
    main()
