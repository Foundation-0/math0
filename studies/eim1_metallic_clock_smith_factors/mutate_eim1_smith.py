"""Exercise the mathematical checks and the certificate readers separately."""

import argparse
import json
import os
import stat
import sys
from pathlib import Path


# Every row changes a mathematical decision in each implementation.
SEMANTIC_MUTANTS = (
    ("root polynomial",
     "m * m + 4) * b * b", "m * m) * b * b",
     "a * a + m * a * b - b * b", "a * a + m * a * b + b * b"),
    ("mixed sign",
     "1 if comparison > 0 else -1", "1 if comparison < 0 else -1",
     "return -direction(b) * direction(polynomial)", "return direction(b) * direction(polynomial)"),
    ("same sign",
     "return (u + b > 0) - (u + b < 0)", "return (u + b < 0) - (u + b > 0)",
     "return direction(a + b)", "return -direction(a + b)"),
    ("open real zero",
     "if sign(a, b, m) < 0 or", "if sign(a, b, m) <= 0 or",
     "if order(a, b, m) < 0 or", "if order(a, b, m) <= 0 or"),
    ("closed real one",
     "sign(a - q, b, m) >= 0:", "sign(a - q, b, m) > 0:",
     "order(a - q, b, m) >= 0:", "order(a - q, b, m) > 0:"),
    ("split equality",
     "if sign(a + m * q, b - q, m) >= 0:", "if sign(a + m * q, b - q, m) > 0:",
     "if order(a + m * q, b - q, m) < 0:", "if order(a + m * q, b - q, m) <= 0:"),
    ("closed narrow bottom",
     "return sign(ya - q, yb + q, m) > 0", "return sign(ya - q, yb + q, m) >= 0",
     "return order(twin_a - q, twin_b + q, m) > 0", "return order(twin_a - q, twin_b + q, m) >= 0"),
    ("closed wide bottom",
     "return sign(ya, yb + q, m) > 0", "return sign(ya, yb + q, m) >= 0",
     "return order(twin_a, twin_b + q, m) > 0", "return order(twin_a, twin_b + q, m) >= 0"),
    ("closed conjugate ceiling",
     "if sign(ya - q, yb, m) >= 0:", "if sign(ya - q, yb, m) > 0:",
     "if order(twin_a - q, twin_b, m) >= 0:", "if order(twin_a - q, twin_b, m) > 0:"),
    ("low narrow bottom",
     "return sign(ya - q, yb + q, m) > 0", "return sign(ya, yb + q, m) > 0",
     "return order(twin_a - q, twin_b + q, m) > 0", "return order(twin_a, twin_b + q, m) > 0"),
    ("high wide bottom",
     "return sign(ya, yb + q, m) > 0", "return sign(ya - q, yb + q, m) > 0",
     "return order(twin_a, twin_b + q, m) > 0", "return order(twin_a - q, twin_b + q, m) > 0"),
    ("conjugate translation",
     "return a + m * b, -b", "return a - m * b, -b",
     "return a + b * m, -b", "return a - b * m, -b"),
    ("conjugate slope",
     "return a + m * b, -b", "return a + m * b, b",
     "return a + b * m, -b", "return a + b * m, b"),
    ("greedy tie",
     "digit = floor_field(u, v, m, q)", "digit = floor_field(u, v, m, q) - int(v == 0 and u > 0 and u % q == 0)",
     "if order(shifted - q, beta_b, m) < 0:", "if order(shifted - q, beta_b, m) <= 0:"),
    ("negative floor",
     "radical_floor = -radical_floor - 1", "radical_floor = -radical_floor",
     "return left\n", "return left + (b < 0)\n"),
    ("action constant",
     "u, v = b, a + m * b", "u, v = a, a + m * b",
     "beta_a, beta_b = b, a + m * b", "beta_a, beta_b = a, a + m * b"),
    ("action slope",
     "u, v = b, a + m * b", "u, v = b, a - m * b",
     "beta_a, beta_b = b, a + m * b", "beta_a, beta_b = b, a - m * b"),
    ("digit scaling",
     "return u - q * digit, v", "return u - digit, v",
     "shifted = beta_a - digit * q", "shifted = beta_a - digit"),
    ("negative shear columns",
     "range(-2 * q + 1, 2 * q)", "range(0, 2 * q)",
     "for b in range(-2 * q, 2 * q + 1):\n        left", "for b in range(0, 2 * q + 1):\n        left"),
    ("positive shear columns",
     "range(-2 * q + 1, 2 * q)", "range(-2 * q + 1, 1)",
     "for b in range(-2 * q, 2 * q + 1):\n        left", "for b in range(-2 * q, 1):\n        left"),
    ("last shear row",
     "for a in range(first, first + q):\n            if", "for a in range(first, first + q - 1):\n            if",
     "for a in range(left, left + q):\n            previous_a", "for a in range(left, left + q - 1):\n            previous_a"),
    ("maximum digit",
     "digit = floor_field(u, v, m, q)", "digit = min(m - 1, floor_field(u, v, m, q))",
     "for digit in range(m + 1):", "for digit in range(m):"),
    ("cycle length",
     "histogram[length] += length", "histogram[length + 1] += length",
     "period = len(walk) - walk[point]", "period = len(walk) - walk[point] + 1"),
    ("period-one zero",
     "for digit in range(m) if", "for digit in range(1, m) if",
     "0 <= b * m < m * q", "0 < b * m < m * q"),
    ("power one step ahead",
     "a, b = 1, 0\n    for n", "a, b = 0, 1\n    for n",
     "raised = power(m, n)", "raised = power(m, n + 1)"),
    ("identity top entry",
     "lower = a - 1", "lower = a + 1",
     "IDENTITY[i][j] for j in range(2)) for i in range(2))",
     "IDENTITY[i][j] + 2 * (i == j == 0) for j in range(2)) for i in range(2))"),
    ("identity bottom entry",
     "upper = a + m * b - 1", "upper = a + m * b + 1",
     "IDENTITY[i][j] for j in range(2)) for i in range(2))",
     "IDENTITY[i][j] + 2 * (i == j == 1) for j in range(2)) for i in range(2))"),
    ("determinant sign",
     "det = lower * upper - b * b", "det = b * b - lower * upper",
     "return a * d - b * c", "return b * c - a * d"),
    ("first invariant",
     "first = gcd(b, lower)", "first = abs(b)",
     "first, second = diagonal[0][0], diagonal[1][1]", "first, second = diagonal[0][0] + 1, diagonal[1][1]"),
    ("second invariant",
     "second = (-det) // first", "second = (-det) // (first * first)",
     "first, second = diagonal[0][0], diagonal[1][1]", "first, second = diagonal[0][0], diagonal[0][0]"),
    ("lost second factor",
     "return gcd(q, first) * gcd(q, second)", "return gcd(q, first)",
     "xs, ys = solutions(first, q), solutions(second, q)", "xs, ys = solutions(first, q), (0,)"),
    ("swapped rational axis",
     "rational = {a for a, b in fixed if b == 0}", "rational = {b for a, b in fixed if a == 0}",
     "rationals = {a for a, b in orbit if b == 0}", "rationals = {b for a, b in orbit if a == 0}"),
    ("inhomogeneous kernel",
     "(middle * a + upper * b) % q == 0", "(middle * a + upper * b) % q == 1",
     "if apply(matrix, x, y, q) == (0, 0)", "if apply(matrix, x, y, q) == (0, 1)"),
    ("backward shear",
     "return b - m * shifted, shifted", "return b + m * shifted, shifted",
     "conjugate_pair(previous_a, b - q, m)", "conjugate_pair(previous_a, b + q, m)"),
)

CRASH_TYPES = (ValueError, TypeError, KeyError, RuntimeError, ZeroDivisionError, OSError)


class EnvironmentRefusal(Exception):
    """The script path or Python environment is not acceptable."""


def bundle_directory():
    """Return the script directory, refusing any symlinked path component."""
    supplied = Path(__file__).absolute()
    for component in (supplied, *supplied.parents):
        if stat.S_ISLNK(os.lstat(component).st_mode):
            raise EnvironmentRefusal("symlinked script path: " + str(component))
    return supplied.resolve().parent


def replace_once(source, before, after):
    if source.count(before) != 1:
        raise RuntimeError("mutation anchor must occur once: " + before)
    return source.replace(before, after, 1)


def load_source(source, filename):
    module = {"__name__": "_mutation_target", "__file__": filename}
    exec(compile(source, filename, "exec"), module)
    return module


def math_outcome(module, quick=True):
    try:
        module["verify"](quick=quick)
    except module["MathRejection"] as error:
        return "rejected", str(error)
    except Exception as error:
        return "crash", type(error).__name__
    return "accepted", ""


def certificate_variants(original):
    yield "empty document", b""
    yield "CRLF", original.replace(b"\n", b"\r\n")
    yield "duplicate key", b'{"counts":{},' + original[1:]
    yield "noninteger number", original.replace(b'"domains":', b'"domains":0.', 1)

    for label, path, replacement in (
        ("wrong check count", ("counts", "returns"), 0),
        ("wrong boundary count", ("counts", "boundaries"), 1),
        ("wrong transient count", ("counts", "transient_starts"), 1),
        ("extra field", ("extra",), []),
        ("wrong cycle length", ("results", "domains", 0, 2, 0, 0), 0),
        ("wrong signed determinant", ("results", "returns", 0, 3), 1),
        ("wrong first invariant", ("results", "returns", 0, 4), 0),
        ("wrong second invariant", ("results", "returns", 0, 5), 0),
        ("boolean return count", ("results", "returns", 0, 6), True),
        ("wrong rational count", ("results", "returns", 0, 7), 0),
        ("wrong large modulus", ("results", "smith_probes", 0, 2), 181),
    ):
        record = json.loads(original)
        parent = record
        for key in path[:-1]:
            parent = parent[key]
        parent[path[-1]] = replacement
        yield label, (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def certificate_outcome(module, data, report):
    try:
        module["check_certificate"](data, report)
    except module["CertificateRejection"] as error:
        return "rejected", str(error)
    except Exception as error:
        return "crash", type(error).__name__
    return "accepted", ""


def run(root):
    paths = [root.joinpath(name) for name in ("verify_eim1_smith.py", "independent_oracle.py")]
    sources = [path.read_text(encoding="utf-8") for path in paths]
    modules = [load_source(source, str(path)) for source, path in zip(sources, paths)]
    for module in modules:
        if math_outcome(module) != ("accepted", ""):
            raise RuntimeError("unmutated mathematical replay failed")

    report = {"semantic_mutants": 0, "semantic_rejections": {"primary": 0, "oracle": 0},
              "certificate_mutants": 0, "certificate_rejections": {"primary": 0, "oracle": 0},
              "crash_controls": 0, "crashes_observed": {"primary": 0, "oracle": 0}}
    engines = ("primary", "oracle")
    kill_checks = {"semantic_kill_checks": {engine: set() for engine in engines},
                   "certificate_kill_checks": {engine: set() for engine in engines}}
    for label, primary_before, primary_after, oracle_before, oracle_after in SEMANTIC_MUTANTS:
        edits = ((primary_before, primary_after), (oracle_before, oracle_after))
        for engine, path, source, (before, after) in zip(engines, paths, sources, edits):
            mutated = load_source(replace_once(source, before, after), str(path))
            outcome, check = math_outcome(mutated)
            if outcome != "rejected" or not check:
                raise RuntimeError(f"{engine} semantic mutant {label!r}: {outcome} {check}")
            report["semantic_rejections"][engine] += 1
            kill_checks["semantic_kill_checks"][engine].add(check)
        report["semantic_mutants"] += 1

    # These execute inside verify after the first mathematical work has started.
    for crash_type in CRASH_TYPES:
        for engine, path, source, indent in zip(engines, paths, sources, ("    ", "            ")):
            anchor = f'\n{indent}counts["domains"] += 1'
            injection = f'\n{indent}raise {crash_type.__name__}("active crash control"){anchor}'
            mutated = load_source(replace_once(source, anchor, injection), str(path))
            outcome, name = math_outcome(mutated)
            if (outcome, name) != ("crash", crash_type.__name__):
                raise RuntimeError(f"{engine} crash control {crash_type.__name__}: {outcome} {name}")
            report["crashes_observed"][engine] += 1
        report["crash_controls"] += 1

    original = (root.joinpath("CERTIFICATES.json")).read_bytes()
    original_reports = [module["verify"]() for module in modules]
    for module, replay in zip(modules, original_reports):
        if certificate_outcome(module, original, replay) != ("accepted", ""):
            raise RuntimeError("unmodified certificate was refused")
    for label, data in certificate_variants(original):
        if data == original:
            raise RuntimeError(f"certificate mutation {label!r} changed no bytes")
        for engine, module, replay in zip(engines, modules, original_reports):
            outcome, check = certificate_outcome(module, data, replay)
            if outcome != "rejected" or not check:
                raise RuntimeError(f"{engine} certificate mutant {label!r}: {outcome} {check}")
            report["certificate_rejections"][engine] += 1
            kill_checks["certificate_kill_checks"][engine].add(check)
        report["certificate_mutants"] += 1
    for key, by_engine in kill_checks.items():
        report[key] = {engine: sorted(checks) for engine, checks in by_engine.items()}
    return report


def main():
    if sys.version_info < (3, 10):
        print("Python 3.10 or newer is required", file=sys.stderr)
        return 4
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="run all mutation and crash controls")
    parser.parse_args()
    try:
        report = run(bundle_directory())
    except EnvironmentRefusal as error:
        print(error, file=sys.stderr)
        return 4
    except RuntimeError as error:
        print(error, file=sys.stderr)
        return 2
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
