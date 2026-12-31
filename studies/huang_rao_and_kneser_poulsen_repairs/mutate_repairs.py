"""Exercise both verifiers with source changes, certificate edits, and crashes."""

import argparse
import ast
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


ENGINES = ("verify_repairs.py", "independent_oracle.py")

# Each row changes one mathematical premise in each independently written engine.
SEMANTIC_PAIRS = (
    ("tetrahedron",
     ("tetrahedron = masks(4, 3)", "tetrahedron = masks(4, 3)[:3]", "four distinct triples"),
     ("reversed(range(4))", "reversed(range(3))", "tetrahedral triples")),
    ("proper cores",
     ("all(a & b & c for a, b, c", "all(a & b & c & tetrahedron[-1] for a, b, c", "proper cores"),
     ("for family in combinations(triples, 3)", "for family in combinations(triples, 4)",
      "three-way intersection")),
    ("cover shapes",
     ("predicted = 7 if", "predicted = 8 if", "pair-cover classification"),
     ("len(covers) == overlap_sum + 3", "len(covers) == overlap_sum + 4", "six and seven covers")),
    ("pair-cover incidence",
     ("other + 3 * len(pairs)", "other + 4 * len(pairs)", "three-cover family size"),
     ("d + 3 * len(two_complements)", "d + 4 * len(two_complements)", "link cover capacity")),
    ("incidence total",
     ("5 * degree_cap > 3 * family_cap", "4 * degree_cap > 3 * family_cap", "degree sums"),
     ("5 * degree_cap > 3 * family_cap", "4 * degree_cap > 3 * family_cap",
      "incidence boundary")),
    ("sharp outside limit",
     ("outside_cap = 2", "outside_cap = 3", "sharp outside cap"),
     ("sharp_cap = 2", "sharp_cap = 3", "sharp outside cap")),
    ("sharp pair-family size",
     ("else 2 * m - 2)", "else 2 * m - 3)", "cross-intersecting size bound"),
     ("else 2 * (m - 1))", "else 2 * (m - 1) - 1)", "pair-family capacity")),
    ("nonstar extremal witness",
     ("e & 14] + [14]", "e & 14]", "extremal covering regime"),
     (" + [fixed]", "", "witness cover numbers")),
    ("lower threshold",
     ("goal = n - 1", "goal = n - 2", "five-high boundary decisions"),
     ("(chosen & s).bit_count() > n - 2", "(chosen & s).bit_count() >= n - 2",
      "maximal clique threshold")),
    ("strict distances",
     ("[0, 0, 4], [4, 4, 4]", "[0, 0, 3], [4, 4, 4]", "strict expansion"),
     ("[0, 0, 4], [4, 4, 4]", "[0, 0, 3], [4, 4, 4]", "positive distance changes")),
    ("residual dimension",
     ("defect = ranks[2] - ranks[0]", "defect = ranks[2] - ranks[1]", "two-plane obstruction"),
     ("minimum = ranks[-1] - ranks[0]", "minimum = ranks[-1] - ranks[1]",
      "failure of the affine converse")),
    ("wall squared radius",
     ("3, 7, 2", "3, 7, 3", "wall radius, volume and atom"),
     ("radius = 2", "radius = 3", "wall coefficient and singular mass")),
    ("wall atom",
     ("norm_squared(point) == s", "norm_squared(point) == s + 1", "wall radius, volume and atom"),
     ("== t for row in points_in_projection", "== t + 1 for row in points_in_projection",
      "wall coefficient and singular mass")),
    ("ownership coefficient",
     ("poly_scale(2, term)", "poly_scale(3, term)", "ownership coefficient identity"),
     ("2 * z - 2 * x - 2 * b", "3 * z - 2 * x - 2 * b", "polarized cyclic coefficients and swap")),
    ("noncollinear ownership",
     ("center = [Fraction(1), Fraction(-1, 2)]", "center = [Fraction(1), Fraction(1, 2)]",
      "barycentric ownership"),
     ("center = [Fraction(1), Fraction(-1, 2)]", "center = [Fraction(1), Fraction(1, 2)]",
      "nonzero area and sign")),
    ("collinearity",
     ("if area == 0:\n        return None", "if area == 0:\n        return [1, 0, 0]",
      "collinear guard and polynomial"),
     ("if not denominator:\n        return None", "if not denominator:\n        return [1, 0, 0]",
      "collinear obstruction")),
)

CERTIFICATE_EDITS = (
    ("tetrahedron", 0, 0),
    ("core_histogram", 1),
    ("frankl", 0, 3),
    ("cross_links", 4, 3),
    ("examples", 2, 1, 1, 0),
    ("small", "7", 1, 0),
    ("boundary", "8"),
    ("expansion", "distances", 2, 3),
    ("expansion", "residual_determinant"),
    ("wall", "masses", 1),
    ("ownership", "cyclic", "ab"),
    ("ownership", "barycentric", 2, 1),
    ("ownership", "nonunique_weights", 1, 1),
)

EXCEPTIONS = ("OSError", "ValueError", "KeyError", "ZeroDivisionError", "TypeError", "RuntimeError")

MODULES = {
    "argparse", "ast", "collections", "fractions", "hashlib", "itertools", "json", "math",
    "os", "pathlib", "stat", "subprocess", "sys", "tempfile",
}
MATH_NAMES = {"comb", "isqrt", "prod"}
FORBIDDEN = {"float", "complex", "eval", "getattr", "__getattribute__", "__import__", "pow",
             "sqrt", "cos", "sin", "exp", "log", "decimal", "numpy", "scipy",
             "vars", "globals", "__builtins__", "__truediv__", "__rtruediv__", "__itruediv__",
             "math", "exec", "compile"}


class HarnessError(Exception):
    pass


def demand(condition, problem):
    if not condition:
        raise HarnessError(problem)


def reject_noninteger(token):
    raise ValueError("noninteger JSON number: " + token)


def exactness_errors(source, filename):
    errors = []
    banned = FORBIDDEN
    tree = ast.parse(source, filename=filename)
    math_modules = {alias.asname or alias.name for node in ast.walk(tree)
                    if isinstance(node, ast.Import) for alias in node.names if alias.name == "math"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) not in {
            str, bytes, int, bool, type(None), type(Ellipsis)
        }:
            errors.append("nonexact literal")
        elif isinstance(node, ast.Name) and node.id in banned:
            errors.append("forbidden name")
        elif isinstance(node, ast.Attribute) and node.attr in banned:
            errors.append("forbidden attribute")
        elif (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and
              node.value.id in math_modules and node.attr not in MATH_NAMES):
            errors.append("nonexact math attribute")
        elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
              and node.func.attr in ("load", "loads")
              and isinstance(node.func.value, ast.Name) and node.func.value.id == "json"):
            hooks = {keyword.arg for keyword in node.keywords}
            if not {"parse_float", "parse_constant"} <= hooks:
                errors.append("json load without exactness hooks")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in MODULES or alias.asname in banned:
                    errors.append("forbidden module")
        elif isinstance(node, ast.ImportFrom):
            if node.level or node.module not in MODULES:
                errors.append("forbidden module")
            for alias in node.names:
                if (alias.name in banned or alias.asname in banned or alias.name == "*" or
                        (node.module == "math" and alias.name not in MATH_NAMES) or
                        (node.module == "json" and alias.name in ("load", "loads"))):
                    errors.append("forbidden import")
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            errors.append("true division")
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Pow):
            exponent = node.right if isinstance(node, ast.BinOp) else node.value
            if not (isinstance(exponent, ast.Constant) and type(exponent.value) is int
                    and exponent.value >= 0):
                errors.append("power with no literal nonnegative integer exponent")
        elif isinstance(node, ast.Assert):
            errors.append("optimization-sensitive assertion")
    return errors


def scan_bundle(root):
    forbidden_controls = (
        "x = 1.25", "x = 1j", "x = float", "x = float(2)", "x = a / b", "x /= 2",
        "x = 2 ** -1", "x **= -1", "x = 2 ** (-m)", "import math as m\nx = m.sqrt(2)",
        "import math\nx = math.cos(0)", "from math import sin as s",
        "from math import exp", "from math import log", "import decimal",
        "import math as m\nx = m.tan(0)", "from math import sqrt as s", "pow(2, -1)",
        "from builtins import getattr as g",
        "import numpy as np", "from scipy import stats", "eval('2')", "getattr(o, n)",
        "exec('x = 1')", "compile('x = 1', 'case', 'exec')", "assert False",
        "m = math\nx = m.tan(1)", "vars(math)[\"sqrt\"](2)", "globals()[\"float\"](2)",
        "__builtins__[\"float\"](2)", "int.__truediv__(1, 2)", "json.loads(\"1.5\")",
        "from json import loads\nx = loads(\"1.5\")",
        "exec(compile('x = 1', 'case', 'exec'))",
    )
    accepted_controls = (
        ("case.py", "from fractions import Fraction\nx = Fraction(1, 2)"),
        ("case.py", "from math import isqrt\nx = isqrt(4) + (7 // 3) ** 2"),
    )
    for source in forbidden_controls:
        demand(exactness_errors(source, "case.py"), "exactness scan accepted a forbidden control")
    for filename, source in accepted_controls:
        demand(not exactness_errors(source, filename), "exactness scan rejected an allowed control")
    for name in (*ENGINES, "mutate_repairs.py", "verify_bundle.py"):
        path = root.joinpath(name)
        demand(stat.S_ISREG(os.lstat(path).st_mode), "source must be a regular file")
        raw = path.read_bytes()
        demand(b"\r" not in raw and not exactness_errors(raw, name), "exactness scan failed: " + name)
    return len(forbidden_controls) + len(accepted_controls)


def replace_once(source, old, new):
    demand(source.count(old) == 1, "source mutation anchor is missing or ambiguous")
    return source.replace(old, new, 1)


def run_engine(script, root, pure):
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-O")
    if "error" in sys.warnoptions:
        command.extend(("-W", "error"))
    command += [str(script), "--root", str(root)]
    if pure:
        command.append("--pure-math")
    return subprocess.run(command, capture_output=True, check=False)


def source_case(directory, name, source):
    script = directory.joinpath(name)
    script.write_text(source, encoding="utf-8")
    return run_engine(script, directory, pure=True)


def semantic_mutants(directory, sources):
    for label, *changes in SEMANTIC_PAIRS:
        for name, (old, new, reason) in zip(ENGINES, changes):
            edited = replace_once(sources[name], old, new)
            result = source_case(directory, name, edited)
            expected = ("MATH REJECT: " + reason + "\n").encode()
            demand(result.returncode == 1 and result.stdout == b"" and result.stderr == expected,
                   f"{name} did not reject the {label} mutation mathematically: {result.stderr!r}")
    return 2 * len(SEMANTIC_PAIRS)


def certificate_mutants(directory, sources, original):
    cert = directory.joinpath("CERTIFICATES.json")
    for name in ENGINES:
        directory.joinpath(name).write_text(sources[name], encoding="utf-8")
    payloads = []
    for path in CERTIFICATE_EDITS:
        data = json.loads(original, parse_float=reject_noninteger,
                          parse_constant=reject_noninteger)
        parent = data
        for key in path[:-1]:
            parent = parent[key]
        key = path[-1]
        value = parent[key]
        parent[key] = not value if type(value) is bool else value + 1
        payloads.append((str(path), json.dumps(data).encode(), b"CERTIFICATE REJECT:"))
    payloads.extend((
        ("line endings", original.replace(b"\n", b"\r\n"), b"INPUT REJECT:"),
        ("duplicate key", b'{"boundary":null,' + original.lstrip()[1:], b"INPUT REJECT:"),
        ("noninteger", b'{"noninteger":1.5,' + original.lstrip()[1:], b"INPUT REJECT:"),
    ))
    for label, payload, reason in payloads:
        cert.write_bytes(payload)
        for name in ENGINES:
            result = run_engine(directory.joinpath(name), directory, pure=False)
            demand(result.returncode == 2 and not result.stdout and result.stderr.startswith(reason),
                   f"{name} mishandled certificate edit {label}: {result.stderr!r}")
    return len(payloads)


def crash_controls(directory, sources):
    anchors = ("    tetrahedron = masks(4, 3)\n", "    vertices = frozenset(range(4))\n")
    caught = crash_as_kill = 0
    for name, anchor in zip(ENGINES, anchors):
        for exception in EXCEPTIONS:
            edited = replace_once(sources[name], anchor, anchor + f"    raise {exception}('control')\n")
            result = source_case(directory, name, edited)
            crash_as_kill += result.returncode == 1 or result.stderr.startswith(b"MATH REJECT:")
            caught += (result.returncode == 3 and not result.stdout and
                       result.stderr == f"CRASH: {exception}\n".encode())
    demand(caught == 2 * len(EXCEPTIONS) and crash_as_kill == 0, "crash classification failed")
    return caught, crash_as_kill


def bundle_root(root_name):
    if os.name != "posix" or sys.version_info < (3, 10):
        raise HarnessError("POSIX and version 3.10 or later are required")
    supplied = Path(root_name)
    if not supplied.is_absolute():
        supplied = Path.cwd().joinpath(supplied)
    prefix = Path(supplied.anchor)
    for part in supplied.parts[1:]:
        prefix = prefix.joinpath(part)
        demand(stat.S_ISDIR(os.lstat(prefix).st_mode), "root components must be real directories")
    unresolved = supplied
    root = supplied.resolve(strict=True)
    for variable in ("TMPDIR", "TEMP", "TMP"):
        override = os.environ.get(variable)
        if not override:
            continue
        candidate = Path(override)
        if not candidate.is_absolute():
            candidate = Path.cwd().joinpath(candidate)
        for base in (unresolved, root):
            demand(not candidate.is_relative_to(base)
                   and not candidate.resolve().is_relative_to(base),
                   "temporary directory is inside the bundle")
    scratch = Path(tempfile.gettempdir()).resolve()
    demand(not scratch.is_relative_to(unresolved) and not scratch.is_relative_to(root),
           "temporary directory is inside the bundle")
    return root, scratch


def run(root, scratch):
    controls = scan_bundle(root)
    sources = {name: root.joinpath(name).read_text(encoding="utf-8") for name in ENGINES}
    cert = root.joinpath("CERTIFICATES.json")
    demand(stat.S_ISREG(os.lstat(cert).st_mode), "certificate must be a regular file")
    original = cert.read_bytes()
    demand(b"\r" not in original, "certificate must use LF line endings")
    with tempfile.TemporaryDirectory(dir=scratch) as work:
        directory = Path(work)
        baselines = [source_case(directory, name, sources[name]) for name in ENGINES]
        demand(all(p.returncode == 0 and not p.stderr and p.stdout for p in baselines) and
               baselines[0].stdout == baselines[1].stdout, "pure mathematics baseline failed")
        semantic = semantic_mutants(directory, sources)
        crashes, misclassified = crash_controls(directory, sources)
        cert_cases = certificate_mutants(directory, sources, original)
    return dict(semantic_mutants=semantic, semantic_pairs=len(SEMANTIC_PAIRS),
                certificate_mutants=cert_cases, certificate_rejections=2 * cert_cases,
                crash_controls=crashes, crash_classes=len(EXCEPTIONS), crash_as_kill=misclassified,
                exactness_controls=controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        root, scratch = bundle_root(args.root)
        print(json.dumps(run(root, scratch), sort_keys=True))
    except (HarnessError, OSError, SyntaxError, ValueError, RuntimeError) as error:
        print(f"HARNESS REJECT: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
