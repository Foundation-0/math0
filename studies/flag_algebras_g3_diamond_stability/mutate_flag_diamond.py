#!/usr/bin/env python3
"""Exercise both guards with changed mathematics, changed data, and real exceptions."""

import argparse
import ast
from copy import deepcopy
import json
import os
from pathlib import Path
from stat import S_ISDIR, S_ISREG
import sys


ENGINES = ("verify_flag_diamond.py", "independent_oracle.py")
SCANNED = (*ENGINES, "mutate_flag_diamond.py", "verify_bundle.py")
CERTIFICATE = "CERTIFICATES.json"
IMPORTS = {
    "argparse", "ast", "collections", "copy", "fractions", "hashlib", "itertools",
    "json", "math", "os", "pathlib", "stat", "sys",
}
MATH_EXACT = {"gcd", "isqrt", "comb", "perm", "factorial", "lcm", "prod"}
DYNAMIC_NAMES = {
    "eval", "exec", "compile", "getattr", "setattr", "delattr", "__import__",
    "globals", "locals", "vars", "__builtins__",
}
JSON_LOADS = {"load", "loads"}
INEXACT_NAMES = {
    "float", "complex", "pow", "sqrt", "cos", "sin", "exp", "log",
    "decimal", "numpy", "scipy", "__float__", "__pow__", "__rpow__",
    "__truediv__", "__rtruediv__",
}


class AuditFailure(Exception):
    pass


def demand(condition, message):
    if not condition:
        raise AuditFailure(message)


def inventory_root(root):
    path = Path(root)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    prefix = Path(path.anchor)
    for component in path.parts[1:]:
        prefix = prefix.joinpath(component)
        demand(S_ISDIR(os.lstat(prefix).st_mode), "root component is not a directory or is a symlink")
    return Path(os.path.abspath(prefix))


def files_to_test(root):
    result = {}
    for name in (*SCANNED, CERTIFICATE):
        path = root.joinpath(name)
        demand(S_ISREG(os.lstat(path).st_mode), f"nonregular payload {name}")
        result[name] = path.read_bytes()
        demand(b"\r" not in result[name], f"invalid line endings in {name}")
    return result


def reject_number(token):
    raise AuditFailure("inexact JSON number")


def scan(source):
    tree = ast.parse(source)
    math_aliases = set()
    json_aliases = set()
    json_load_names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                local = alias.asname or alias.name
                if alias.name == "math":
                    math_aliases.add(local)
                if alias.name == "json":
                    json_aliases.add(local)
        if isinstance(node, ast.ImportFrom) and node.module == "json":
            for alias in node.names:
                if alias.name in JSON_LOADS:
                    json_load_names.add(alias.asname or alias.name)
    # The only permitted dynamic evaluation is the harness loader idiom
    # exec(compile(source, filename, "exec"), space).
    allowed = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) \
                and node.func.id == "exec":
            first = node.args[0] if node.args else None
            well_formed = (
                isinstance(first, ast.Call)
                and isinstance(first.func, ast.Name)
                and first.func.id == "compile"
                and len(first.args) >= 3
                and isinstance(first.args[2], ast.Constant)
                and first.args[2].value == "exec"
            )
            if not well_formed:
                raise AuditFailure("dynamic evaluation")
            allowed.add(id(node.func))
            allowed.add(id(first.func))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise AuditFailure("assert changes under optimization")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in {"float", "complex"}:
            raise AuditFailure("inexact literal")
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Div):
                raise AuditFailure("true division")
            if isinstance(node.op, ast.Pow):
                exponent = node.right
                if not (isinstance(exponent, ast.Constant) and type(exponent.value) is int
                        and exponent.value >= 0):
                    raise AuditFailure("power needs a nonnegative integer literal exponent")
        if isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            raise AuditFailure("unguarded augmented arithmetic")
        if isinstance(node, ast.Name) and node.id in INEXACT_NAMES:
            raise AuditFailure("inexact name")
        if isinstance(node, ast.Attribute) and node.attr in INEXACT_NAMES:
            raise AuditFailure("inexact attribute")
        if isinstance(node, ast.Name) and node.id in DYNAMIC_NAMES \
                and id(node) not in allowed:
            raise AuditFailure("dynamic name")
        if isinstance(node, ast.Attribute) and node.attr in DYNAMIC_NAMES:
            raise AuditFailure("dynamic attribute")
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) \
                and node.value.id in math_aliases and node.attr not in MATH_EXACT:
            raise AuditFailure("inexact math attribute")
        if isinstance(node, ast.Call):
            func = node.func
            if (isinstance(func, ast.Attribute) and func.attr in JSON_LOADS
                    and isinstance(func.value, ast.Name)
                    and func.value.id in json_aliases) \
                    or (isinstance(func, ast.Name) and func.id in json_load_names):
                keywords = {kw.arg: kw.value for kw in node.keywords}
                demand("parse_float" in keywords and "parse_constant" in keywords,
                       "json load without exact number parsers")
                demand("parse_int" not in keywords, "json parse_int override")
                for key in ("parse_float", "parse_constant"):
                    value = keywords[key]
                    demand(isinstance(value, ast.Name)
                           and value.id not in INEXACT_NAMES
                           and value.id not in DYNAMIC_NAMES,
                           "inexact json number parser")
        if isinstance(node, ast.Import):
            demand(all(alias.name in IMPORTS for alias in node.names), "non-allowlisted import")
        if isinstance(node, ast.ImportFrom):
            demand(node.level == 0 and node.module in IMPORTS, "non-allowlisted import")
            demand(all(alias.name != "*" and alias.name not in INEXACT_NAMES
                       and alias.asname not in INEXACT_NAMES for alias in node.names), "inexact import")
            if node.module == "math":
                demand(all(alias.name in MATH_EXACT for alias in node.names), "inexact math import")


def scan_controls():
    invalid = (
        "x = 0.125", "x = 1j", "x = float", "x = float(1)", "x = 1 / 2",
        "x /= 2", "x = 2 ** -1", "x **= -1", "x = pow(2, -1)",
        "import math; x = math.sqrt(2)", "import math as m; x = m.cos(2)",
        "from math import sin as f", "import math; x = math.exp(2)",
        "import math as m; x = m.log(2)", "import decimal", "import numpy as np",
        "from scipy import sparse", "x.__truediv__(2)", "import statistics",
        "assert False",
        "x = eval('1')", "exec('x = 1')", "x = compile('1', 's', 'exec')",
        "exec(compile('1', 's', 'eval'), sp)", "exec(compile('1', 's'), sp)",
        "x = getattr(m, 'sqrt')", "setattr(x, 'y', 1)", "delattr(x, 'y')",
        "x = __import__('decimal')", "x = globals()", "x = locals()",
        "x = vars()", "x = __builtins__",
        "import math; x = math.log2(8)", "import math; x = math.pi",
        "import math as m; x = m.tan(1)", "import math; x = math.hypot(1, 2)",
        "import json; x = json.loads('0.5')",
        "import json; x = json.loads('0.5', parse_constant=g)",
        "import json; x = json.loads('1', parse_float=g, parse_constant=g, parse_int=g)",
        "import json; x = json.loads('0.5', parse_float=lambda s: 0, parse_constant=g)",
        "import json; x = json.loads('0.5', parse_float=m.floor, parse_constant=g)",
        "import json as j; x = j.loads('0.5')",
        "from json import loads; x = loads('0.5')",
    )
    for snippet in invalid:
        try:
            scan(snippet)
        except AuditFailure:
            continue
        raise AuditFailure(f"scanner accepted {snippet!r}")
    valid = (
        "from fractions import Fraction\nfrom math import isqrt\n"
        "x = Fraction(isqrt(4), 3) ** 2\ny = 3 // 2",
        "import math\nx = math.gcd(2, 4) + math.isqrt(9) + math.comb(3, 2)"
        " + math.perm(3, 2) + math.factorial(3) + math.lcm(2, 3) + math.prod((2, 3))",
        "from math import gcd, isqrt, comb, perm, factorial, lcm, prod\n"
        "x = gcd(2, 4) + prod((2, 3))",
        "exec(compile(s, f, 'exec'), sp)",
        "import json\nx = json.loads('1', parse_float=g, parse_constant=g)",
        "from json import loads\nx = loads('1', parse_float=g, parse_constant=g)",
    )
    for snippet in valid:
        scan(snippet)
    return len(invalid)


def load_engine(source, filename):
    space = {"__name__": "verification_subject", "__file__": filename}
    exec(compile(source, filename, "exec"), space)
    return space["guarded"]


def patch(source, old, new):
    demand(source.count(old) == 1, f"mutation site must be unique: {old!r}")
    return source.replace(old, new, 1)


# Each row has one edit per engine and the live rejection each must reach.
SEMANTIC = (
    ("negative pivot",
     ("pivot = row[i]", "pivot = -abs(row[i]) - 1", "PSD negative pivot"),
     ("pivot = a[pivot_index][pivot_index]", "pivot = -abs(a[pivot_index][pivot_index]) - 1",
      "negative principal determinant")),
    ("uniform incidence",
     ("factor = comb(ORDER, 4)", "factor = comb(ORDER, 4) - 1", "uniform subset count"),
     ("factor = len(fours)", "factor = len(fours) - 1", "four-set normalization")),
    ("coefficient increment",
     ("66534694309,", "66534694310,", "pointwise coefficient"),
     ("66534694309,", "66534694310,", "diamond comparison")),
    ("diamond incidence",
     ("return sum(restriction(word, group) in diamond_masks for group in fours)",
      "return 1 + sum(restriction(word, group) in diamond_masks for group in fours)", "witness diamonds"),
     ("return sum(contains_diamond(word, subset) for subset in fours)",
      "return 1 + sum(contains_diamond(word, subset) for subset in fours)", "minimizer incidence")),
    ("upper bound",
     ("BOUND = Fraction(7, 64)", "BOUND = Fraction(8, 64)", "circular bound"),
     ("UPPER = Fraction(7, 64)", "UPPER = Fraction(8, 64)", "circular construction")),
    ("contrast coefficient",
     ("CONTRAST = Fraction(144, 1000)", "CONTRAST = Fraction(145, 1000)", "contrast identity"),
     ("FOURTH_MOMENT = Fraction(144, 1000)", "FOURTH_MOMENT = Fraction(145, 1000)", "quartic derivation")),
    ("signed action",
     ("sign = restriction(0, order)", "sign = restriction(0, order) ^ 1", "signed relabeling"),
     ("return word ^ reversal", "return word ^ (reversal ^ 1)", "signed adjacent swap")),
    ("missing witness declaration",
     ("WITNESSES = [34961]", "WITNESSES = []", "minimizer census"),
     ("ATTAINERS = [34961]", "ATTAINERS = []", "full minimizer enumeration")),
    ("automorphism count",
     ("aut = histogram[word]", "aut = histogram[word] + 1", "canonical orbit"),
     ("automorphisms = images.count(mask)", "automorphisms = images.count(mask) + 1",
      "model orbit and stabilizer")),
    ("flag pair multiplicity",
     ("counts[key] += multiplicity", "counts[key] += multiplicity + 1", "product mass"),
     ("products[code] += multiplicity", "products[code] += multiplicity + 1", "one-root product mass")),
    ("root admission",
     ("if key is not None:", "if key is not None and key >= 4096:", "product mass"),
     ("if entry is not None:", "if entry is not None and t != 1:", "one-root product mass")),
    ("slack numerator",
     ("slack = BOUND.numerator", "slack = 1 + BOUND.numerator", "witness coefficient"),
     ("slack = (ORDERS", "slack = 1 + (ORDERS", "minimizer quotient")),
    ("conditional contrast",
     ("expected = 4 * 6", "expected = 5 * 6", "conditional contrast"),
     ("weighted == 4 *", "weighted == 5 *", "sampling without replacement")),
    ("contrast PSD subtraction",
     ("1000 * value - D * weights", "1000 * value - 100000 * D * weights", "PSD negative pivot"),
     ("1000 * first[i][j] - DENOMINATOR", "1000 * first[i][j] - 100000 * DENOMINATOR",
      "negative principal determinant")),
    ("pivot colors",
     ("colors = (0, 1, 0, 1, 0, 1, 0)", "colors = (0, 0, 0, 1, 0, 1, 0)", "pivot target"),
     ("return b % 2 == 1 if a == 0", "return b % 2 == 0 if a == 0", "colored pivot mask")),
    ("excluded minimizing model",
     ("if compare_slack(row, factor) == PENALTY:",
      "if compare_slack(row, factor) == PENALTY and word != 34961:", "minimizer census"),
     ("if quotient(record, factor) == MINIMUM:",
      "if quotient(record, factor) == MINIMUM and mask != 34961:", "full minimizer enumeration")),
)


def semantic_mutants(sources, raw):
    rejected = 0
    for name, *edits in SEMANTIC:
        for subject, (old, new, reason) in zip(ENGINES, edits):
            altered = patch(sources[subject], old, new)
            check = load_engine(altered, subject)
            status, detail = check(raw, pure=True)
            demand((status, detail) == (2, reason), f"semantic case {name} in {subject}: {status} {detail}")
            rejected += 1
    return rejected


def edited_certificate(clean, path, value):
    edited = deepcopy(clean)
    cursor = edited
    for key in path[:-1]:
        cursor = cursor[key]
    cursor[path[-1]] = value
    return json.dumps(edited, separators=(",", ":")).encode("ascii")


def edits_to_certificate(raw):
    clean = json.loads(raw, parse_float=reject_number, parse_constant=reject_number)
    # Each row carries the live rejection reason expected from each engine.
    edits = (
        ("extra field", ("unexpected",), 1,
         "certificate fields", "certificate field set"),
        ("wrong denominator", ("matrix_denominator",), 518400000001,
         "matrix denominator", "certificate denominator"),
        ("wrong root", ("blocks", 1, 1), 2,
         "root block", "type word"),
        ("boolean matrix entry", ("blocks", 0, 2, 0, 0), True,
         "matrix entries", "non-integer matrix entry"),
        ("asymmetric matrix", ("blocks", 0, 2, 0, 1), clean["blocks"][0][2][0][1] + 1,
         "matrix symmetry", "asymmetric block"),
        ("indefinite matrix", ("blocks", 0, 2, 0, 0), -1,
         "PSD negative pivot", "negative principal determinant"),
        ("zero pivot live cross term", ("blocks", 0, 2, 0, 0), 0,
         "PSD live zero pivot", "zero pivot with nonzero cross term"),
        ("wrong bound", ("summary", "bound"), [8, 64],
         "summary values", "wrong summary value"),
        ("wrong witness", ("summary", "minimizers"), [],
         "summary values", "wrong summary value"),
        ("missing model rows", ("models",), clean["models"][:-1],
         "model receipt count", "wrong model receipt size"),
        ("wrong product digest", ("products_sha256",), "0" * 64,
         "product receipt", "product checksum mismatch"),
    )
    for name, path, value, first, second in edits:
        yield name, edited_certificate(clean, path, value), (first, second)
    yield ("duplicate field",
           raw.replace(b'"format":1,', b'"format":1,"format":1,', 1),
           ("duplicate JSON key", "repeated JSON field"))
    yield ("non-integer token",
           raw.replace(b'"format":1,', b'"format":1.0,', 1),
           ("inexact JSON number", "non-integer JSON token"))
    yield ("carriage return",
           raw.replace(b"\n", b"\r\n", 1),
           ("certificate line endings", "certificate line endings"))


def certificate_mutants(checks, raw):
    rejected = 0
    tampered = 0
    for name, altered, reasons in edits_to_certificate(raw):
        demand(altered != raw, f"certificate case {name} made no edit")
        tampered += 1
        for subject, expected in zip(ENGINES, reasons):
            status, reason = checks[subject](altered)
            demand((status, reason) == (2, expected),
                   f"certificate case {name} in {subject}: {status} {reason}")
            rejected += 1
    # A re-serialized clean certificate must still pass, so the tamper
    # rejections above cannot be artifacts of re-serialization alone.
    roundtrip = json.dumps(
        json.loads(raw, parse_float=reject_number, parse_constant=reject_number),
        separators=(",", ":")).encode("ascii")
    demand(roundtrip != raw, "round-trip control made no edit")
    accepted = 0
    for subject in ENGINES:
        status, _ = checks[subject](roundtrip)
        demand(status == 0, f"round-trip control rejected in {subject}")
        accepted += 1
    return tampered, rejected, accepted


def crash_controls(sources, raw):
    locations = (("ranks = [ldl_rank(matrix)", "pivot = row[i]", "fours = list(combinations"),
                 ("rank_profile = tuple(bareiss(matrix)", "pivot = a[pivot_index][pivot_index]",
                  "fours = tuple(it.combinations"))
    classes = (OSError, ValueError, KeyError, ZeroDivisionError, TypeError, RuntimeError)
    crashes = 0
    crash_as_kill = 0
    for subject, sites in zip(ENGINES, locations):
        for index, error in enumerate(classes):
            source = sources[subject]
            target = sites[index % len(sites)]
            demand(source.count(target) == 1, f"crash injection site in {subject}")
            line_start = source.rfind("\n", 0, source.index(target)) + 1
            indent = source[line_start:source.index(target)]
            body = f'{indent}raise {error.__name__}("injected sentinel")\n'
            changed = source[:line_start] + body + source[line_start:]
            check = load_engine(changed, subject)
            try:
                status, _ = check(raw, pure=True)
            except error as observed:
                demand(type(observed) is error and observed.args == ("injected sentinel",),
                       f"wrong crash in {subject}")
                crashes += 1
            else:
                crash_as_kill += int(status == 2)
    demand(crashes == len(classes) * len(ENGINES) and crash_as_kill == 0, "crash classification")
    return crashes, crash_as_kill


def audit(payloads):
    for name in SCANNED:
        scan(payloads[name])
    scanner_checks = scan_controls()
    raw = payloads[CERTIFICATE]
    sources = {name: payloads[name].decode("utf-8") for name in ENGINES}
    checks = {name: load_engine(sources[name], name) for name in ENGINES}
    answers = []
    for name in ENGINES:
        status, answer = checks[name](raw)
        demand(status == 0, f"{name} rejected the original: {answer}")
        answers.append(answer)
    demand(answers[0] == answers[1], "the two exact calculations differ")
    semantic_count = semantic_mutants(sources, raw)
    tampered, certificate_count, roundtrip_count = certificate_mutants(checks, raw)
    crashes, crash_as_kill = crash_controls(sources, raw)
    return answers[0], {
        "semantic_mutants": semantic_count, "semantic_pairs": len(SEMANTIC),
        "certificate_mutants": tampered,
        "certificate_rejections": certificate_count,
        "certificate_roundtrip_accepts": roundtrip_count,
        "crash_controls": crashes, "crash_as_kill": crash_as_kill, "scanner_controls": scanner_checks,
    }


def main():
    if os.name != "posix" or sys.version_info < (3, 10):
        print("Python 3.10 or later on POSIX is required.", file=sys.stderr)
        return 2
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).parent)
    args = parser.parse_args()
    try:
        _, summary = audit(files_to_test(inventory_root(args.root)))
    except (AuditFailure, OSError) as error:
        print(f"REJECT {error}", file=sys.stderr)
        return 2
    print(json.dumps(summary, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
