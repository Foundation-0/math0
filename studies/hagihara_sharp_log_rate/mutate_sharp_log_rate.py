#!/usr/bin/env python3
"""Exercise semantic refusals, certificate refusals, and crash controls."""
import sys

if sys.version_info < (3, 10):
    sys.exit("Python 3.10 or newer is required")

import argparse
import copy
import json
import os
from pathlib import Path
import re
import stat
import subprocess
from tempfile import TemporaryDirectory


PRIMARY = "verify_sharp_log_rate.py"
ORACLE = "independent_oracle.py"
CERT = "CERTIFICATES.json"

# Entries give the mutant name, the exact refusal label, and the source replacement.
PRIMARY_MUTANTS = (
    ("coefficient shift", "integer scale", "denominator = (n + 2) if j == 1 else (n + 2)**2",
     "denominator = (n + 3) if j == 1 else (n + 3)**2"),
    ("quadratic regime", "integer scale", "denominator = (n + 2) if j == 1 else (n + 2)**2",
     "denominator = (n + 2)"),
    ("relative b size", "integer scale", "b = a * F(1, 2)", "b = a * F(1, 3)"),
    ("Q coefficient", "integer scale", "return a, b, 1 - a - b", "return a, b, 1 - a"),
    ("g scale leading", "scaled difference operator",
     "return 3*g2 + 9*p*g1 + 27*q*g0", "return g2 + 9*p*g1 + 27*q*g0"),
    ("g scale middle", "scaled difference operator",
     "return 3*g2 + 9*p*g1 + 27*q*g0", "return 3*g2 + 3*p*g1 + 27*q*g0"),
    ("g scale trailing", "scaled difference operator",
     "return 3*g2 + 9*p*g1 + 27*q*g0", "return 3*g2 + 9*p*g1 + 9*q*g0"),
    ("first difference sign", "recurrence change of coordinates",
     "return g0, g0 - g1, g2", "return g0, g1 - g0, g2"),
    ("second difference middle", "recurrence change of coordinates",
     "g2 - 2*g1 + (1 - b)*g0", "g2 - g1 + (1 - b)*g0"),
    ("shifted functional subtraction", "recurrence change of coordinates", "(1 - b)*g0", "(1 + b)*g0"),
    ("coordinate inversion next", "coordinate reconstruction",
     "return x, x - y, (1 + b)*x", "return x, x + y, (1 + b)*x"),
    ("coordinate inversion curvature", "coordinate reconstruction",
     "(1 + b)*x - 2*y + z", "(1 + b)*x - 2*y - z"),
    ("forward first sign", "inverse action", "return x - y, y - z - b*x", "return x + y, y - z - b*x"),
    ("forward second sign", "inverse action", "return x - y, y - z - b*x", "return x - y, y + z - b*x"),
    ("forward omit b", "inverse action", "return x - y, y - z - b*x", "return x - y, y - z"),
    ("forward third sign", "inverse action", "y - z - b*x, z - a*x", "y - z - b*x, z + a*x"),
    ("inverse coordinate sum", "inverse action", "total = X + Y + Z", "total = X + Y"),
    ("inverse y sign", "inverse action", "c*(Y + Z) + (a + b)*total", "c*(Y - Z) + (a + b)*total"),
    ("inverse y coefficient", "inverse action", "c*(Y + Z) + (a + b)*total", "c*(Y + Z) + a*total"),
    ("inverse z coefficient", "inverse action", "c*Z + a*total", "c*Z + b*total"),
    ("inverse denominator", "negative Q", "F(value, c) for value in inverse_numerator",
     "F(value, 1) for value in inverse_numerator"),
    ("kernel lag", "kernel coefficient", "F(n - 2 - k, 2)*a", "F(n - 1 - k, 2)*a"),
    ("kernel a sign", "kernel coefficient", "(b - F(n - 2 - k, 2)*a)", "(b + F(n - 2 - k, 2)*a)"),
    ("tail linear weight", "finite tail telescoping",
     "return k - n + 1, (k - n + 1)", "return k - n, (k - n + 1)"),
    ("tail triangular weight", "weight sum", "(k - n + 1)*(k - n + 2)//2", "(k - n + 1)*(k - n)//2"),
    ("weighted curvature", "weighted functional", "F(z, h**2)", "F(z, h)"),
    ("weighted slope", "weighted functional", "F(y, h)", "F(y, h**2)"),
    ("fixed step sign", "weighted polynomial", "(1 - h)*(h**2*x + h*y + z)", "(1 + h)*(h**2*x + h*y + z)"),
    ("fixed b term", "weighted polynomial", "(h**3 - a - h*b)*x", "(h**3 - a)*x"),
    ("update lower extremum", "h-update lower extremum", "min(1, lo, lo**2)", "min(1, lo)"),
    ("update upper extremum", "h-update upper extremum", "max(1, hi, hi**2)", "max(1, hi)"),
    ("coordinate squeeze", "two-sided coordinate comparison",
     "return 1 + F(1, h) + F(1, h**2)", "return 1 + F(1, h)"),
    ("integral factor", "integral factors", "F(3, 3 - j)", "F(3, 3 + j)"),
    ("cube equality", "rate power", "if middle**3 <= target:", "if middle**3 < target:"),
    ("log range exponent", "logarithm integral bounds",
     "log_low = power*two_low - high", "log_low = (power+1)*two_low - high"),
)

ORACLE_MUTANTS = (
    ("companion coordinate shift", "companion conjugation", "[1-next_b, -2, 1]", "[1+next_b, -2, 1]"),
    ("inverse cofactor sign", "cofactor inverse",
     "(-1 if (row+column)%2 else 1)", "(1 if (row+column)%2 else -1)"),
    ("weighted slope", "weighted defect", "before = h*h*x+h*y+z", "before = h*h*x+y+z"),
    ("forward sum sign", "finite forward summation", "v = z-sum(", "v = z+sum("),
    ("backward sum count", "finite backward summation",
     "for j in range(i, last):", "for j in range(i+1, last):"),
    ("dyadic upper endpoint", "dyadic roots", "return Q(guess, ROOT_GRID), Q(guess+1, ROOT_GRID)",
     "return Q(guess, ROOT_GRID), Q(guess, ROOT_GRID)"),
    ("weighted interval correction", "weighted interval",
     "1-root_high-Q(a, 2*root_low)", "1-root_high+Q(a, 2*root_low)"),
    ("logarithm range exponent", "logarithm doubling", "return exponent*ln2[0]-upper, exponent*ln2[1]-lower",
     "return (exponent+1)*ln2[0]-upper, (exponent+1)*ln2[1]-lower"),
)


def canonical(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def certificate_mutants(raw):
    data = json.loads(raw)
    changes = (
        ("schema type", "certificate format", ("format",), True),
        ("fixed horizon", "certificate horizon", ("horizon",), 521),
        ("sample index", "sample certificates", ("samples", "1", 0, "n"), 9),
        ("lower rate", "sample certificates", ("samples", "1", 0, "rate", 0), 11019),
        ("upper rate", "sample certificates", ("samples", "2", 3, "rate", 1), 7286),
        ("weighted bound", "sample certificates", ("samples", "2", 0, "weighted", 1), 8211),
        ("unshifted increment", "boundary certificate", ("boundaries", "unshifted_increment"), "0"),
        ("inverse sign", "boundary certificate", ("boundaries", "negative_inverse", 0), "1"),
        ("probe coefficient", "probe coefficients", ("probe", "coefficients", 0, 0), "1/7"),
        ("inexact schema", "certificate format", ("format",), "1"),
    )
    for name, refusal, path, value in changes:
        edited = copy.deepcopy(data)
        parent = edited
        for item in path[:-1]:
            parent = parent[item]
        if type(parent[path[-1]]) is type(value) and parent[path[-1]] == value:
            raise RuntimeError("certificate mutation has no effect " + name)
        parent[path[-1]] = value
        yield name, refusal, canonical(edited)
    yield "noncanonical CRLF", "noncanonical JSON", raw.replace(b"\n", b"\r\n")
    yield "duplicate key", "noncanonical JSON", raw.replace(b'  "format": 1,', b'  "format": 1,\n  "format": 1,')
    yield "noninteger number", "noninteger JSON number", raw.replace(b'  "format": 1,', b'  "format": 1.0,')
    yield "unlisted claim", "certificate inventory", canonical({**data, "extra": 1})


CRASH_TYPES = ("ValueError", "TypeError", "KeyError", "RuntimeError", "ZeroDivisionError", "OSError")


def outcome(result, role):
    if result.returncode == 2 and not result.stderr:
        refusal = re.fullmatch(rb"REFUSED " + role.encode() + rb" ([^\r\n]+)\n", result.stdout)
        if refusal:
            return "refused", refusal[1].decode(errors="replace")
    if result.returncode == 0 and not result.stderr and re.fullmatch(
        rb"PASS " + role.encode() + rb" checks=[1-9][0-9]*\n", result.stdout
    ):
        return "accepted", None
    return "crash", None


def replace_once(source, old, new):
    if source.count(old) != 1 or old == new:
        raise RuntimeError("source mutation anchor " + old)
    return source.replace(old, new, 1)


def run(script, *args):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if sys.warnoptions == ["error"]:
        flags.extend(("-W", "error"))
    return subprocess.run([sys.executable, *flags, str(script), *map(str, args)],
                          capture_output=True, check=False, timeout=120)


def raw_verdict(result):
    return f"exit={result.returncode}; stdout={result.stdout!r}; stderr={result.stderr!r}"


def expect(result, role, label, refusal=None):
    wanted = ("accepted", None) if refusal is None else ("refused", refusal)
    actual = outcome(result, role)
    if actual != wanted:
        raise RuntimeError(f"{label} {role}: {actual}, expected {wanted}; {raw_verdict(result)}")


def exercise_crashes(engines):
    results = []
    for kind in CRASH_TYPES:
        injected = f'\n    raise {kind}("crash control")'
        for role, edited, source, args, anchor in engines:
            edited.write_text(replace_once(source, anchor, anchor + injected), encoding="utf-8")
            result = run(edited, *args)
            results.append((kind, role, result, outcome(result, role)[0]))

    crash_as_kill = sum(status == "refused" for _, _, _, status in results)
    crashes = 0
    errors = []
    for kind, role, result, status in results:
        expected_trace = f"{kind}: ".encode()
        if (status == "crash" and result.returncode == 1 and not result.stdout
                and result.stderr.startswith(b"Traceback (most recent call last):")
                and result.stderr.splitlines()[-1].startswith(expected_trace)):
            crashes += 1
        else:
            detail = "crash counted as a kill" if status == "refused" else "wrong crash classification"
            errors.append(f"{kind} {role}: {detail} ({status}); {raw_verdict(result)}")
    return {
        "crash_controls": len(CRASH_TYPES), "crash_processes": crashes,
        "crash_as_kill": crash_as_kill,
    }, errors


def exercise(root, temp, cert):
    # An explicitly missing certificate also exercises the primary mode's independence from disk.
    engines = (
        ("primary", PRIMARY, PRIMARY_MUTANTS,
         ("--check-math", "--certificate", temp.joinpath("absent.json")), "def algebra(checks):"),
        ("oracle", ORACLE, ORACLE_MUTANTS,
         ("--certificate", cert), "def companion_symbolics(audit):"),
    )
    report = {}
    crash_engines = []
    for role, filename, mutants, args, anchor in engines:
        script = root.joinpath(filename)
        source = script.read_text(encoding="utf-8")
        edited = temp.joinpath(filename)
        expect(run(script, *args), role, "baseline")
        kills = 0
        for name, refusal, old, new in mutants:
            edited.write_text(replace_once(source, old, new), encoding="utf-8")
            expect(run(edited, *args), role, name, refusal)
            kills += 1
        report[f"{role}_math_mutants"] = kills
        crash_engines.append((role, edited, source, args, anchor))

    bad_certificate = temp.joinpath(CERT)
    tampers = 0
    raw = cert.read_bytes()
    for name, refusal, modified in certificate_mutants(raw):
        if raw == modified:
            raise RuntimeError("certificate mutation has no effect " + name)
        bad_certificate.write_bytes(modified)
        expect(run(root.joinpath(PRIMARY), "--certificate", bad_certificate),
               "primary", name, "certificate bytes")
        expect(run(root.joinpath(ORACLE), "--certificate", bad_certificate), "oracle", name, refusal)
        tampers += 1

    report["certificate_mutants"] = tampers
    crash_report, errors = exercise_crashes(crash_engines)
    return {**report, **crash_report}, errors


def checked_root(path):
    candidate = path if path.is_absolute() else Path.cwd().joinpath(path)
    component = Path(candidate.anchor)
    for part in candidate.parts[1:]:
        component = component.joinpath(part)
        info = os.lstat(component)
        if stat.S_ISLNK(info.st_mode):
            raise RuntimeError("symlinked root path")
        if not stat.S_ISDIR(info.st_mode):
            raise RuntimeError("root path must be a directory")
    return candidate.resolve(strict=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).parent)
    parser.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    try:
        root = checked_root(args.root)
        temporary = Path(os.environ.get("TMPDIR", "/tmp")).resolve(strict=True)
        if temporary == root or root in temporary.parents:
            raise RuntimeError("TMPDIR must be outside the bundle")
        with TemporaryDirectory(prefix="sharp-rate-mutations-", dir=temporary) as folder:
            report, errors = exercise(root, Path(folder), args.certificate or root.joinpath(CERT))
    except (OSError, RuntimeError, subprocess.TimeoutExpired) as error:
        print(f"REFUSED mutation: {error}", file=sys.stderr)
        return 2
    summary = " ".join(f"{key}={value}" for key, value in report.items())
    if errors:
        print("REFUSED mutation " + summary, file=sys.stderr)
        for detail in errors:
            print(detail, file=sys.stderr)
        return 2
    print("PASS mutation " + summary)
    return 0


if __name__ == "__main__":
    sys.exit(main())
