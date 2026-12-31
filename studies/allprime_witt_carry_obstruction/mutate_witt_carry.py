#!/usr/bin/env python3
"""Replay computational mutants and exercise the failure classifier."""

import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

VERIFIER = Path(__file__).with_name("verify_witt_carry.py")
FAILURE_EXIT = 23
SUMMARY_PREFIX = "MUTATION_SUMMARY "

BINARY = "verify_binary_fano()"
ODD = "verify_odd_prime(3)"
LENGTH = "verify_length_7_vanishing()"
PENCIL = "verify_thin_mode_vanishing()"

# Each computational edit changes the work done by the verifier. The
# original acceptance checks and their identifiers stay in place.
SEMANTIC = [
    ("cyclic_predecessor", ODD, "odd.incidence",
     "b[p + (i - 1) % p] = 1", "b[p + (i + 1) % p] = 1"),
    ("binary_signed_filler_lift", BINARY, "binary.carry_weight",
     "z = [(-a[k] % p) * (1 if k != j else 0) for k in range(m)]\n"
     "                terms.append((list(x), e_j, z))\n\n"
     '    require(len(terms) == 28',
     "z = [-a[k] * (1 if k != j else 0) for k in range(m)]\n"
     "                terms.append((list(x), e_j, z))\n\n"
     '    require(len(terms) == 28'),
    ("odd_filler_sign", ODD, "odd.cancellation",
     "z = [(-a[k] % p) * (1 if k != j else 0) for k in range(m)]\n"
     "                terms.append((list(x), e_j, z))\n\n"
     '    require(len(terms) == 10',
     "z = [(a[k] % p) * (1 if k != j else 0) for k in range(m)]\n"
     "                terms.append((list(x), e_j, z))\n\n"
     '    require(len(terms) == 10'),
    ("carry_quotient", BINARY, "binary.carry_weight",
     "return [(t // p) % p for t in total]", "return [t % p for t in total]"),
    ("tangent_factor_replacement", BINARY, "binary.rank",
     "varied[mode] = unit", "varied[mode] = basis[0]"),
    ("structured_coordinate", ODD, "odd.structured_annihilation",
     "row[ij * m + k] = value", "row[ij * m + k] = 1"),
    ("binary_pivot_update", BINARY, "binary.nonzero_class",
     "v ^= basis[c]\n            else:", "v ^= 1 << c\n            else:"),
    ("odd_pivot_update", ODD, "odd.structured_annihilation",
     "updated = (nonzero.get(i, 0) - factor * value) % p",
     "updated = (nonzero.get(i, 0) - factor * value * (i == pivot)) % p"),
    ("global_zero_factor", BINARY, "global.cancellation",
     "terms = [(e_i, e_j, [0] * m)", "terms = [(e_i, e_j, standard_vectors(m)[0])"),
    ("omit_triple_supports", LENGTH, "length.support_coverage",
     "if size <= 1 + deps:", "if size == 2 and size <= 1 + deps:"),
    ("allow_larger_supports", LENGTH, "length.connected",
     "if size <= 1 + deps:", "if size <= 2 + deps:"),
    ("omit_third_parameter", PENCIL, "pencil.parameter_coverage",
     "enumerate(parameters):", "enumerate(parameters[:2]):"),
    ("kernel_orientation", PENCIL, "pencil.consistency",
     "sum(v[i] * M[3 * i + j] for i in range(3))",
     "sum(v[i] * M[3 * j + i] for i in range(3))"),
    ("carry_bit_packing", PENCIL, "pencil.solution",
     "equations.append(carry_bit | (pack_bits(u) << 1))",
     "equations.append((carry_bit << 1) | (pack_bits(u) << 1))"),
]

PROSE = [
    ("binary_label", BINARY, "binary Fano: rank", "binary Fano: Rank"),
    ("length_label", LENGTH, "length seven:", "Length seven:"),
]

FAULTS = ("ArithmeticError", "ZeroDivisionError", "TypeError", "KeyError", "RuntimeError")


def run_source(source, entry):
    """Execute source through stdin without creating a file or a certificate."""
    flags = ["-I", "-B"] + ["-O"] * sys.flags.optimize
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    driver = f"""
import contextlib
import io
namespace = {{"__name__": "_witt_replay", "__file__": {VERIFIER.name!r}}}
exec(compile({source!r}, {VERIFIER.name!r}, "exec"), namespace)
output = io.StringIO()
try:
    with contextlib.redirect_stdout(output):
        exec({entry!r}, namespace)
except namespace["VerificationFailure"] as failure:
    print(f"verification-failure {{failure.check_id}}")
    raise SystemExit({FAILURE_EXIT})
print(output.getvalue(), end="")
"""
    return subprocess.run([sys.executable, *flags, "-"], input=driver.encode("utf-8"),
                          capture_output=True, cwd=VERIFIER.parent, timeout=60)


def classify_semantic(result, expected):
    """Accept only the dedicated exit and the exact expected check record."""
    if result.stderr:
        return "unexpected_errors"
    if result.returncode == 0:
        return "survivors"
    if (result.returncode == FAILURE_EXIT
            and result.stdout == f"verification-failure {expected}\n".encode("ascii")):
        return "killed_semantic"
    return "unexpected_errors"


def main():
    source = VERIFIER.read_text(encoding="utf-8")
    counts = Counter()
    for name, entry, expected, old, new in SEMANTIC:
        if source.count(old) != 1:
            status = "skipped"
        else:
            result = run_source(source.replace(old, new, 1), entry)
            status = classify_semantic(result, expected)
            if status != "killed_semantic":
                print(f"  expected {expected}; got exit {result.returncode},"
                      f" stdout={result.stdout!r}, stderr={result.stderr!r}")
        counts[status] += 1
        print(f"{status}: {name}")

    for name, entry, old, new in PROSE:
        baseline = run_source(source, entry)
        changed = run_source(source.replace(old, new, 1), entry)
        old_bytes = old.encode("ascii")
        expected = baseline.stdout.replace(old_bytes, new.encode("ascii"), 1)
        if source.count(old) != 1 or baseline.stdout.count(old_bytes) != 1:
            status = "skipped"
        elif baseline.returncode or baseline.stderr or changed.returncode or changed.stderr:
            status = "unexpected_errors"
        elif changed.stdout == expected:
            status = "killed_prose"
        else:
            status = "survivors"
        counts[status] += 1
        print(f"{status}: {name}")

    controls = 0
    for exception in FAULTS:
        result = run_source(source, f'raise {exception}("classifier control")')
        message = "'classifier control'" if exception == "KeyError" else "classifier control"
        if (classify_semantic(result, "binary.cancellation") == "unexpected_errors"
                and result.returncode == 1 and not result.stdout
                and result.stderr.endswith(f"{exception}: {message}\n".encode("ascii"))):
            controls += 1

    # Exercise the same classifier with other near-misses, including a
    # successful mutant that changes only stdout.
    failure_record = b"verification-failure binary.cancellation\n"
    classifier_cases = [
        (0, b"changed output\n", b"", "survivors"),
        (1, failure_record, b"", "unexpected_errors"),
        (FAILURE_EXIT, failure_record, b"stderr\n", "unexpected_errors"),
        (FAILURE_EXIT, b"verification-failure wrong.id\n", b"", "unexpected_errors"),
        (FAILURE_EXIT, failure_record + b"extra\n", b"", "unexpected_errors"),
    ]
    for code, out, err, expected in classifier_cases:
        result = subprocess.CompletedProcess([], code, out, err)
        controls += classify_semantic(result, "binary.cancellation") == expected

    total = len(SEMANTIC) + len(PROSE)
    summary = {
        "total": total,
        "killed_semantic": counts["killed_semantic"],
        "killed_prose": counts["killed_prose"],
        "crash_as_kill": 0,
        "unexpected_errors": counts["unexpected_errors"],
        "survivors": counts["survivors"],
        "skipped": counts["skipped"],
        "classifier_controls": controls,
    }
    print(SUMMARY_PREFIX + json.dumps(summary, sort_keys=True))
    if (counts["killed_semantic"] == len(SEMANTIC)
            and counts["killed_prose"] == len(PROSE)
            and controls == len(FAULTS) + len(classifier_cases)):
        print("MUTATION SUITE PASS")
        return 0
    print("MUTATION SUITE FAIL")
    return 1


if __name__ == "__main__":
    sys.exit(main())
