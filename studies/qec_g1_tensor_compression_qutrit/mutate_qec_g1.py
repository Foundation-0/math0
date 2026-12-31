#!/usr/bin/env python3
"""Exercise mathematical source changes and file refusal paths."""

import argparse
import ast
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from itertools import product
import json
import os
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory, gettempdir
from unittest.mock import patch


# Each fault describes one mathematical change and a source edit for each engine.
# Probes return exact values before validation, so a digest change cannot count.
PAIRED_FAULTS = {
    "two-site alternating phase sign": ("qutrit phase", "samples",
        ("moment_matrix", "-2 * alternating(x, y)", "+2 * alternating(x, y)"),
        ("overlap_operator", "return matrix_product(q, adjoint(q, operators[a]), operators[b])",
         "return matrix_product(q, operators[b], adjoint(q, operators[a])) if q == 3 "
         "else matrix_product(q, adjoint(q, operators[a]), operators[b])")),
    "two-site Pauli phase suppressed": ("binary phase", "samples",
        ("moment_matrix", "pauli_phase(x, y) if q == 2",
         "(0 if len(words[0]) == 2 else pauli_phase(x, y)) if q == 2"),
        ("gram_entries", "overlap_operator(q, a, b, operators)",
         "operators[a ^ b] if q == 2 and len(words[0]) == 2 else overlap_operator(q, a, b, operators)")),
    "alternating form sign": ("qutrit phase", "samples",
        ("alternating", "a[1] * b[0] - a[0] * b[1]", "a[0] * b[1] - a[1] * b[0]"),
        ("gram_entries", "overlap_operator(q, a, b, operators)",
         "overlap_operator(q, a, b, operators) if q == 2 "
         "else matrix_product(q, operators[b], adjoint(q, operators[a]))")),
    "qutrit cycle negation": ("cycle", "local",
        ("cyclic", "-y % q", "y % q"),
        ("qutrit_transition", "(-y) % 3", "y % 3")),
    "qutrit cycle difference": ("cycle", "local",
        ("cyclic", "(x - y) % q", "(x + y) % q"),
        ("qutrit_transition", "(x - y) % 3", "(x + y) % 3")),
    "qutrit clock exponent": ("qutrit clock", "samples",
        ("phases", "2 * digit + shift", "(-2 if q == 3 else 2) * digit + shift"),
        ("operator", "multiplier * clock * j", "multiplier * clock * (j if q == 2 else -j)")),
    "Gram conjugation": ("qutrit phase", "samples",
        ("real_moment", "ea - eb - ec", "ea + eb - ec"),
        ("code_moment", "conjugate(q, second)", "second")),
    "Gram normalization": ("rank two Gram", "samples",
        ("real_moment", "rank ** 3", "rank ** 2"),
        ("code_moment", "rank ** 3", "rank ** 2")),
    "binary alphabet": ("orbits", "samples",
        ("orbit_polynomial", "l = alphabet_size(q)", "l = alphabet_size(q) - (q == 2)"),
        ("orbit_counts", "q ** 2 - 1", "q ** 2 - (2 if q == 2 else 1)")),
    "qutrit alphabet": ("orbits", "samples",
        ("orbit_polynomial", "l = alphabet_size(q)", "l = alphabet_size(q) - (q == 3)"),
        ("orbit_counts", "q ** 2 - 1", "q ** 2 - (2 if q == 3 else 1)")),
    "distinct orbit multiplicity": ("orbits", "samples",
        ("orbit_polynomial", "l * (l - 1)", "l * l"),
        ("orbit_counts", "nonnegative_power(nonzero - 1, different)", "nonnegative_power(nonzero, different)")),
    "equal orbit marker": ("markers", "samples",
        ("orbit", "sum(x == y and x != 0", "sum(x == y"),
        ("pair_marker", "x == y > 0", "x == y")),
    "joint orbit marker": ("markers", "samples",
        ("orbit", "x != 0 and y != 0", "x != 0 or y != 0"),
        ("pair_marker", "min(x, y) > 0", "max(x, y) > 0")),
    "orbit third weight": ("symmetry", "samples",
        ("symmetric_key", "i + j - t - p", "i + j - t + p"),
        ("sorted_triangle", "row + col - joint - identical", "row + col - joint + identical")),
    "qutrit odd entry": ("parity", "samples",
        ("allowed", "q == 3 or ", ""),
        ("keep_entry", " or q != 2", "")),
    "binary odd entry": ("parity", "duals",
        ("allowed", "(marker[2] - marker[3]) % 2 == 0", "True"),
        ("keep_entry", "distinct % 2 == 0", "True")),
    "contrast sign": ("tensor", "samples",
        ("tensor_polynomial", "Fraction(-1, l)", "Fraction(1, l)"),
        ("compression_coefficients", "nonnegative_power(-1, contrast_different)", "1")),
    "contrast multiplicity": ("tensor", "samples",
        ("tensor_polynomial", "power(contrast, a)", "power({}, a)"),
        ("compression_coefficients", "range(a + 1)", "range(1 - a)")),
    "paired sign": ("tensor", "samples",
        ("tensor_polynomial", "{(1, 1, 0, 0): -1}", "{(1, 1, 0, 0): 1}"),
        ("compression_coefficients", "nonnegative_power(-nonzero, empty)", "nonnegative_power(nonzero, empty)")),
    "paired site count": ("tensor", "samples",
        ("tensor_polynomial", "power(paired, k - a)", "power(paired, k - a + 1)"),
        ("compression_coefficients", "signed_pairs = k - a", "signed_pairs = k - a + 1")),
    "free site count": ("tensor", "samples",
        ("tensor_polynomial", "power(free, n + a - 2 * k)", "power(free, n + a - k)"),
        ("compression_coefficients", "unrestricted = n + a - 2 * k", "unrestricted = n + a - k")),
    "unequal term of H": ("tensor", "samples",
        ("tensor_polynomial", "Fraction(l - 1, l)", "Fraction(l, l)"),
        ("compression_coefficients", "different_choices = nonzero - 1", "different_choices = nonzero")),
    "equal term of H": ("tensor", "samples",
        ("tensor_polynomial", "xyh = {(1, 1, 1, 1): Fraction(1, l)",
         "xyh = {(1, 1, 1, 1): Fraction(2, l)"),
        ("compression_coefficients", "coefficient = Q(numerator,",
         "coefficient = Q(numerator * nonnegative_power(2, pair_equal + equal),")),
    "free left occupation": ("tensor", "samples",
        ("tensor_polynomial", "{(1, 0, 0, 0): 1,", "{(1, 0, 0, 0): 2,"),
        ("compression_coefficients", "coefficient = Q(numerator,",
         "coefficient = Q(numerator * nonnegative_power(2, left),")),
    "tensor alphabet denominator": ("tensor", "samples",
        ("tensor_polynomial", "l = alphabet_size(q)", "l = alphabet_size(q) + 1"),
        ("compression_coefficients", "nonzero = q ** 2 - 1", "nonzero = q ** 2")),
    "PSD pivot sign": ("psd", "psd_controls",
        ("schur_psd", "pivot < 0", "pivot <= 0"),
        ("integer_psd", "pivot < 0", "pivot <= 0")),
    "PSD zero row": ("psd", "psd_controls",
        ("schur_psd", " or (pivot == 0 and any(matrix[0]))", ""),
        ("integer_psd", "if any(matrix[i][i + 1:]):", "if any(matrix[i][i:i + 1]):")),
    "PSD Schur subtraction": ("psd", "psd_controls",
        ("schur_psd", "row[j] - row[0]", "row[j] + row[0]"),
        ("integer_psd", "- matrix[j][i] * matrix[i][k]", "+ matrix[j][i] * matrix[i][k]")),
    "dual annihilation predicate": ("dual test", "dual_controls",
        ("valid_dual", "residual == {(0, 0, 0, 0): constant}", "residual.get((0, 0, 0, 0)) == constant"),
        ("certificate_result", "if key != origin", "if key == (0, 0, 0, 1)")),
    "dual constant sign": ("dual test", "dual_controls",
        ("valid_dual", "constant < 0", "constant <= 1"),
        ("certificate_result", "expected < 0", "expected <= 1")),
    "dual row sum sign": ("dual residual", "duals",
        ("dual_data", "[0, i, i, 0] -= multiplier", "[0, i, i, 0] += multiplier"),
        ("binary_contradictions", "linear_value - weights", "linear_value + weights")),
    "dual matrix pairing": ("dual residual", "duals",
        ("add_dual_block", "+= coefficient * matrix", "-= coefficient * matrix"),
        ("binary_contradictions", "+= value * matrix", "-= value * matrix")),
    "MacWilliams sign": ("linear", "duals",
        ("enumerator_rows", "(1, -1), (1, 3)", "(1, 1), (1, 3)"),
        ("linear_table", 'j if label == "macwilliams"', '0 if label == "macwilliams"')),
    "shadow sign": ("linear", "duals",
        ("enumerator_rows", "(-1, 1), (1, 3)", "(1, -1), (1, 3)"),
        ("linear_table", "else i - j", "else j")),
}

ENGINES = {
    "primary": ("verify_qec_g1.py", "MathematicalFailure"),
    "oracle": ("independent_oracle.py", "InconsistentMath"),
}

# These changes must also violate the exact numerical witness in each engine.
PHASE_FAULTS = {"two-site alternating phase sign", "alternating form sign",
                "two-site Pauli phase suppressed"}


def function_edit(source, function, before, after):
    parsed = ast.parse(source)
    matches = [node for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name == function]
    if len(matches) != 1:
        raise RuntimeError(f"Missing mutation target {function}")
    definition = matches[0]
    lines = source.splitlines(keepends=True)
    start, end = definition.lineno - 1, definition.end_lineno
    selected = "".join(lines[start:end])
    if selected.count(before) != 1 or before == after:
        raise RuntimeError(f"Ambiguous mutation in {function}: {before}")
    return "".join(lines[:start]) + selected.replace(before, after) + "".join(lines[end:])


def load_source(source, path):
    scope = {"__file__": str(path), "__name__": "mutation_subject"}
    exec(compile(source, str(path), "exec"), scope)
    return scope


def observe_stage(scope, directory, stage, math_error):
    try:
        return "returned", scope["STAGES"][stage](directory)
    except Exception as error:
        if type(error) is scope[math_error]:
            return "mathematical failure", str(error)
        return "crash", type(error).__name__


def exception_controls(source, path, math_error):
    methods = {
        "MathematicalFailure": ("psd_controls", "dual_controls"),
        "InconsistentMath": ("elimination_tests", "contradiction_controls"),
    }
    results = {}
    for stage, function in zip(("psd_controls", "dual_controls"), methods[math_error]):
        marker = f"def {function}("
        signature = next(line for line in source.splitlines() if line.startswith(marker))
        for exception in (ValueError, TypeError, KeyError, RuntimeError,
                          ZeroDivisionError, IndexError, OSError):
            label = exception.__name__
            changed = function_edit(source, function, signature, signature + f"\n    raise {label}('injected')")
            scope = load_source(changed, path)
            results[f"{stage}: {label}"] = (label, observe_stage(scope, path.parent, stage, math_error))
    return results


def gram_probe(scope, primary, kind):
    if kind in ("qutrit phase", "qutrit clock"):
        q, n, name, rank = 3, 2, "entangled", 1
        pairs = [((1, 3), (3, 5)), ((1, 3), (6, 1))]
    elif kind == "binary phase":
        q, n, name, rank = 2, 2, "Bloch", 1
        pairs = [((1, 1), (2, 2)), ((1, 1), (1, 2))]
    else:
        q, n, name, rank = 2, 1, "coordinate", 2
        pairs = [((0,), (0,))]
    projectors = scope["sample_projectors" if primary else "test_subspaces"]
    projector = next(p for label, k, p in projectors(q, n) if (label, k) == (name, rank))
    words = tuple(product(range(q * q), repeat=n))
    moment = scope["moment_matrix" if primary else "gram_entries"]
    entries, means, *_ = moment(q, rank, words, projector)
    if kind == "qutrit clock":
        value = means[(1, 0)]
        if primary:
            counts = dict(value)
            return counts.get(0, 0), counts.get(1, 0)
        return value
    return [entries[pair] for pair in pairs]


def probe(scope, engine, kind, directory):
    primary = engine == "primary"
    if kind in ("qutrit phase", "qutrit clock", "binary phase", "rank two Gram"):
        return gram_probe(scope, primary, kind)
    if kind == "orbits":
        count = scope["orbit_polynomial" if primary else "orbit_counts"]
        return [count(q, 2, **({"check_total": False} if not primary else {})) for q in (2, 3)]
    if kind == "markers":
        mark = scope["orbit" if primary else "pair_marker"]
        return mark((0, 0, 1, 1), (0, 1, 0, 1))
    if kind == "symmetry":
        key = scope["symmetric_key" if primary else "sorted_triangle"]
        return key((1, 1, 1, 1))
    if kind == "cycle":
        cycle = scope["cyclic" if primary else "qutrit_transition"]
        return cycle((0, 1), (1, 0), 3) if primary else cycle((0, 1), (1, 0))
    if kind == "parity":
        keep = scope["allowed" if primary else "keep_entry"]
        return [keep(q, (1, 1, 1, 0)) for q in (2, 3)]
    if kind == "tensor":
        contraction = scope["tensor_polynomial" if primary else "compression_coefficients"]
        return [contraction(q, 3, a, k) for q in (2, 3) for a, k in ((0, 0), (0, 1), (1, 1))]
    if kind == "psd":
        psd = scope["schur_psd" if primary else "integer_psd"]
        return [psd(matrix) for matrix in ([[0]], [[0, 1], [1, 2]], [[1, 2], [2, 1]])]
    if kind == "dual test":
        predicate = scope["valid_dual" if primary else "certificate_result"]
        zero, off = (0, 0, 0, 0), (0, 1, 1, 0)
        return [predicate({zero: -1, off: 1}, -1), predicate({zero: 1}, 1)]
    if kind == "linear":
        rows = scope["enumerator_rows" if primary else "linear_table"]
        return rows(7, 1, 4)
    if kind != "dual residual":
        raise RuntimeError(f"Unknown mathematical probe {kind}")
    predicate = "valid_dual" if primary else "certificate_result"
    residuals = []

    def record_residual(vector, expected):
        residuals.append({key: value for key, value in vector.items() if value})
        return expected < 0

    with patch.dict(scope, {predicate: record_residual}):
        scope["STAGES"]["duals"](directory)
    return residuals


def file_state(path):
    stat_result = path.lstat()
    if path.is_symlink():
        return (stat_result.st_mode, stat_result.st_mtime_ns, path.readlink())
    return (stat_result.st_mode, stat_result.st_mtime_ns, path.read_bytes())


def refuse_noninteger(_token):
    raise ValueError("Mutation data must use integer JSON numbers")


def parse_json(raw):
    return json.loads(raw, parse_float=refuse_noninteger, parse_constant=refuse_noninteger)


def corrupt_file(root, filename, attack):
    target = root.joinpath(filename)
    if attack == "empty object":
        target.write_bytes(b"{}\n")
    elif attack == "null":
        target.write_bytes(b"null\n")
    elif attack == "changed value":
        data = parse_json(target.read_bytes())
        if filename == "CERTIFICATE.json":
            data["local"]["count"] += 1
        else:
            data[0]["constant"] = "-1"
        target.write_text(json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n", encoding="ascii")
    else:
        target.unlink()
        if attack == "symlink":
            backup = root.joinpath("backup.json")
            backup.write_bytes((root.joinpath("saved")).read_bytes())
            target.symlink_to(backup.name)
        elif attack == "dangling symlink":
            target.symlink_to("absent.json")
        elif attack != "missing":
            raise RuntimeError("Unknown file attack")


def file_refusals(root, filename, source, temp_base):
    count = 0
    names = ("CERTIFICATE.json", "BINARY_DUALS.json")
    for name in names:
        for attack in ("empty object", "null", "changed value", "symlink", "dangling symlink", "missing"):
            with TemporaryDirectory(dir=temp_base) as temporary:
                directory = Path(temporary)
                for item in names:
                    shutil.copy2(root.joinpath(item), directory.joinpath(item)).chmod(0o644)
                shutil.copy2(root.joinpath(name), directory.joinpath("saved")).chmod(0o644)
                corrupt_file(directory, name, attack)
                before = {p.name: file_state(p) for p in directory.iterdir()}
                path = directory.joinpath(filename)
                scope = load_source(source, path)
                modes = ([], ["--check"], ["--write"]) if filename == "verify_qec_g1.py" else ([], ["--check"])
                for mode in modes:
                    # The write mode can create a missing result from intact input.
                    if mode == ["--write"] and name == "CERTIFICATE.json" and attack == "missing":
                        continue
                    with patch.object(sys, "argv", [str(path), *mode]), redirect_stdout(StringIO()) as stdout, redirect_stderr(StringIO()) as stderr:
                        code = scope["main"]()
                    after = {p.name: file_state(p) for p in directory.iterdir()}
                    if (code != 3 or not stdout.getvalue().startswith("Certificate refused:")
                            or stderr.getvalue() or before != after):
                        raise RuntimeError(f"File refusal failed: {filename}, {name}, {attack}, {mode}")
                    count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.parse_args()
    root = Path(__file__).absolute().parent
    physical_root = root.resolve()
    for key in ("TMPDIR", "TEMP", "TMP"):
        location = os.environ.get(key)
        if location and Path(location).resolve().is_relative_to(physical_root):
            parser.exit(3, "Temporary directory must be outside the bundle\n")
    temp_base = Path(gettempdir()).resolve()
    if temp_base.is_relative_to(physical_root):
        parser.exit(3, "Temporary directory must be outside the bundle\n")

    sources, baselines, live = {}, {}, {}
    kinds = sorted({kind for kind, _, _, _ in PAIRED_FAULTS.values()})
    for engine, (filename, _) in ENGINES.items():
        path = root.joinpath(filename)
        sources[engine] = path.read_text(encoding="utf-8")
        scope = load_source(sources[engine], path)
        baselines[engine] = {stage: check(root) for stage, check in scope["STAGES"].items()}
        live[engine] = {kind: probe(scope, engine, kind, root) for kind in kinds}
    if baselines["primary"] != baselines["oracle"] or live["primary"] != live["oracle"]:
        raise RuntimeError("The live mathematical baselines disagree")

    kills, internal_kills, tamper = {}, {}, {}
    failures, crashes, evidence_mismatches = {}, {}, {}
    crash_as_kill = 0
    crash_controls = {}
    for index, (engine, (filename, math_error)) in enumerate(ENGINES.items()):
        other = "oracle" if engine == "primary" else "primary"
        path = root.joinpath(filename)
        source = sources[engine]
        kills[engine], internal_kills[engine] = {}, {}
        failures[engine], crashes[engine], evidence_mismatches[engine] = {}, {}, []
        for label, (kind, stage, *edits) in PAIRED_FAULTS.items():
            try:
                scope = load_source(function_edit(source, *edits[index]), path)
                status, value = observe_stage(scope, root, stage, math_error)
                if status == "crash":
                    crashes[engine][label] = value
                    continue
                if status == "mathematical failure":
                    internal_kills[engine][label] = value
                elif value != baselines[other][stage]:
                    evidence_mismatches[engine].append(label)
                actual = probe(scope, engine, kind, root)
                if actual == live[other][kind]:
                    failures[engine][label] = "exact probe agreed with the other engine"
                elif label in PHASE_FAULTS and (status, value) != (
                        "mathematical failure", "two-site Weyl phase witness"):
                    failures[engine][label] = "the two-site witness did not reject the fault"
                elif status != "mathematical failure":
                    failures[engine][label] = "the live stage passed its mathematical checks"
                else:
                    kills[engine][label] = kind
            except Exception as error:
                crashes[engine][label] = type(error).__name__

        crash_as_kill += len(kills[engine].keys() & crashes[engine].keys())
        controls = exception_controls(source, path, math_error)
        crash_as_kill += sum(status == "mathematical failure" for _, (status, _) in controls.values())
        crash_controls[engine] = sum(result == ("crash", label) for label, result in controls.values())
        if crash_controls[engine] != len(controls):
            failures[engine]["crash controls"] = "an injected exception was not classified as a crash"
        tamper[engine] = file_refusals(root, filename, source, temp_base)

    result = {"paired_faults": len(PAIRED_FAULTS), "source_logic_kills": kills,
              "internal_math_kills": internal_kills, "live_evidence_mismatches": evidence_mismatches,
              "certificate_tamper_refusals": tamper, "crash_as_kill": crash_as_kill,
              "crash_controls": crash_controls, "unexpected_crashes": crashes, "failures": failures}
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))
    success = (all(set(v) == PAIRED_FAULTS.keys() for v in kills.values())
               and not any(failures.values()) and not any(crashes.values()) and crash_as_kill == 0)
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
