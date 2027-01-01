"""Replay paired mathematical mutations, certificate tampering and crash controls."""

import argparse
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


ENGINES = {"primary": "verify_matroid_splitting.py", "oracle": "independent_oracle.py"}
PUBLIC = (*ENGINES.values(), "mutate_matroid_splitting.py", "verify_bundle.py",
          "README.md", "MANUSCRIPT.md", "CERTIFICATES.json", "BUNDLE_RECEIPT.json",
          "SHA256SUMS.txt")
PAIRS = (
    ("binary addition",
     ("total ^= value", "total |= value"),
     ("(a + b) % 2 for a, b in zip", "(a | b) for a, b in zip")),
    ("stored basis vector",
     ("basis[pivot] = vector", "basis[pivot] = 1 << (pivot - 1)"),
     ("word[pivot] = equation[free]", "word[pivot] = 1 - equation[free]")),
    ("flat independence",
     ("if len(space) == 1 << len(flat):", "if len(space) <= 1 << len(flat):"),
     ("if dimension(rank, support) == len(support):", "if dimension(rank, support) <= len(support):")),
    ("flat closure",
     ("space | {point ^ value for value in space}", "space | {point | value for value in space}"),
     ("if (functional & point).bit_count() % 2 == 0))", "if (functional & point).bit_count() % 2 != 0))")),
    ("even supports",
     ("if last <= prefix[-1]:", "if last <= prefix[-1] or size % 2 == 0:"),
     ("if any((equation & support).bit_count() % 2 for equation in checks):",
      "if size % 2 == 0 or any((equation & support).bit_count() % 2 for equation in checks):")),
    ("minimal dependent support",
     ("if all(mask & smaller != smaller for smaller in circuits):", "if mask:"),
     ("if not subword:", "if support:")),
    ("support filtration index",
     ("by_size[cursor][0] <= k + 1", "by_size[cursor][0] <= k"),
     ("for indices in weights[k + 1]:", "for indices in weights[k]:")),
    ("span dimension versus relation count",
     ("levels.append(point_count - len(basis))", "levels.append(point_count - cursor)"),
     ("        rows, pivots = reduce_rows(rows, width)\n        deficits.append(width - len(pivots))",
      "        relation_count = len(rows)\n        rows, pivots = reduce_rows(rows, width)\n        deficits.append(width - relation_count)")),
    ("positive part of score",
     ("max(0, threshold - deficit) for deficit", "threshold - deficit for deficit"),
     ("if value < cutoff)", "if value <= max(deficits))")),
    ("last layer excluded",
     ("for deficit in levels[:-1]", "for deficit in levels"),
     ("for value in deficits[:max(0, len(deficits) - 1)]", "for value in deficits")),
    ("affine short generators",
     ('{"projective": 3, "affine": 4}', '{"projective": 3, "affine": 3}'),
     ('else 4 if family == "affine" else', 'else 3 if family == "affine" else')),
    ("complement in right circuit",
     ("right = (support - summands) | {chord}", "right = (support | summands) | {chord}"),
     ("((circuit - terms[chord]) | {chord})", "((circuit | terms[chord]) | {chord})")),
    ("externality of chord",
     ("(ground & span.keys()) - support", "ground & span.keys()"),
     ("outside = span - circuit", "outside = span")),
    ("two deletions",
     ("for omitted in combinations(circuit, 2):", "for omitted in combinations(circuit, 1):"),
     ("for retained in combinations(word, len(word) - 2):", "for retained in combinations(word, len(word) - 1):")),
    ("maximum independent flat",
     ("key=lambda flat: (-len(flat), flat)", "key=lambda flat: (len(flat), flat)"),
     ("largest = max(map(len, independent))", "largest = min(map(len, independent))")),
    ("least flat at fixed dimension",
     ("key=lambda flat: (-len(flat), flat)", "key=lambda flat: (-len(flat), tuple(-point for point in flat))"),
     ("return min(flat for flat in independent if len(flat) == largest)",
      "return max(flat for flat in independent if len(flat) == largest)")),
    ("complete term enumeration",
     ("points[index] for index in prefix), -1", "points[index] for index in prefix[:-1]), -1"),
     ("for size in range(len(subset) + 1)", "for size in range(len(subset))")),
    ("prescribed chord coordinates",
     ("chord = parity_sum(circuit[:length])", "chord = parity_sum(circuit[:length - 1])"),
     ("left_entry = int(coordinate in left) + int(coordinate < split_at)",
      "left_entry = int(coordinate in left) + int(coordinate <= split_at)")),
    ("finite field dependency coefficients",
     ("(-inverse * (d * x - c * y)) % q", "(inverse * (d * x - c * y)) % q"),
     ("(x * i + y * j + k) % q == 0", "(-x * i + y * j + k) % q == 0")),
    ("geometric basis extensions",
     ("occupied = used - 1 if geometry", "occupied = used if geometry"),
     ("orderings *= len(extensions)", "orderings *= len(extensions) - 1")),
    ("affine circuit parity",
     ('geometry == "projective" or size % 2 == 0', 'geometry == "projective" or size % 2 != 0'),
     ('if family == "affine" and weight % 2:', 'if family == "affine" and weight % 2 == 0:')),
    ("maximum possible circuit size",
     ("min(rank + 1, last_size)", "min(rank, last_size)"),
     ("min(weight_limit, rank + 1)", "min(weight_limit, rank)")),
    ("invertible coordinate orbits",
     ("for row in (rotations, swaps, additions)", "for row in (rotations, swaps)"),
     ("if 0 <= b < rank]", "if 0 <= b < rank and a == b]")),
    ("nullity cutoff",
     ("phi_nullity=functional(levels, n - rank)", "phi_nullity=functional(levels, n)"),
     ('"phi_nullity": score(deficits, width - rank)', '"phi_nullity": score(deficits, width)')),
)

CRASHES = {
    "OSError": 'raise OSError("control")',
    "SyntaxError": 'raise SyntaxError("control")',
    "NameError": "unknown_control_name()",
    "TypeError": "len(7)",
    "ZeroDivisionError": "7 // 0",
    "ImportError": "from sys import absent_matroid_control_binding",
}


class GuardError(Exception):
    pass


class SuiteError(Exception):
    pass


class SuiteTimeout(Exception):
    pass


def confirm(condition, reason):
    if not condition:
        raise SuiteError(reason)


def guarded(raw, directory=False, optional=False):
    raw = os.fspath(raw)
    full = raw if os.path.isabs(raw) else os.path.join(os.getcwd(), raw)
    current = os.sep
    pieces = [part for part in full.split(os.sep) if part]
    try:
        mode = os.lstat(current).st_mode
        for coordinate, piece in enumerate(pieces):
            current = os.path.join(current, piece)
            final = coordinate == len(pieces) - 1
            try:
                mode = os.lstat(current).st_mode
            except FileNotFoundError:
                if final and optional:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise GuardError("symlink component")
            if not final and not stat.S_ISDIR(mode):
                raise GuardError("path ancestor is not a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("wrong path type")
        return Path(full).resolve(strict=True)
    except OSError as error:
        raise GuardError("cannot inspect path") from error


def locations(raw):
    invoked = guarded(__file__)
    raw = invoked.parent if raw is None else raw
    root = guarded(raw, directory=True)
    lexical_root = Path(os.path.abspath(raw))
    scratch = []
    for key in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(key)
        if value:
            candidate = guarded(value, directory=True)
            lexical = Path(os.path.abspath(value))
            if lexical.is_relative_to(lexical_root) or lexical.is_relative_to(root) or candidate.is_relative_to(root):
                raise GuardError("temporary directory inside root")
            scratch.append(candidate)
    for name in PUBLIC:
        guarded(root.joinpath(name), optional=True)
    for default in ("/dev/shm", "/tmp"):
        try:
            fallback = guarded(default, directory=True)
        except GuardError:
            continue
        if not fallback.is_relative_to(root):
            scratch.append(fallback)
    if not scratch:
        raise GuardError("no temporary directory outside root")
    return root, scratch[0]


def exact_token(text):
    raise SuiteError("noninteger JSON number")


def encode(report):
    return (json.dumps(report, sort_keys=True, indent=2) + "\n").encode("ascii")


def decode(raw):
    return json.loads(raw, parse_float=exact_token, parse_constant=exact_token)


def command(program, root, *args):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-" + "O" * sys.flags.optimize)
    for option in sys.warnoptions:
        flags.extend(("-W", option))
    return [sys.executable, *flags, str(program), "--root", str(root), *args]


def probe(program, root, *args, timeout=30):
    try:
        return subprocess.run(command(program, root, *args), capture_output=True,
                              check=False, timeout=timeout)
    except subprocess.TimeoutExpired as error:
        # subprocess.run kills and reaps the child before re-raising.
        raise SuiteTimeout(f"{program.name} exceeded {timeout} seconds") from error


def is_live_rejection(result, stage):
    prefix, status = {"math": (b"MATH_REJECT: ", 20),
                      "certificate": (b"CERTIFICATE_REJECT: ", 21)}[stage]
    return (result.returncode == status and not result.stderr
            and any(line.startswith(prefix) and len(line) > len(prefix)
                    for line in result.stdout.splitlines()))


def edit(text, original, replacement):
    confirm(text.count(original) == 1, f"mutation must target one source expression: {original}")
    return text.replace(original, replacement, 1)


def exercise_mutants(root, scratch, sources):
    rows = {}
    for engine, filename in ENGINES.items():
        clean = probe(root.joinpath(filename), root, "--pure-math", "--probes")
        confirm(clean.returncode == 0 and clean.stdout == b"MATH_OK\n" and not clean.stderr,
                f"clean mathematical probes failed for {engine}")
    for number, (label, primary, oracle) in enumerate(PAIRS, 1):
        results = {}
        for engine, change in zip(ENGINES, (primary, oracle)):
            program = scratch.joinpath(f"logic-{number}-{engine}.py")
            program.write_text(edit(sources[engine], *change), encoding="utf-8")
            response = probe(program, root, "--pure-math", "--probes")
            if is_live_rejection(response, "math"):
                results[engine] = {"outcome": "killed", "reason": response.stdout.decode().strip().split(": ", 1)[1]}
            elif response.returncode == 0 and response.stdout == b"MATH_OK\n" and not response.stderr:
                results[engine] = {"outcome": "survived"}
            else:
                results[engine] = {"outcome": "crashed", "status": response.returncode,
                                   "detail": response.stderr.decode().splitlines()[-1:]}
        rows[label] = results
    outcomes = [result["outcome"] for pair in rows.values() for result in pair.values()]
    return rows, {key: outcomes.count(value) for key, value in (
        ("semantic_kills", "killed"), ("semantic_survivors", "survived"), ("semantic_crashes", "crashed")
    )}


def certificate_inputs(raw, directory):
    paths = []

    def add(name, content, expected):
        path = directory.joinpath(f"{name}.json")
        path.write_bytes(content)
        paths.append((name, path, expected))

    add("round-trip", encode(decode(raw)), None)
    edits = (
        ("schema", ("schema",), 5, "schema"),
        ("subset-count", ("exhaustive", 2, "configurations"), 7, "exhaustive"),
        ("balanced-count", ("balanced_four", 0, 6), 454, "balanced_four"),
        ("pattern-count", ("chord_patterns",), 0, "chord_patterns"),
        ("flat-size", ("witnesses", "Fano", "s"), 2, "witnesses.Fano.s"),
        ("flat-witness", ("witnesses", "Fano", "maximum_flat", 0), 2, "witnesses.Fano.maximum_flat"),
        ("filtration", ("witnesses", "Fano", "b", 1), 4, "witnesses.Fano.b"),
        ("inequality", ("witnesses", "Fano", "phi"), 4, "witnesses.Fano.phi"),
        ("orbit-size", ("witnesses", "projective-6", "circuits", 4), 0, "witnesses.projective-6.circuits"),
        ("dual-columns", ("witnesses", "dual-Fano", "points", 0), 3, "witnesses.dual-Fano.points"),
        ("nonbinary-relation", ("nonbinary", "uniform-2-4", "triples", 0, 0), 0, "nonbinary.uniform-2-4.triples"),
        ("nonbinary-score", ("nonbinary", "uniform-2-6", "phi"), 2, "nonbinary.uniform-2-6.phi"),
        ("split-count", ("witnesses", "seeded-balanced-6", "two_deletions"), 0, "witnesses.seeded-balanced-6.two_deletions"),
    )
    for name, trail, bad, reason in edits:
        document = decode(raw)
        section = document
        for key in trail[:-1]:
            section = section[key]
        section[trail[-1]] = bad
        add(name, encode(document), reason)
    add("fractional-number", raw.replace(b'"schema": 1', b'"schema": 1.0'), "noninteger JSON number")
    add("nonfinite-number", raw.replace(b'"schema": 1', b'"schema": NaN'), "noninteger JSON number")
    add("duplicate-key", raw.replace(b'"schema": 1', b'"schema": 1,\n  "schema": 1'), "noncanonical certificate bytes")
    add("certificate-crlf", raw.replace(b"\n", b"\r\n"), "noncanonical certificate bytes")
    return paths


def exercise_certificates(root, scratch):
    actual = root.joinpath("CERTIFICATES.json")
    inputs = [("published", actual, None), *certificate_inputs(actual.read_bytes(), scratch)]
    flags = [item for _, path, _ in inputs for item in ("--certificate", str(path))]
    processes = {engine: subprocess.Popen(command(root.joinpath(script), root, *flags),
                                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                 for engine, script in ENGINES.items()}
    results = {name: {} for name, _, _ in inputs}
    for engine, process in processes.items():
        try:
            stdout, stderr = process.communicate(timeout=240)
        except subprocess.TimeoutExpired as error:
            process.kill()
            process.communicate()
            raise SuiteTimeout(f"certificate batch timed out for {engine}") from error
        lines = stdout.decode().splitlines()
        confirm(process.returncode == 21 and not stderr and len(lines) == len(inputs),
                f"certificate batch did not finish for {engine}: {stderr.decode()[-600:]}")
        for (name, _, reason), line in zip(inputs, lines):
            expected = "ACCEPT" if reason is None else f"CERTIFICATE_REJECT: {reason}"
            confirm(line == expected, f"{engine} certificate case {name}: {line}")
            results[name][engine] = line
    return results


def exercise_crashes(root, scratch, sources):
    report = {}
    crash_as_kill = 0
    for engine in ENGINES:
        math_header = "def probes():\n"
        certificate_header = {"primary": "def load_certificate(path):\n",
                              "oracle": "def read_certificate(path):\n"}[engine]
        certificate_function = {"primary": "load_certificate", "oracle": "read_certificate"}[engine]
        rows = {}
        for exception, fault in CRASHES.items():
            path = scratch.joinpath(f"math-crash-{engine}-{exception}.py")
            path.write_text(edit(sources[engine], math_header, math_header + "    " + fault + "\n"),
                            encoding="utf-8")
            result = probe(path, root, "--pure-math", "--probes")
            counted = is_live_rejection(result, "math")
            crash_as_kill += counted
            actual = result.stderr.decode().splitlines()[-1].split(":", 1)[0] if result.stderr else ""
            confirm(result.returncode == 1 and not result.stdout and actual == exception
                    and b"in probes" in result.stderr,
                    f"math crash control {engine}/{exception}: {actual}")
            rows[f"math-{exception}"] = {"exception": actual, "status": result.returncode,
                                         "counted_as_kill": counted}
            path = scratch.joinpath(f"certificate-crash-{engine}-{exception}.py")
            path.write_text(edit(sources[engine], certificate_header,
                                 certificate_header + "    " + fault + "\n"), encoding="utf-8")
            bypass = probe(path, root, "--pure-math", "--probes")
            result = probe(path, root, "--certificate", str(root.joinpath("CERTIFICATES.json")))
            actual = result.stderr.decode().splitlines()[-1].split(":", 1)[0] if result.stderr else ""
            counted = is_live_rejection(result, "certificate") or is_live_rejection(result, "math")
            crash_as_kill += counted
            confirm(result.returncode == 1 and not result.stdout and actual == exception
                    and f"in {certificate_function}".encode() in result.stderr,
                    f"certificate crash control {engine}/{exception}: {actual}")
            passed = bypass.returncode == 0 and bypass.stdout == b"MATH_OK\n" and not bypass.stderr
            confirm(passed, f"mathematical bypass of certificate crash for {engine}/{exception}")
            rows[f"certificate-{exception}"] = {"exception": actual, "status": result.returncode,
                                                "counted_as_kill": counted, "pure_math_bypass": passed}
        report[engine] = rows
    return report, crash_as_kill


def crash_accounting_self_check(root, scratch, sources):
    """Prove crash_as_kill can report nonzero and that the suite fails on it."""
    header = "def probes():\n"
    path = scratch.joinpath("accounting-control.py")
    path.write_text(edit(sources["primary"], header, header + "    " + CRASHES["OSError"] + "\n"),
                    encoding="utf-8")
    result = probe(path, root, "--pure-math", "--probes")
    confirm(result.returncode == 1 and result.stderr, "accounting control must crash")
    confirm(not is_live_rejection(result, "math"), "a bare crash must not read as a rejection")
    wrong_classifier_count = int(result.returncode != 0)
    confirm(wrong_classifier_count != 0, "crash_as_kill must be able to report nonzero")
    try:
        confirm(wrong_classifier_count == 0, "crash scored as a mathematical kill")
    except SuiteError:
        rejected = True
    else:
        rejected = False
    confirm(rejected, "the suite must fail when a crash is scored as a kill")
    return {"wrong_classifier_count": wrong_classifier_count, "suite_rejected": rejected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    args = parser.parse_args()
    try:
        root, scratch = locations(args.root)
        sources = {engine: guarded(root.joinpath(filename)).read_text(encoding="utf-8")
                   for engine, filename in ENGINES.items()}
        guarded(root.joinpath("CERTIFICATES.json"))
        with tempfile.TemporaryDirectory(prefix="matroid-mutations-", dir=scratch) as temporary:
            temp = guarded(temporary, directory=True)
            mutations, totals = exercise_mutants(root, temp, sources)
            crashes, misclassified = exercise_crashes(root, temp, sources)
            accounting = crash_accounting_self_check(root, temp, sources)
            confirm(totals["semantic_kills"] == 2 * len(PAIRS) and not misclassified,
                    f"unexpected mutation outcomes: {mutations}")
            certificates = exercise_certificates(root, temp)
        responses = [message for case in certificates.values() for message in case.values()]
        crash_rows = [name for engine in crashes.values() for name in engine]
        totals.update(semantic_pairs=len(mutations), semantic_mutants=sum(len(pair) for pair in mutations.values()),
                      certificate_cases=len(certificates) - 2,
                      certificate_rejections=sum(response.startswith("CERTIFICATE_REJECT: ") for response in responses),
                      certificate_acceptances=responses.count("ACCEPT"),
                      math_crash_controls=sum(name.startswith("math-") for name in crash_rows),
                      certificate_crash_controls=sum(name.startswith("certificate-") for name in crash_rows),
                      certificate_stage_bypasses=sum(item.get("pure_math_bypass", False) for engine in crashes.values()
                                                     for item in engine.values()),
                      crash_as_kill=misclassified)
        sys.stdout.buffer.write(encode(dict(counts=totals, mutations=mutations,
                                             certificates=certificates, crashes=crashes,
                                             crash_accounting=accounting)))
        return 0
    except SuiteTimeout as error:
        print(f"TIMEOUT: {error}")
        return 25
    except GuardError as error:
        print(f"GUARD_REJECT: {error}")
        return 22
    except SuiteError as error:
        print(f"SUITE_REJECT: {error}")
        return 23


if __name__ == "__main__":
    sys.exit(main())
