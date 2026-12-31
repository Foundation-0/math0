"""Exercise both mathematical checkers with semantic changes and crash controls."""

import argparse
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile


CHECKERS = ("verify_fmm_obstructions.py", "independent_oracle.py")
FILES = (
    "README.md", "MANUSCRIPT.md", *CHECKERS, "mutate_fmm_obstructions.py", "verify_bundle.py",
    "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt",
)

# Each row specifies the same change in meaning for two independent implementations.
# The error text ties the rejection to a particular mathematical check.
PAIRS = (
    ("I", "transpose the third-mode output index encoding",
     ("b % 4 == c // 4 and c % 4 == a // 4",
      "b % 4 == c % 4 and c // 4 == a // 4", "scaled matrix multiplication identity"),
     ("4 * c + a) for a, b, c", "4 * a + c) for a, b, c", "sparse multiplication sum")),
    ("I", "invert the integrality classification criterion",
     ("if all(value % 4 == 0 for value in numerators):",
      "if not all(value % 4 == 0 for value in numerators):", "partition by outer-product integrality"),
     ("is_integral = content % 4 == 0",
      "is_integral = content % 4 != 0", "term-content partition")),
    ("I", "reuse a third factor within a pair",
     ("crossed = trace_two(block(a, a, b), block(b, b, a))",
      "crossed = trace_two(block(a, a, b), block(b, b, b))", "number of six-factor witnesses"),
     ("second = vwu(b, right, a)", "second = vwu(b, left, a)", "unique half-integer pair trace")),
    ("I", "use blocked vertices as free vertices",
     ("free = sorted(set(a_all) - set(blocked))", "free = sorted(blocked)", "forbidden nine-factor triples"),
     ("free = sorted(set(part_a).difference(blocked))", "free = blocked[:]", "obstructed triple counts")),
    ("I", "discard one of the two cyclic orders",
     ("for first, second, third in ((i, j, k), (i, k, j)):",
      "for first, second, third in ((i, j, k),):", "forbidden nine-factor triples"),
     ("for u_order in ((x, y, z), (y, x, z)):",
      "for u_order in ((x, y, z),):", "obstructed triple counts")),
    ("I", "tie the second and third assignment permutations",
     ("for d, e, f in orders:", "for d, e, f in ((a, b, c),):", "forbidden nine-factor triples"),
     ("for vs, ws in product(assignments, repeat=2):",
      "for vs, ws in zip(assignments, assignments):", "obstructed triple counts")),
    ("I", "ignore singleton exclusions on first-group vertices",
     ("if singleton.bit_count() == 1:", "if singleton.bit_count() == 0:", "mixed subset sizes"),
     ("not (a_mask & a_exclusions[b_mask])", "not (a_mask & a_exclusions[0])",
      "most surviving terms by component")),
    ("II", "swap two core indices in the projection",
     ("remainder[select[0][i], select[1][j], select[2][k]]",
      "remainder[select[0][j], select[1][i], select[2][k]]", "selected core entries"),
     ("tensor[select[0][i], select[1][j], select[2][k]]",
      "tensor[select[0][j], select[1][i], select[2][k]]", "coordinate projection")),
    ("II", "use coordinatewise union in a binary linear map",
     ("tuple(a ^ b for a, b in zip(existing, packed))",
      "tuple(a | b for a, b in zip(existing, packed))", "explicit seven-slice lower bound"),
     ("image ^ column for image in evaluation", "image | column for image in evaluation",
      "seven specified invertible slices")),
    ("II", "require nonzero restriction on only one tight subspace",
     ("if all(any(vector_parity(a, x) for x in space) for space in spaces)]",
      "if any(any(vector_parity(a, x) for x in space) for space in spaces)]", "tight-slice geometry"),
     ("if not any(\n        all(paired[a][x] == 0", "if not all(\n        all(paired[a][x] == 0",
      "rank equality geometry")),
    ("II", "replace inverse action by a forward or reduced action",
     ("vector_parity(row >> 8, b) << i", "vector_parity(row & 255, b) << i", "binary inverse product"),
     ("inverse = dict(zip(evaluation, range(256)))", "inverse = dict(enumerate(evaluation))",
      "inverse action")),
    ("II", "impose diagonal conditions on inactive slices",
     ("if vector_parity(a, x)]", "if not vector_parity(a, x)]", "eligible rank-14 factors"),
     ("if paired[a][x]]", "if not paired[a][x]]", "affine candidate count and span")),
    ("II", "require the diagonal condition to equal zero instead of one",
     ("vector_parity(c, y) << c", "(vector_parity(c, y) ^ 1) << c", "eligible rank-14 factors"),
     ("solve_affine((action[b] for action in active), 1)",
      "solve_affine((action[b] for action in active), 0)", "affine candidate count and span")),
    ("II", "weaken the annihilator from a joint to an individual condition",
     ("if all(not vector_parity(a, x) for a, _ in passing)]",
      "if any(not vector_parity(a, x) for a, _ in passing)]", "common annihilator"),
     ("if not any(paired[x][v] for v in linear_span)]",
      "if not all(paired[x][v] for v in linear_span)]", "annihilator of first-factor span")),
)

TAMPERS = (
    ("orbit", "pair_witnesses"), ("orbit", "mixed_cap"),
    ("orbit", "components", 0, "forbidden", 0),
    ("orbit", "components", 1, "noninteger_words", 1),
    ("orbit", "components", 0, "trace_residues", 1, 32),
    ("orbit", "components", 1, "profiles", 0, 2),
    ("core", "target"), ("core", "target_rows", 0),
    ("core", "spaces", 0, 0), ("core", "invertible", 0),
    ("core", "eligible_a", 0), ("core", "passing", 0, 1),
    ("core", "annihilator", 0), ("core", "lower_bound"),
)

CRASHES = {
    "OSError": "os.read(-1, 1)",
    "ValueError": "int('')",
    "TypeError": "len(1)",
    "KeyError": "{}['missing_control_key']",
    "IndexError": "[][0]",
    "RuntimeError": "raise RuntimeError('control')",
}


class PathRejected(Exception):
    pass


def reject_json_float(token):
    raise ValueError("non-integer JSON number")


def verified_path(raw, *, directory=False, missing=False):
    name = os.fspath(raw)
    if not os.path.isabs(name):
        name = os.path.join(os.getcwd(), name)
    pieces = list(filter(None, name.split(os.sep)))
    current = os.sep
    try:
        mode = os.lstat(current).st_mode
        for index, piece in enumerate(pieces):
            current = os.path.join(current, piece)
            try:
                mode = os.lstat(current).st_mode
            except FileNotFoundError:
                if missing and index == len(pieces) - 1:
                    return None
                raise
            if stat.S_ISLNK(mode):
                raise PathRejected("symlink path component")
            if index < len(pieces) - 1 and not stat.S_ISDIR(mode):
                raise PathRejected("path ancestor must be a directory")
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise PathRejected("unexpected path type")
        return Path(name).resolve(strict=True)
    except OSError as failure:
        raise PathRejected("unavailable path") from failure


def locations(raw):
    program = verified_path(__file__)
    raw = program.parent if raw is None else raw
    root = verified_path(raw, directory=True)
    lexical = Path(os.path.abspath(raw))
    temporary = []
    for key in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(key)
        if not value:
            continue
        if Path(os.path.abspath(value)).is_relative_to(lexical):
            raise PathRejected("temp path inside root")
        resolved = verified_path(value, directory=True)
        if resolved.is_relative_to(root):
            raise PathRejected("temp path inside root")
        temporary.append(resolved)
    for name in FILES:
        verified_path(root.joinpath(name), missing=name in FILES[-2:])
    if temporary:
        return root, temporary[0]
    for candidate in ("/dev/shm", "/tmp"):
        try:
            outside = verified_path(candidate, directory=True)
        except PathRejected:
            continue
        if not outside.is_relative_to(root):
            return root, outside
    raise PathRejected("no verified temporary directory outside root")


def invoke(script, root, flags):
    optimize = ["-" + "O" * sys.flags.optimize] if sys.flags.optimize else []
    return subprocess.run(
        [sys.executable, "-I", *optimize, "-B", "-W", "error", os.fspath(script),
         "--root", os.fspath(root), *flags],
        capture_output=True, timeout=30, check=False,
    )


def edit(source, before, after):
    if source.count(before) != 1:
        raise ValueError("source mutation requires exactly one matching expression")
    return source.replace(before, after, 1)


def math_kill(result):
    return (result.returncode == 2 and not result.stdout
            and result.stderr.startswith(b"MATH_FAILURE ")
            and len(result.stderr.splitlines()) == 1)


def certificate_refusal(result, amount):
    return (result.returncode == 3 and not result.stderr and result.stdout.splitlines() ==
            [f"CERTIFICATE_REFUSED {i}".encode("ascii") for i in range(amount)])


def crash_name(result):
    if result.returncode != 1 or result.stdout or not result.stderr:
        return None
    last = result.stderr.splitlines()[-1]
    return last.partition(b":")[0].decode("ascii", errors="replace")


def mutate(root, work):
    originals = [root.joinpath(name).read_text(encoding="utf-8") for name in CHECKERS]
    programs = [work.joinpath(name) for name in CHECKERS]
    killed, failures = 0, []
    crash_as_kill = 0
    source_crashes = 0
    for part, label, *changes in PAIRS:
        for script, original, (before, after, expected) in zip(programs, originals, changes):
            script.write_text(edit(original, before, after), encoding="utf-8")
            result = invoke(script, root, ["--pure-math", "--part", part])
            if math_kill(result) and result.stderr == f"MATH_FAILURE {expected}\n".encode("ascii"):
                killed += 1
            else:
                if crash_name(result) in CRASHES:
                    source_crashes += 1
                failures.append(f"{script.name} / {label}: {result.returncode} {result.stderr!r}")
    if failures:
        raise ValueError("\n".join(failures))

    certified = root.joinpath("CERTIFICATES.json")
    cert_text = certified.read_text(encoding="ascii")
    cert_args = []
    for i, keys in enumerate(TAMPERS):
        data = json.loads(cert_text, parse_float=reject_json_float)
        record = data
        for key in keys[:-1]:
            record = record[key]
        record[keys[-1]] ^= 1
        path = work.joinpath(f"tamper-{i}.json")
        path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="ascii")
        cert_args.extend(("--certificate", str(path)))
    cert_args.extend(("--certificate", str(certified)))

    certificate_rejections = 0
    math_crashes = 0
    cert_crashes = 0
    cert_stage_bypasses = 0
    math_stages = ("def load_tables(root):", "def input_tables(directory):")
    cert_stages = ("def read_certificate(path, report):", "def certificate_agrees(path, computed):")
    kill_markers = ("raise MathFailure('selfcheck')", "raise InvalidArgument('selfcheck')")
    for index, (script, original) in enumerate(zip(programs, originals)):
        result = invoke(root.joinpath(script.name), root, cert_args)
        if not certificate_refusal(result, len(TAMPERS)):
            raise ValueError(f"{script.name} certificate control failed: {result.stderr!r}")
        certificate_rejections += len(TAMPERS)

        for exception, statement in CRASHES.items():
            marker = math_stages[index]
            script.write_text(edit(original, marker, marker + "\n    " + statement),
                              encoding="utf-8")
            result = invoke(script, root, ["--pure-math", "--part", "II"])
            crash_as_kill += int(math_kill(result) or certificate_refusal(result, 1))
            in_math_stage = marker.split("(")[0].split()[1].encode("ascii")
            diagnosed = (crash_name(result) == exception and
                         b"in " + in_math_stage in result.stderr)
            if not diagnosed:
                raise ValueError(f"{script.name} {exception} math control: {result.stderr!r}")
            math_crashes += 1

        for exception, statement in CRASHES.items():
            marker = cert_stages[index]
            script.write_text(edit(original, marker, marker + "\n    " + statement),
                              encoding="utf-8")
            result = invoke(script, root, [])
            crash_as_kill += int(math_kill(result) or certificate_refusal(result, 1))
            in_cert_stage = marker.split("(")[0].split()[1].encode("ascii")
            if crash_name(result) != exception or b"in " + in_cert_stage not in result.stderr:
                raise ValueError(f"{script.name} {exception} cert control: {result.stderr!r}")
            cert_crashes += 1

        bypass = invoke(root.joinpath(script.name), root, ["--pure-math"])
        if bypass.returncode != 0 or bypass.stderr or bypass.stdout != cert_text.encode("ascii"):
            raise ValueError(f"{script.name} certificate stage ran during pure mathematics")
        cert_stage_bypasses += 1

    crash_selfcheck = 0
    for index, original in enumerate(originals):
        marker = math_stages[index]
        trojan = edit(original, marker, marker + "\n    " + kill_markers[index])
        script = programs[index]
        script.write_text(trojan, encoding="utf-8")
        result = invoke(script, root, ["--pure-math", "--part", "II"])
        crash_selfcheck += int(math_kill(result) or certificate_refusal(result, 1))
        script.write_text(original, encoding="utf-8")
    if crash_selfcheck != len(originals):
        raise ValueError("crash-as-kill self-check failed to detect simulated kill")

    return dict(semantic_pairs=len(PAIRS), semantic_mutants=2 * len(PAIRS), semantic_kills=killed,
                semantic_survivors=2 * len(PAIRS) - killed, semantic_crashes=source_crashes,
                certificate_cases=len(TAMPERS), certificate_rejections=certificate_rejections,
                math_crash_controls=math_crashes, certificate_crash_controls=cert_crashes,
                certificate_stage_bypasses=cert_stage_bypasses, crash_as_kill=crash_as_kill,
                crash_selfcheck=crash_selfcheck)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root")
    arguments = parser.parse_args()
    try:
        root, outside = locations(arguments.root)
    except PathRejected as error:
        print("GUARD_FAILURE", error, file=sys.stderr)
        return 4
    with tempfile.TemporaryDirectory(prefix="fmm-mutations-", dir=outside) as scratch:
        report = mutate(root, Path(scratch))
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
