"""Paired semantic mutants, damaged certificates and crash controls.

Every mathematical fault is injected into both engines at the same
semantic point and must be rejected with the expected reason. Injected
exceptions must classify as crashes, never as kills, so crash_as_kill
stays zero; the falsified scoring proves the classifier discriminates.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

ENGINES = ("verify_shtuka_bridge.py", "independent_oracle.py")
FILES = ("README.md", "MANUSCRIPT.md", "verify_shtuka_bridge.py",
         "independent_oracle.py", "mutate_shtuka_bridge.py", "verify_bundle.py",
         "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")

PAIRS = (
    ("leg order reversed",
     ("for perm in permutations_of(legs[index]):",
      "for perm in permutations_of(legs[len(legs) - 1 - index]):",
      "balanced control realizable"),
     ("for perm in all_orderings(legs[index]):",
      "for perm in all_orderings(legs[len(legs) - 1 - index]):",
      "balanced control realizable")),
    ("nonnegativity constraint dropped",
     ("def nonnegative(state):\n    return all(c >= 0 for c in state)",
      "def nonnegative(state):\n    return True",
      "balanced sequence A impossible"),
     ("def admissible(state):\n    return min(state) >= 0",
      "def admissible(state):\n    return True",
      "balanced sequence A impossible")),
    ("delta profile uses absolute values",
     ("deltas = [sum(leg) for leg in legs]",
      "deltas = [sum(abs(v) for v in leg) for leg in legs]",
      "control delta profile"),
     ("deltas = [sum(leg) for leg in legs]",
      "deltas = [sum(abs(v) for v in leg) for leg in legs]",
      "control delta profile")),
    ("discriminant term sign flipped",
     ("disc = a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c - 27 * c * c + 18 * a * b * c",
      "disc = a * a * b * b - 4 * b ** 3 - 4 * a ** 3 * c + 27 * c * c + 18 * a * b * c",
      "cubic discriminant"),
     ("return -resultant",
      "return resultant",
      "cubic discriminant")),
    ("legendre symbol inverted",
     ("legendre = [(-311) % p in square_residues(p) for p in (3, 5, 7, 11)]",
      "legendre = [(-311) % p not in square_residues(p) for p in (3, 5, 7, 11)]",
      "legendre symbols of -311"),
     ("legendre = [euler_criterion(-311, p) for p in (3, 5, 7, 11)]",
      "legendre = [not euler_criterion(-311, p) for p in (3, 5, 7, 11)]",
      "legendre symbols of -311")),
    ("witness product commuted",
     ("def group_section():\n    t = mat2(R_MAT, S_MAT)",
      "def group_section():\n    t = mat2(S_MAT, R_MAT)",
      "noncommuting witnesses"),
     ("def group_evidence():\n    t = mmul(RM, SM)",
      "def group_evidence():\n    t = mmul(SM, RM)",
      "noncommuting witnesses")),
    ("gram entry uses squared input",
     ("gram = [[trace(mul(x, y)) % q for y in basis] for x in basis]",
      "gram = [[trace(mul(x, x)) % q for y in basis] for x in basis]",
      "matrix algebra perfect pairing"),
     ("gram = [[trace(mul(x, y)) % q for y in basis] for x in basis]",
      "gram = [[trace(mul(x, x)) % q for y in basis] for x in basis]",
      "matrix algebra perfect pairing")),
    ("unit moved out of the short part",
     ("flag_check(13, base_vectors(8), crossed, trace8, unit8, \"matrix algebra\")",
      "flag_check(13, base_vectors(8), crossed, trace8, (0, 0, 0, 0, 1, 0, 0, 0), \"matrix algebra\")",
      "matrix algebra unit in short part"),
     ("flag_probe(13, basis8, cross_mul, trace8, unit8, \"matrix algebra\", flat_cross)",
      "flag_probe(13, basis8, cross_mul, trace8, (ZERO2, nest((1, 0, 0, 0))), \"matrix algebra\", flat_cross)",
      "matrix algebra unit in short part")),
    ("root count range extended",
     ("roots = [sum(1 for x in range(p) if (x ** 3 + a * x * x + b * x + c) % p == 0)",
      "roots = [sum(1 for x in range(p + 1) if (x ** 3 + a * x * x + b * x + c) % p == 0)",
      "cubic root counts"),
     ("roots = [len([x for x in range(p) if horner(x, a, b, c) % p == 0]) for p in PRIMES]",
      "roots = [len([x for x in range(p + 1) if horner(x, a, b, c) % p == 0]) for p in PRIMES]",
      "cubic root counts")),
    ("tensor weight shifted",
     ("return [a + b for a in subs for b in WEIGHTS]",
      "return [a + b + 1 for a in subs for b in WEIGHTS]",
      "tensor counts power two"),
     ("table = [prefix + (w,) for prefix in table for w in BASE_WEIGHTS]",
      "table = [prefix + (w + 1,) for prefix in table for w in BASE_WEIGHTS]",
      "tensor counts power one")),
    ("schedule length halved",
     ("m = 2 * ((R + n - 1) // n)",
      "m = (R + n - 1) // n",
      "schedule minimality at R=2 n=1"),
     ("m = 2 * -(-R // n)",
      "m = -(-R // n)",
      "schedule minimality at R=2 n=1")),
    ("interpolation constant wrong",
     ("out = tuple(7 * (p + t * m) % 13",
      "out = tuple(6 * (p + t * m) % 13",
      "crt interpolation"),
     ("inv2 = pow(2, -1, 13)",
      "inv2 = pow(2, -1, 13) + 1",
      "inverse of two mod 13")),
    ("shortness test inverted",
     ("if short and UNIT_ELEMENT not in space:",
      "if short and UNIT_ELEMENT in space:",
      "both tests select the unit line"),
     ("if short and (1, 0) not in space:",
      "if short and (1, 0) in space:",
      "both tests select the unit line")),
    ("isotropy modulus changed",
     ("isotropy = all(trace(mul(x, y)) % q == 0 for x in short for y in short)",
      "isotropy = all(trace(mul(x, y)) % q == 1 for x in short for y in short)",
      "matrix algebra short isotropy"),
     ("isotropy = all(trace(mul(x, y)) % q == 0 for x in short for y in short)",
      "isotropy = all(trace(mul(x, y)) % q == 1 for x in short for y in short)",
      "matrix algebra short isotropy")),
)

STAGE_ANCHORS = (
    ("def run_math():", "def evaluate():"),
    ("def verify_certificate(path, expected):", "def read_certificate(file, evidence):"),
)
EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError",
              "RuntimeError", "SyntaxError")
MATH_TRACE = b"STAGE math\n"
CERT_TRACE = b"STAGE math\nSTAGE certificate\n"


class GuardError(RuntimeError):
    pass


class AuditError(RuntimeError):
    pass


class ChildCrash(RuntimeError):
    pass


class ChildTimeout(RuntimeError):
    pass


def insist(condition, message):
    if not condition:
        raise AuditError(message)


def inspect(value, final_directory):
    unresolved = Path(value)
    if not unresolved.is_absolute():
        unresolved = Path.cwd().joinpath(unresolved)
    nodes = (*reversed(unresolved.parents), unresolved)
    for node in nodes:
        mode = os.lstat(node).st_mode
        directory = node != unresolved or final_directory
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("nonregular path component")
    return unresolved


def root_of(value):
    inspect(__file__, False)
    root = inspect(value, True)
    if set(os.listdir(root)) != set(FILES):
        raise GuardError("wrong file inventory")
    for name in FILES:
        inspect(root.joinpath(name), False)
    return root


def temporary_base(root):
    resolved = Path(os.path.realpath(root))
    base = None
    for key in ("TMPDIR", "TEMP", "TMP"):
        value = os.environ.get(key)
        if value:
            candidate = Path(os.path.realpath(value))
            if candidate == resolved or resolved in candidate.parents:
                raise GuardError("temporary path inside bundle")
            if base is None:
                base = candidate
    if base is None:
        base = Path(os.sep).joinpath("tmp")
    base = Path(os.path.realpath(base))
    if base == resolved or resolved in base.parents:
        raise GuardError("temporary base inside bundle")
    return inspect(base, True)


def run_engine(engine, root, math_only=False):
    command = [sys.executable, "-I", "-B"]
    if sys.flags.optimize:
        command.append("-O")
    for warning in sys.warnoptions:
        command.extend(("-W", warning))
    command.extend((str(root.joinpath(engine)), "--root", str(root), "--trace-stage"))
    if math_only:
        command.append("--math-only")
    try:
        outcome = subprocess.run(command, cwd=root, capture_output=True,
                                 timeout=120, check=False)
    except subprocess.TimeoutExpired as error:
        raise ChildTimeout("engine exceeded 120 seconds") from error
    return outcome.returncode, outcome.stdout, outcome.stderr


def replace_once(source, before, after):
    insist(source.count(before) == 1, "source anchor missing or ambiguous: " + before[:60])
    return source.replace(before, after, 1)


def damaged_certificates(raw):
    marker = b'"discriminant":-1207'
    insist(marker in raw, "certificate marker missing")
    return (
        ("empty", b""),
        ("byte order mark", b"\xef\xbb\xbf" + raw),
        ("invalid utf-8", raw[:-1] + b"\xff"),
        ("crlf endings", raw.replace(b"\n", b"\r\n")),
        ("missing terminator", raw[:-1]),
        ("leading whitespace", b" " + raw),
        ("trailing document", raw + b"{}\n"),
        ("truncated document", raw[:len(raw) // 2]),
        ("wrong top level type", b"[]\n"),
        ("boolean token", raw.replace(marker, b'"discriminant":true', 1)),
        ("float token", raw.replace(marker, b'"discriminant":-1207.0', 1)),
        ("nonfinite token", raw.replace(marker, b'"discriminant":NaN', 1)),
        ("duplicate key", b'{"cubic":null,' + raw[1:]),
        ("wrong value", raw.replace(marker, b'"discriminant":-1208', 1)),
    )


def classify(outcome, trace, exception=None):
    status, stdout, stderr = outcome
    if stdout != trace:
        return "unexpected"
    if status == 10 and stderr.startswith(b"MATH-REJECT ") and stderr.count(b"\n") == 1:
        return "math"
    if status == 11 and stderr.startswith(b"CERT-REJECT ") and stderr.count(b"\n") == 1:
        return "certificate"
    if status == 1 and exception is not None:
        suffix = exception + ": " + ("'control'" if exception == "KeyError" else "control")
        if (stderr.startswith(b"Traceback (most recent call last):\n")
                and stderr.endswith((suffix + "\n").encode("ascii"))):
            return "crash"
    return "unexpected"


def score(records):
    crash_as_kill = sum(actual == "crash" and claimed in ("math", "certificate")
                        for _, _, actual, claimed, _ in records)
    matched = sum(actual == claimed for _, _, actual, claimed, _ in records)
    return {"crash_as_kill": crash_as_kill, "matched": matched,
            "passed": crash_as_kill == 0 and matched == len(records)}


def trial(root, base, case):
    kind, name, engine, replacement, trace, exception, reason = case
    with tempfile.TemporaryDirectory(dir=base) as directory:
        stage = Path(directory)
        for file in FILES:
            shutil.copyfile(root.joinpath(file), stage.joinpath(file))
        target = stage.joinpath("CERTIFICATES.json" if kind == "certificate" else engine)
        target.write_bytes(replacement)
        outcome = run_engine(engine, stage, math_only=trace == MATH_TRACE)
    actual = classify(outcome, trace, exception)
    if actual == "unexpected":
        if outcome[0] not in (0, 10, 11):
            raise ChildCrash(name + " in " + engine + ": unexpected child exit "
                             + str(outcome[0]))
        raise AuditError(name + " in " + engine + ": expected " + kind + ", got " + actual)
    insist(actual == kind, name + " in " + engine + ": expected " + kind + ", got " + actual)
    if actual == "math" and reason:
        insist(outcome[2] == b"MATH-REJECT " + reason.encode("ascii") + b"\n",
               name + " in " + engine + ": wrong rejection reason: "
               + outcome[2].decode("ascii", errors="replace").strip())
    detected = outcome[2].decode("ascii").strip().split(" ", 1)[1] if actual == "math" else None
    return name, engine, actual, kind, detected


def live_crash_control(root, base, engine, source, anchor):
    mutated = replace_once(source, anchor, anchor + '\n    raise RuntimeError("control")')
    with tempfile.TemporaryDirectory(dir=base) as directory:
        stage = Path(directory)
        for file in FILES:
            shutil.copyfile(root.joinpath(file), stage.joinpath(file))
        stage.joinpath(engine).write_bytes(mutated.encode("ascii"))
        outcome = run_engine(engine, stage, math_only=True)
    actual = classify(outcome, MATH_TRACE, "RuntimeError")
    insist(actual == "crash", "live crash misclassified in " + engine)
    tally = score([("live crash claimed as math", engine, actual, "math", None)])
    insist(tally["crash_as_kill"] > 0 and not tally["passed"], "crash-as-kill failed open")
    return 1


def audit(root, base):
    raw = root.joinpath("CERTIFICATES.json").read_bytes()
    sources = tuple(root.joinpath(engine).read_text(encoding="ascii") for engine in ENGINES)
    cases = []
    for i, (engine, source) in enumerate(zip(ENGINES, sources)):
        status, stdout, stderr = run_engine(engine, root)
        if status != 0 or stderr != b"":
            raise ChildCrash("clean engine baseline failed in " + engine)
        insist(stdout == CERT_TRACE + raw, "clean engine baseline output")
        for name, *edits in PAIRS:
            before, after, reason = edits[i]
            mutated = replace_once(source, before, after).encode("ascii")
            cases.append(("math", name, engine, mutated, MATH_TRACE, None, reason))
        for name, damaged in damaged_certificates(raw):
            insist(damaged != raw, "certificate control did not change bytes")
            cases.append(("certificate", name, engine, damaged, CERT_TRACE, None, None))
        for stage, signatures in enumerate(STAGE_ANCHORS):
            anchor = signatures[i]
            for exception in EXCEPTIONS:
                mutated = replace_once(source, anchor,
                                       anchor + '\n    raise ' + exception + '("control")')
                trace = (MATH_TRACE, CERT_TRACE)[stage]
                cases.append(("crash", exception, engine, mutated.encode("ascii"),
                              trace, exception, None))

    with ThreadPoolExecutor(max_workers=4) as pool:
        records = list(pool.map(lambda case: trial(root, base, case), cases))
    normal = score(records)
    insist(normal["passed"], "fault accounting")
    falsified = [(name, engine, actual, "math" if actual == "crash" else claimed, detected)
                 for name, engine, actual, claimed, detected in records]
    bad = score(falsified)
    insist(bad["crash_as_kill"] > 0 and not bad["passed"], "crash-as-kill failed open")
    live = sum(live_crash_control(root, base, engine, source, STAGE_ANCHORS[0][i])
               for i, (engine, source) in enumerate(zip(ENGINES, sources)))
    pairs = {kind: {name for name, _, actual, _, _ in records if actual == kind}
             for kind in ("math", "certificate")}
    for kind, names in pairs.items():
        for name in names:
            insist({engine for label, engine, actual, _, _ in records
                    if label == name and actual == kind} == set(ENGINES),
                   "unpaired rejection: " + name)
    return {
        "math_pairs": len(pairs["math"]),
        "math_rejections": sum(actual == "math" for _, _, actual, _, _ in records),
        "certificate_pairs": len(pairs["certificate"]),
        "certificate_rejections": sum(actual == "certificate"
                                      for _, _, actual, _, _ in records),
        "crash_controls": sum(actual == "crash" for _, _, actual, _, _ in records),
        "crash_as_kill": normal["crash_as_kill"],
        "falsified_crash_as_kill": bad["crash_as_kill"],
        "live_crash_controls": live,
        "passed": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    options = parser.parse_args()
    try:
        root = root_of(options.root)
        base = temporary_base(root)
    except GuardError as error:
        print("GUARD-REJECT " + str(error), file=sys.stderr)
        return 12
    except OSError as error:
        print("HARNESS-ERROR " + str(error), file=sys.stderr)
        return 16
    try:
        print(json.dumps(audit(root, base), sort_keys=True, separators=(",", ":")))
    except AuditError as error:
        print("CONTROL-REJECT " + str(error), file=sys.stderr)
        return 14
    except ChildCrash as error:
        print("CHILD-CRASH " + str(error), file=sys.stderr)
        return 15
    except ChildTimeout as error:
        print("TIMEOUT " + str(error), file=sys.stderr)
        return 13
    except OSError as error:
        print("HARNESS-ERROR " + str(error), file=sys.stderr)
        return 16
    return 0


if __name__ == "__main__":
    sys.exit(main())
