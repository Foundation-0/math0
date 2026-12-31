"""Run paired mathematical faults, malformed certificates and stage-specific crashes."""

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

ENGINES = ("verify_zeckendorf_smith.py", "independent_oracle.py")
FILES = (*ENGINES, "README.md", "MANUSCRIPT.md", "mutate_zeckendorf_smith.py",
         "verify_bundle.py", "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")
PAIRS = (
    ("weight convention shifted",
     ("weights = [fib(i) for i in range(2, n + 2)]",
      "weights = [fib(i) for i in range(1, n + 2)]", "full window"),
     ("weights = f[2:n + 2]", "weights = f[1:n + 2]", "size region")),
    ("blocks overlap",
     ("families.append(block_words(weights, cursor, max(0, budget - 1)))",
      "families.append(block_words(weights, max(0, cursor - 2), max(0, budget - 1)))", "sumset injection"),
     ("if support <= low and admitted(value, cutoff)", "if admitted(value, cutoff)", "witness cross compatibility")),
    ("block separator removed",
     ("for value, bits in earlier", "for value, bits in result", "full window"),
     ("labels = (previous,) if previous >= 0 else range(rank)", "labels = range(rank)", "size region")),
    ("full window extended",
     ("return fib(n + 2)", "return fib(n + 3)", "full window"),
     ("return seq[slots + 2]", "return seq[slots + 3]", "greedy decomposition")),
    ("prefix cutoff shifted",
     ("cropped = best_product(n, rank, 2)", "cropped = best_product(n + 1, rank, 2)", "cutoff control"),
     ("lower = f[n + 1]", "lower = f[n]", "exact maxima and boundary controls")),
    ("block gets an extra vertex",
     ("return fib(budget + 1)", "return fib(budget + 2)", "block capacity"),
     ("vertices = range(max(0, budget - 1))", "vertices = range(budget)", "window size")),
    ("capacity index shifted",
     ("rows[b - a] * block_capacity(a)", "rows[b - a] * block_capacity(a - 1)", "product optimum"),
     ("caps = [column[-1] for column in columns]", "caps = [column[0] for column in columns]", "size region")),
    ("optimum loses a block position",
     ("* fib(n + 4 - 2 * rank)", "* fib(n + 3 - 2 * rank)", "product optimum"),
     ("* f[n + 4 - 2 * rank]", "* f[n + 3 - 2 * rank]", "exact maxima and boundary controls")),
    ("singleton control conflated",
     ("require(best_product(n + 1, rank, 0) == full > best, \"singleton control\")",
      "require(best_product(n + 1, rank, 2) == full > best, \"singleton control\")", "singleton control"),
     ("region.update(product(*(range(1, size + 1) for size in caps)))",
      "region.update(product(*(range(0, size + 1) for size in caps)))", "size region")),
    ("zero omitted from sumset",
     ("        sums.add(total)", "        if total:\n            sums.add(total)", "full block witness"),
     ("        totals.add(total)", "        if total:\n            totals.add(total)", "zero belongs to the constructed sumset")),
    ("separating gap removed",
     ("cursor += budget", "cursor += max(0, budget - 1)", "word compatibility"),
     ("n - 1 - 2 * j", "n - 1 - j", "witness cross compatibility")),
    ("truncation uses maximum",
     ("h = [truncate(depth, exponent) for exponent in exponents]\n    costs = allocate(h, delta)",
      "h = [max(depth, exponent) for exponent in exponents]\n    costs = allocate(h, delta)", "truncation and primitive bound"),
     ("h = tuple(clipping(e, depth) for e in exponents)",
      "h = tuple(max(e, depth) for e in exponents)", "search attains theorem")),
    ("capacity uses smallest exponent",
     ("cap = len(h) * h[-1]", "cap = len(h) * h[0]", "attained loss"),
     ("gap = sum(h[-1] - level for level in h)", "gap = sum(h[0] - level for level in h)", "search attains theorem")),
    ("determinant budget ignored",
     ("return min(delta, cap)", "return cap", "attained loss"),
     ("return min(gap, delta)", "return gap", "search attains theorem")),
    ("unit entry zeroed",
     ("column[-1] = 1", "column[-1] = 0", "frame primitivity"),
     ("[1 if i % 2 == 0 else -1 for i in range(rank)]", "[0 for i in range(rank)]", "primitive by gcd")),
    ("rank one admits positive cost",
     ("if admissible(rank, delta):", "if admissible(rank, delta) or rank == 1:", "prescribed determinant valuation"),
     ("if rank > 1:", "if rank >= 1:", "valuation input is nonzero")),
    ("valuation limit extended",
     ("actual = min(order_at(integer_factor(prime, e) * entry, prime, depth)",
      "actual = min(order_at(integer_factor(prime, e) * entry, prime, depth + 1)", "truncation and primitive bound"),
     ("demand(determinant != 0 and valuation(determinant, p) == delta, \"independent determinant\")",
      "demand(determinant != 0 and valuation(determinant * p, p) == delta, \"independent determinant\")", "independent determinant")),
)
EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError",
              "RuntimeError", "SyntaxError")
STAGES = (
    ("def run_math():", "def evaluate():"),
    ("def verify_certificate(path, expected):", "def read_certificate(file, evidence):"),
)
MATH_TRACE = b"STAGE math\n"
CERT_TRACE = MATH_TRACE + b"STAGE certificate\n"


class GuardError(Exception):
    pass


class AuditError(Exception):
    pass


class ChildCrash(Exception):
    pass


class ChildTimeout(Exception):
    pass


UNIT_REASONS = {
    "verify_zeckendorf_smith.py": frozenset((
        "Fibonacci seeds", "overlap and adjacency", "strict prefix", "nontrivial threshold",
        "exchange identity", "truncation", "primitive threshold", "rank-one domain", "valuation")),
    "independent_oracle.py": frozenset((
        "weight convention", "forbidden edges and shared vertices", "open upper endpoint",
        "singleton exclusion", "positive exchange difference", "exponent cap", "unit entry",
        "rank one", "prime order", "determinant sign and singularity")),
}


def insist(condition, message):
    if not condition:
        raise AuditError(message)


def inspect(path, final_directory):
    unresolved = Path.cwd().joinpath(path)
    nodes = (*reversed(unresolved.parents), unresolved)
    for node in nodes:
        mode = os.lstat(node).st_mode
        directory = node != unresolved or final_directory
        if not (stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode)):
            raise GuardError("nonregular path component")
    return unresolved


def root_of(path):
    inspect(__file__, False)
    root = inspect(path, True)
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
    base = base or Path(os.sep).joinpath("tmp")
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
        outcome = subprocess.run(command, cwd=root, capture_output=True, timeout=60, check=False)
    except subprocess.TimeoutExpired as error:
        raise ChildTimeout("engine exceeded 60 seconds") from error
    return outcome.returncode, outcome.stdout, outcome.stderr


def replace_once(source, before, after):
    insist(source.count(before) == 1, f"source anchor is missing or ambiguous: {before}")
    return source.replace(before, after, 1)


def altered_certificates(raw):
    return (
        ("empty", b""),
        ("byte order mark", b"\xef\xbb\xbf" + raw),
        ("invalid UTF-8", raw[:-1] + b"\xff"),
        ("invalid continuation", b"\xc2 " + raw),
        ("CRLF", raw.replace(b"\n", b"\r\n")),
        ("missing terminator", raw[:-1]),
        ("extra whitespace", b" " + raw),
        ("trailing document", raw + b"{}\n"),
        ("truncated document", raw[:len(raw) // 2]),
        ("wrong top-level type", b"[]\n"),
        ("boolean", raw.replace(b"[[2,1,", b"[[2,true,", 1)),
        ("noninteger token", raw.replace(b"[[2,1,", b"[[2.0,1,", 1)),
        ("nonfinite token", raw.replace(b"[[2,1,", b"[[NaN,1,", 1)),
        ("integer digit limit", raw.replace(b"[[2,1,", b"[[" + b"9" * 5000 + b",1,", 1)),
        ("deep nesting", b"[" * 100000 + b"]" * 100000 + b"\n"),
        ("duplicate key", b'{"smith":null,' + raw[1:]),
        ("wrong prime", raw.replace(b"[[2,1,", b"[[11,1,", 1)),
        ("omitted region", raw.replace(b'"regions":[[', b'"omitted":[[', 1)),
    )


def classify(outcome, trace, exception=None):
    status, stdout, stderr = outcome
    if stdout == trace:
        if status == 10 and stderr.startswith(b"MATH-REJECT ") and stderr.count(b"\n") == 1:
            return "math"
        if status == 11 and stderr.startswith(b"CERT-REJECT ") and stderr.count(b"\n") == 1:
            return "certificate"
        suffix = (exception or "") + (": 'control'\n" if exception == "KeyError" else ": control\n")
        if (status == 1 and exception and stderr.startswith(b"Traceback (most recent call last):\n")
                and stderr.endswith(suffix.encode("ascii"))):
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
            raise ChildCrash(f"{name} in {engine}: unexpected child exit {outcome[0]}")
        raise AuditError(f"{name} in {engine}: expected {kind}, got {actual}")
    insist(actual == kind, f"{name} in {engine}: expected {kind}, got {actual} ({outcome[0]})")
    if actual == "math" and reason:
        insist(outcome[2] == b"MATH-REJECT " + reason.encode("ascii") + b"\n",
               f"{name} in {engine}: wrong rejection reason")
    detected = outcome[2].decode("ascii").strip().split(" ", 1)[1] if actual == "math" else None
    return name, engine, actual, kind, detected


def live_crash_control(root, base, engine, source):
    anchor = STAGES[0][ENGINES.index(engine)]
    mutated = replace_once(source, anchor, anchor + '\n    raise RuntimeError("control")')
    with tempfile.TemporaryDirectory(dir=base) as directory:
        stage = Path(directory)
        for file in FILES:
            shutil.copyfile(root.joinpath(file), stage.joinpath(file))
        stage.joinpath(engine).write_bytes(mutated.encode("ascii"))
        outcome = run_engine(engine, stage, math_only=True)
    actual = classify(outcome, MATH_TRACE, "RuntimeError")
    insist(actual == "crash", f"live crash misclassified in {engine}")
    tally = score([("live crash claimed as math", engine, actual, "math", None)])
    insist(tally["crash_as_kill"] > 0 and not tally["passed"], "crash-as-kill failed open")
    return 1


def audit(root, base):
    raw = (root.joinpath("CERTIFICATES.json")).read_bytes()
    sources = tuple((root.joinpath(engine)).read_text(encoding="ascii") for engine in ENGINES)
    cases = []
    for i, (engine, source) in enumerate(zip(ENGINES, sources)):
        status, stdout, stderr = run_engine(engine, root)
        if status != 0 or stderr != b"":
            raise ChildCrash(f"clean engine baseline failed in {engine}: exit {status}")
        insist(stdout == CERT_TRACE + raw, "clean engine baseline")
        for name, *edits in PAIRS:
            before, after, reason = edits[i]
            mutated = replace_once(source, before, after).encode("ascii")
            cases.append(("math", name, engine, mutated, MATH_TRACE, None, reason))
        for name, damaged in altered_certificates(raw):
            insist(damaged != raw, "certificate control did not change bytes")
            cases.append(("certificate", name, engine, damaged, CERT_TRACE, None, None))
        for stage, signatures in enumerate(STAGES):
            anchor = signatures[i]
            for exception in EXCEPTIONS:
                mutated = replace_once(source, anchor, anchor + f'\n    raise {exception}("control")')
                trace = (MATH_TRACE, CERT_TRACE)[stage]
                cases.append(("crash", exception, engine, mutated.encode("ascii"), trace,
                              exception, None))

    with ThreadPoolExecutor(max_workers=4) as pool:
        records = list(pool.map(lambda case: trial(root, base, case), cases))
    normal = score(records)
    insist(normal["passed"], "fault accounting")
    unit_kills = sum(1 for _, engine, actual, _, detected in records
                     if actual == "math" and detected in UNIT_REASONS[engine])
    insist(unit_kills == 0, "mutation died at an opening unit check")
    computation_kills = sum(1 for _, _, actual, _, _ in records if actual == "math") - unit_kills
    falsified = [(name, engine, actual, "math" if actual == "crash" else claimed, detected)
                 for name, engine, actual, claimed, detected in records]
    bad = score(falsified)
    insist(bad["crash_as_kill"] > 0 and not bad["passed"], "crash-as-kill failed open")
    live = sum(live_crash_control(root, base, engine, source)
               for engine, source in zip(ENGINES, sources))
    pairs = {kind: {name for name, _, actual, _, _ in records if actual == kind}
             for kind in ("math", "certificate")}
    for kind, names in pairs.items():
        for name in names:
            insist({engine for label, engine, actual, _, _ in records
                    if label == name and actual == kind} == set(ENGINES), "unpaired rejection")
    return {
        "math_pairs": len(pairs["math"]),
        "math_rejections": sum(actual == "math" for _, _, actual, _, _ in records),
        "unit_check_kills": unit_kills,
        "computation_kills": computation_kills,
        "certificate_pairs": len(pairs["certificate"]),
        "certificate_rejections": sum(actual == "certificate" for _, _, actual, _, _ in records),
        "crash_controls": sum(actual == "crash" for _, _, actual, _, _ in records),
        "crash_as_kill": normal["crash_as_kill"],
        "falsified_crash_as_kill": bad["crash_as_kill"],
        "live_crash_controls": live,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=".")
    options = parser.parse_args()
    try:
        root = root_of(options.root)
        base = temporary_base(root)
    except GuardError as error:
        print(f"GUARD-REJECT {error}", file=sys.stderr)
        return 12
    except OSError as error:
        print(f"HARNESS-ERROR {error}", file=sys.stderr)
        return 16
    try:
        print(json.dumps(audit(root, base), sort_keys=True, separators=(",", ":")))
    except AuditError as error:
        print(f"CONTROL-REJECT {error}", file=sys.stderr)
        return 14
    except ChildCrash as error:
        print(f"CHILD-CRASH {error}", file=sys.stderr)
        return 15
    except ChildTimeout as error:
        print(f"TIMEOUT {error}", file=sys.stderr)
        return 13
    except OSError as error:
        print(f"HARNESS-ERROR {error}", file=sys.stderr)
        return 16
    return 0


if __name__ == "__main__":
    sys.exit(main())
