"""Run paired mathematical faults, certificate alterations and crash controls."""

import argparse
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from time import monotonic_ns


ENGINES = ("verify_quadratic_beta_laws.py", "independent_oracle.py")
FILES = (*ENGINES, "README.md", "MANUSCRIPT.md", "mutate_quadratic_beta_laws.py",
         "verify_bundle.py", "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")
CHILD_SECONDS = 60
OUTER_SECONDS = 300

# Each row describes one fault and its per-engine source replacements. The class
# "count" marks a fault that can change a published count; "endpoint" marks a
# fault that agrees with the true map on every lattice point and is caught only
# by the synthetic endpoint fixtures. An entry of None marks a single-engine
# fault with no counterpart in the other engine.
PAIRS = (
    ("exclude real zero",
     ("count", "if sign(a, b, m) < 0 or", "if sign(a, b, m) <= 0 or"),
     ("count", "if compare(u, v, m) < 0:", "if compare(u, v, m) <= 0:")),
    ("include real one",
     ("endpoint", "or sign(a - q, b, m) >= 0:", "or sign(a - q, b, m) > 0:"),
     ("endpoint", "if compare(q - u, -v, m) <= 0:", "if compare(q - u, -v, m) < 0:")),
    ("assign the split to the lower band",
     ("endpoint", "high = sign(a + m * q, b - q, m) >= 0", "high = sign(a + m * q, b - q, m) > 0"),
     ("endpoint", "low_band = compare(-m * q - u, q - v, m) > 0",
      "low_band = compare(-m * q - u, q - v, m) >= 0")),
    ("close the lower edge of the lower band",
     ("endpoint", "return sign(u, v + q, m) > 0", "return sign(u, v + q, m) >= 0"),
     ("endpoint", "return compare(s, t + q, m) >= 1", "return compare(s, t + q, m) >= 0")),
    ("close the lower edge of the upper band",
     ("endpoint", "return sign(u - q, v + q, m) > 0", "return sign(u - q, v + q, m) >= 0"),
     ("endpoint", "return compare(s - q, t + q, m) >= 1", "return compare(s - q, t + q, m) >= 0")),
    ("close the upper conjugate edge",
     ("endpoint", "if sign(u - q, v, m) >= 0:", "if sign(u - q, v, m) > 0:"),
     ("endpoint", "if compare(q - s, -t, m) <= 0:", "if compare(q - s, -t, m) < 0:")),
    ("round exact positive digit thresholds down",
     ("endpoint", "if sign(u - q * digit, v, m) >= 0:",
      "if sign(u - q * digit, v, m) > 0 or digit == 0:"),
     ("endpoint", "if compare(constant - middle * q, slope, m) >= 0:",
      "if compare(constant - middle * q, slope, m) > 0:")),
    ("negate the constant term of beta squared",
     ("count", "u, v = b, a + m * b", "u, v = -b, a + m * b"),
     ("count", "constant, slope = b, m * b + a", "constant, slope = -b, m * b + a")),
    ("count only rational states in the total",
     ("count", "total = gcd(q, first) * gcd(q, second)", "total = rational"),
     ("count", "total = len(kernel)", "total = sum(b == 0 for a, b in kernel)")),
    ("count every state as rational",
     ("count", "return total, rational", "return total, total"),
     ("count", "rational = sum(b == 0 for a, b in kernel)", "rational = len(kernel)")),
    ("drop the scalar congruence of ambient return",
     ("count", "return a % q == 1 and b % q == 0", "return b % q == 0"),
     ("count", "return b % q == 0 and (a - 1) % q == 0", "return b % q == 0")),
    ("drop the coefficient congruence of ambient return",
     ("count", "return a % q == 1 and b % q == 0", "return a % q == 1"),
     ("count", "return b % q == 0 and (a - 1) % q == 0", "return (a - 1) % q == 0")),
    ("drop the conductor factor from the return coefficient modulus",
     ("count", "return a % q == 1 and b % (q * f) == 0", "return a % q == 1 and b % q == 0"),
     ("count", "return b % (f * q) == 0 and (a - 1) % q == 0", "return b % q == 0 and (a - 1) % q == 0")),
    ("apply the conductor factor to the scalar modulus",
     ("count", "return a % q == 1 and b % (q * f) == 0", "return a % (q * f) == 1 and b % (q * f) == 0"),
     ("count", "return b % (f * q) == 0 and (a - 1) % q == 0",
      "return b % (f * q) == 0 and (a - 1) % (f * q) == 0")),
    ("drop the Smith content division",
     ("count", "return content, determinant // content", "return content, determinant"),
     None),
    ("drop the conductor cancellation",
     ("count", "period = d * (f // cancellation)", "period = d * f"),
     None),
)

EXCEPTIONS = ("OSError", "ValueError", "TypeError", "KeyError", "IndexError",
              "RuntimeError", "SyntaxError")
MATH_INSERTIONS = ("def mathematical_report(probe):", "def report(probe):")
CERT_INSERTIONS = ("def read_certificate(root, expected):", "def read_certificate(folder, expected):")


class AuditFailure(Exception):
    pass


class GuardReject(Exception):
    pass


def require(ok, message):
    if not ok:
        raise AuditFailure(message)


def lstat_path(raw, directory):
    path = Path(raw)
    if not path.is_absolute():
        path = Path.cwd().joinpath(path)
    current = Path(path.anchor)
    parts = path.parts[1:]
    if stat.S_ISLNK(os.lstat(current).st_mode):
        raise GuardReject("linked anchor")
    for index, part in enumerate(parts):
        target = current.joinpath(part)
        try:
            mode = os.lstat(target).st_mode
        except OSError as error:
            raise GuardReject("missing path component") from error
        if stat.S_ISLNK(mode):
            raise GuardReject("linked component")
        if index < len(parts) - 1 and not stat.S_ISDIR(mode):
            raise GuardReject("intermediate path type")
        current = current.parent if part == ".." else target
    mode = os.lstat(current).st_mode
    if (stat.S_ISDIR if directory else stat.S_ISREG)(mode):
        return current
    raise GuardReject("bundle path type")


def guarded(root):
    lstat_path(__file__, False)
    root = lstat_path(root, True)
    for name in FILES:
        lstat_path(root.joinpath(name), False)
    try:
        entries = set(os.listdir(root))
    except OSError as error:
        raise GuardReject("unreadable bundle directory") from error
    if entries != set(FILES):
        raise GuardReject("unexpected bundle entries")
    return root


def scratch_base(root):
    options = [Path(os.environ[key]) for key in ("TMPDIR", "TEMP", "TMP") if os.environ.get(key)]
    resolved = []
    for option in (*options, Path("/tmp")):
        lexical = Path(os.path.abspath(option))
        try:
            actual = option.resolve()
        except OSError as error:
            raise GuardReject("unresolvable temporary directory") from error
        if lexical.is_relative_to(root) or actual.is_relative_to(root):
            raise GuardReject("temporary directory inside bundle root")
        resolved.append(actual)
    for option in resolved:
        if option.is_dir():
            return option
    raise GuardReject("no external temporary directory")


def reject_float(token):
    raise ValueError("noninteger data")


def altered_certificates(blob):
    doc = json.loads(blob.decode("utf-8", errors="strict"), parse_float=reject_float,
                     parse_constant=reject_float)

    def encoded(value):
        return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")

    changes = {
        "wrong schema": encoded(dict(doc, format=2)),
        "boolean schema": encoded(dict(doc, format=True)),
        "extra key": encoded(dict(doc, unexpected=1)),
        "missing witness": encoded({key: val for key, val in doc.items() if key != "witness"}),
        "wrong Smith factors": encoded(dict(doc, witness=dict(doc["witness"], factors=[5, 1]))),
        "missing fixed state": encoded(dict(doc, witness=dict(doc["witness"],
                                                              states=doc["witness"]["states"][:-1]))),
        "missing fixed row": encoded(dict(doc, fixed=doc["fixed"][:-1])),
        "wrong rational count": encoded(dict(doc, fixed=[[*doc["fixed"][0][:-1], 0], *doc["fixed"][1:]])),
        "wrong conductor return": encoded(dict(doc, conductor=[
            [*doc["conductor"][0][:-1], 0], *doc["conductor"][1:]])),
        "duplicate key": b'{"format":1,' + blob[1:],
        "noninteger number": blob.replace(b'"format":1', b'"format":1.0'),
        "nonfinite number": blob.replace(b'"format":1', b'"format":NaN'),
        "invalid UTF-8": b"\xff" + blob,
        "byte order mark": b"\xef\xbb\xbf" + blob,
        "truncated JSON": blob[:-2],
        "CRLF": blob[:-1] + b"\r\n",
    }
    require(len(set(changes.values())) == len(changes) and blob not in changes.values(),
            "certificate cases must differ")
    return changes


def replace_once(source, before, after):
    require(source.count(before) == 1 and before != after, "mutation needs one source anchor")
    return source.replace(before, after, 1)


def run(root, engine, flag, deadline):
    seconds = min(CHILD_SECONDS, (deadline - monotonic_ns()) // 1_000_000_000)
    if seconds <= 0:
        raise subprocess.TimeoutExpired(engine, OUTER_SECONDS)
    flags = ["-I", "-B"] + (["-O"] if sys.flags.optimize else [])
    return subprocess.run([sys.executable, *flags, root.joinpath(engine), "--root", root, flag],
                          capture_output=True, timeout=seconds, check=False)


def outcome(result):
    labels = {10: b"MATH-REJECT: ", 11: b"CERT-REJECT: ", 12: b"GUARD-REJECT: ",
              13: b"TIMEOUT: "}
    if result.returncode == 0 and not result.stderr:
        return "pass"
    if (result.returncode in labels and not result.stderr
            and result.stdout.startswith(labels[result.returncode])):
        return {10: "math", 11: "certificate", 12: "guard", 13: "timeout"}[result.returncode]
    return "crash"


def score(records, miscount_crashes=False):
    tally = dict(semantic_trials=0, semantic_rejections=0, certificate_trials=0,
                 certificate_rejections=0, crash_trials=0, observed_crashes=0, crash_as_kill=0,
                 count_trials=0, count_rejections=0, endpoint_trials=0, endpoint_rejections=0)
    for stage, result, _label, fault_class in records:
        observed = outcome(result)
        if stage.startswith("crash"):
            tally["crash_trials"] += 1
            tally["observed_crashes"] += observed == "crash"
        elif stage == "math":
            tally["semantic_trials"] += 1
            tally["semantic_rejections"] += observed == "math"
            if fault_class == "endpoint":
                tally["endpoint_trials"] += 1
                tally["endpoint_rejections"] += observed == "math"
            else:
                tally["count_trials"] += 1
                tally["count_rejections"] += observed == "math"
        else:
            tally["certificate_trials"] += 1
            tally["certificate_rejections"] += observed == "certificate"
        counted_as_kill = observed in ("math", "certificate") or (miscount_crashes and observed == "crash")
        tally["crash_as_kill"] += stage.startswith("crash") and counted_as_kill
    return tally


def validate(tally):
    require(tally["crash_as_kill"] == 0, "a crash was scored as a kill")
    require(tally["semantic_rejections"] == tally["semantic_trials"], "a mathematical fault survived")
    require(tally["count_rejections"] == tally["count_trials"], "a count-changing fault survived")
    require(tally["endpoint_rejections"] == tally["endpoint_trials"],
            "an endpoint-fixture fault survived")
    require(tally["certificate_rejections"] == tally["certificate_trials"], "a certificate fault survived")
    require(tally["observed_crashes"] == tally["crash_trials"], "an injected exception was misclassified")


def audit(root, base):
    deadline = monotonic_ns() + OUTER_SECONDS * 1_000_000_000
    with tempfile.TemporaryDirectory(prefix="quadratic-beta-faults-", dir=base) as folder:
        work = Path(folder)
        for name in FILES:
            (work.joinpath(name)).write_bytes((root.joinpath(name)).read_bytes())
        cert = work.joinpath("CERTIFICATES.json")
        records = []
        certificates = None
        full_alterations = 0
        for i, engine in enumerate(ENGINES):
            target = work.joinpath(engine)
            original = target.read_text(encoding="utf-8")
            baseline = run(work, engine, "--emit-probe", deadline)
            require(outcome(baseline) == "pass", "probe baseline")
            blob = baseline.stdout
            if certificates is None:
                certificates = altered_certificates(blob)
            cert.write_bytes(blob)
            require(outcome(run(work, engine, "--probe-certificate", deadline)) == "pass",
                    "valid probe certificate")
            cert.write_bytes(b"invalid certificate")
            require(outcome(run(work, engine, "--probe", deadline)) == "pass",
                    "math mode must ignore certificate contents")

            for label, *entries in PAIRS:
                entry = entries[i]
                if entry is None:
                    continue
                fault_class, before, after = entry
                target.write_text(replace_once(original, before, after), encoding="utf-8")
                records.append(("math", run(work, engine, "--probe", deadline), label, fault_class))
            target.write_text(original, encoding="utf-8")

            for label, altered in certificates.items():
                cert.write_bytes(altered)
                records.append(("certificate", run(work, engine, "--probe-certificate", deadline),
                                label, None))

            full = root.joinpath("CERTIFICATES.json").read_bytes()
            changed = full.replace(b'"factors":[1,5]', b'"factors":[1,6]')
            require(full != changed, "full certificate witness anchor")
            cert.write_bytes(changed)
            result = run(work, engine, "--check", deadline)
            records.append(("certificate", result, "altered full certificate witness", None))
            full_alterations += outcome(result) == "certificate"

            cert.write_bytes(blob)
            for stage, insertion, flag in (
                ("crash math", MATH_INSERTIONS[i], "--probe"),
                ("crash certificate", CERT_INSERTIONS[i], "--probe-certificate"),
            ):
                for kind in EXCEPTIONS:
                    injected = insertion + f'\n    raise {kind}("control")'
                    target.write_text(replace_once(original, insertion, injected), encoding="utf-8")
                    result = run(work, engine, flag, deadline)
                    marker = (kind + ":").encode("ascii")
                    require(result.returncode == 1 and b"Traceback" in result.stderr
                            and marker in result.stderr and b"control" in result.stderr,
                            f"{engine}: {stage} {kind} did not execute as an exception")
                    records.append((stage, result, f"{stage} {kind}", None))
            target.write_text(original, encoding="utf-8")
        for stage, result, label, _fault_class in records:
            expected = "crash" if stage.startswith("crash") else stage
            require(outcome(result) == expected, f"{label}: expected {expected}, got {outcome(result)}")
        tally = score(records)
        validate(tally)
        dishonest = score(records, miscount_crashes=True)
        require(dishonest["crash_as_kill"] > 0, "bad scoring did not count a crash")
        try:
            validate(dishonest)
        except AuditFailure as error:
            require(str(error) == "a crash was scored as a kill", "wrong scoring failure")
        else:
            raise AuditFailure("the validator accepted dishonest scoring")
        tally["bad_scoring_crashes"] = dishonest["crash_as_kill"]
        tally["semantic_pairs"] = sum(1 for row in PAIRS if row[1] is not None and row[2] is not None)
        tally["semantic_singles"] = sum(1 for row in PAIRS if (row[1] is None) != (row[2] is None))
        tally["certificate_alterations"] = len({label for stage, _result, label, _class
                                                in records if stage == "certificate"})
        tally["full_certificate_rejections"] = full_alterations
        return tally


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", default=Path(__file__).absolute().parent)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--check", action="store_true")
    modes.add_argument("--guard", action="store_true",
                       help="run only the path, file, and source checks")
    options = parser.parse_args()
    try:
        root = guarded(options.root)
        base = scratch_base(root)
    except GuardReject as error:
        print(f"GUARD-REJECT: {error}")
        return 12
    if options.guard:
        print(json.dumps({"guard": "passed", "files": len(FILES)}, sort_keys=True))
        return 0
    try:
        print(json.dumps(audit(root, base), sort_keys=True))
    except subprocess.TimeoutExpired as error:
        print(f"TIMEOUT: {error}")
        return 13
    except AuditFailure as error:
        print(f"RUN-ERROR: {error}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
