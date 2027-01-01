"""Measure mathematical rejections, certificate rejections and process crashes."""
import argparse
import json
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path


ENGINES = ("verify_krawtchouk_2adic.py", "independent_oracle.py")
PACKAGE_FILES = (*ENGINES, "mutate_krawtchouk_2adic.py", "verify_bundle.py", "README.md",
                 "MANUSCRIPT.md", "CERTIFICATES.json", "BUNDLE_RECEIPT.json", "SHA256SUMS.txt")


class GuardError(Exception):
    pass


class SuiteError(Exception):
    pass


def checked_path(raw, reject_symlinks=True):
    original = Path.cwd().joinpath(raw)
    current = Path(original.anchor)
    try:
        for component in ("", *original.parts[1:]):
            current = current.joinpath(component)
            if stat.S_ISLNK(os.lstat(current).st_mode) and reject_symlinks:
                raise GuardError("symlink")
        return original.resolve(strict=True)
    except (OSError, RuntimeError):
        raise GuardError("path-component") from None


def outside_temp(root):
    requested = []
    for name in ("TMPDIR", "TEMP", "TMP"):
        if name in os.environ:
            raw = Path.cwd().joinpath(os.environ[name])
            if raw.is_relative_to(root) or Path(os.path.normpath(raw)).is_relative_to(root):
                raise GuardError("temp-contained")
            target = checked_path(raw, reject_symlinks=False)
            if target.is_relative_to(root):
                raise GuardError("temp-contained")
            if not target.is_dir():
                raise GuardError("temp-directory")
            requested.append(target)
    if requested:
        return requested[0]
    for raw in ("/dev/shm", "/tmp", "/var/tmp"):
        if Path(raw).is_dir():
            target = checked_path(raw, reject_symlinks=False)
            if not Path(raw).is_relative_to(root) and not target.is_relative_to(root):
                return target
    raise GuardError("temp-directory")


def screen_present_files(root):
    for name in PACKAGE_FILES:
        path = root.joinpath(name)
        try:
            mode = os.lstat(path).st_mode
        except FileNotFoundError:
            continue
        if stat.S_ISLNK(mode):
            raise GuardError("symlink")
        if not stat.S_ISREG(mode):
            raise GuardError("file-type")
        checked_path(path)


# Each replacement changes an identity, coefficient, valuation or admissibility test.
PRIMARY = (
    ("convolution-sign", "(1 if j % 2 == 0 else -1) * comb(a, j)",
     "(1 if a % 2 == 0 else -1) * comb(a, j)", "signed-witness"),
    ("convolution-limits", "min(a, k)+1))", "min(a, k)))", "signed-witness"),
    ("valuation-quotient", "v2(value.numerator) - v2(value.denominator)",
     "v2(value.denominator) - v2(value.numerator)", "initial-terms"),
    ("normalized-degree", "comb(a, j) * comb(k, j), comb(n, j)",
     "comb(a, j) * comb(k+1, j), comb(n, j)", "normalized-sum"),
    ("normalized-denominator", "comb(k, j), comb(n, j)",
     "comb(k, j), comb(n, j)*comb(n, j)", "normalized-sum"),
    ("delta-product", "1 + v2(a) + v2(k) - r", "1 + max(v2(a), v2(k)) - r",
     "initial-terms"),
    ("odd-index-choice", "odd = a % 2 == 1 or k % 2 == 1",
     "odd = a % 2 == 1 and k % 2 == 1", "second-term-gap"),
    ("kummer-top", "denominator = comb(n-1, j-1)", "denominator = comb(n, j)",
     "kummer-oddness"),
    ("centered-numerator", "v2(comb(k-1, j-1)) - v2(denominator)",
     "v2(comb(k, j)) - v2(denominator)", "relative-valuation"),
    ("minimum-valuation", "minimum = min(0, delta)", "minimum = max(0, delta)",
     "unique-minimum"),
    ("delta-exclusion", "if odd and delta:", "if odd:", "unique-minimum"),
    ("width-exclusion", "a >= 1 << r:", "a > n:", "zero-exclusion"),
)
ORACLE = (
    ("recurrence-orientation", "(b-a)*result[-1]", "(a-b)*result[-1]", "example-coefficient"),
    ("recurrence-memory", "- (n-k+2)*previous", "- (n-k+2)*result[-1]",
     "example-coefficient"),
    ("degree-divisor", "divmod(numerator, k)", "divmod(numerator, n)", "recurrence-integrality"),
    ("factorial-power", "return m - m.bit_count()", "return m.bit_count()", "first-orders"),
    ("binomial-complement", "- factorial_power(n-k)", "+ factorial_power(n-k)", "first-orders"),
    ("term-denominator", "- choose_power(n, j)", "- choose_power(n-1, j)", "first-orders"),
    ("parity-disjunction", "odd_index = (a | k) & 1", "odd_index = (a & k) & 1", "second-order"),
    ("delta-sign", "loss = integer_power(a) + integer_power(k) + 1 - r",
     "loss = abs(integer_power(a) + integer_power(k) + 1 - r)", "first-orders"),
    ("valuation-loss", "baseline + (loss if loss < 0 else 0)",
     "baseline + (loss if loss > 0 else 0)", "valuation-law"),
    ("specialization-index", "integer_power(value) != 1 + integer_power(a)",
     "integer_power(value) != 1 + integer_power(k)", "power-law"),
    ("delta-tie", "if loss != 0:", "if loss != 0 or power_of_two:", "valuation-law"),
    ("width-test", "a.bit_length() > rank:", "a.bit_length() > n.bit_length():", "unexcluded-zero"),
)


def replace_once(source, old, new, name):
    if source.count(old) != 1:
        raise SuiteError(f"source anchor count for {name}")
    return source.replace(old, new, 1)


def run_engine(script, root, pure):
    command = [sys.executable, "-I", "-B", "-W", "error", str(script), "--root", str(root)]
    if sys.flags.optimize:
        command.insert(1, "-O")
    if pure:
        command.append("--pure-math")
    return subprocess.run(command, capture_output=True, timeout=60, check=False)


def rejection_kind(result):
    if result.stdout:
        return None, None
    for code, label in ((10, "math"), (11, "certificate"), (12, "guard")):
        prefix = f"{label}-reject:".encode("ascii")
        if (result.returncode == code and result.stderr.startswith(prefix)
                and result.stderr.count(b"\n") == 1 and result.stderr.endswith(b"\n")):
            return label, result.stderr[len(prefix):-1].decode("ascii")
    return None, None


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def reject_json_number(_token):
    raise SuiteError("json-number")


def exact_loads(text):
    return json.loads(text, parse_float=reject_json_number)


def certificate_cases(raw):
    data = exact_loads(raw)
    yield "invalid-json", "json", b'{"format":'
    yield "duplicate-field", "duplicate", b'{"format":1,' + raw.lstrip()[1:]
    yield "noninteger-token", "number", b'{"format":1.0}'
    yield "nonfinite-token", "number", b'{"format":NaN}'
    yield "array-at-root", "fields", encode([data])
    yield "extra-root-field", "fields", encode(data | {"extra": 1})
    yield "format-boolean", "format", encode(data | {"format": True})
    yield "count-boolean", "counts", encode(data | {"counts": data["counts"] | {"box_zeros": True}})
    yield "count-value", "counts", encode(data | {"counts": data["counts"] | {"box_zeros": 0}})
    for label, field, value in (
        ("invented-nonzero", "coefficient", 1),
        ("assigned-zero-valuation", "valuation", 0),
        ("zero-classification", "excluded", []),
        ("false-tie", "term_prefix", [0, -1, 0]),
        ("altered-indices", "input", [2, 13, 6]),
    ):
        witnesses = data["witnesses"]
        other = witnesses["both-even-zero"] | {field: value}
        yield label, "witnesses", encode(data | {"witnesses": witnesses | {"both-even-zero": other}})


CRASH_LINES = (
    ("OSError", 'raise OSError("controlled failure")'),
    ("SyntaxError", "if )"),
    ("NameError", "unbound_control_name"),
    ("TypeError", "None + 1"),
    ("ZeroDivisionError", "1 // 0"),
    ("ImportError", "from fractions import missing_control_symbol"),
    ("ValueError", 'raise ValueError("controlled failure")'),
)


def math_anchor(engine):
    return "def math_report():\n" if engine == ENGINES[0] else "def enumerate_box():\n"


def certificate_anchor(engine):
    return ("def load_certificate(root):\n" if engine == ENGINES[0]
            else "def load_certificate(directory):\n")


def outcome(result):
    return f"exit {result.returncode}, stderr {result.stderr.decode(errors='replace').strip()}"


def run_suite(root, scratch):
    cert = checked_path(root.joinpath("CERTIFICATES.json")).read_bytes()
    sources = [checked_path(root.joinpath(name)).read_text(encoding="utf-8") for name in ENGINES]
    report = {"source_mutations": {}, "certificate_tampers": {}, "crash_controls": {}}
    crash_as_kill = 0
    failures = []
    for engine, source, changes in zip(ENGINES, sources, (PRIMARY, ORACLE)):
        script = scratch.joinpath(engine)
        certificate_path = scratch.joinpath("CERTIFICATES.json")
        script.write_text(source, encoding="utf-8")
        certificate_path.write_bytes(cert)
        for pure in (True, False):
            baseline = run_engine(script, scratch, pure)
            if baseline.returncode or baseline.stderr or not baseline.stdout:
                raise SuiteError(f"baseline {engine}: {outcome(baseline)}")
            if baseline.stdout != encode(exact_loads(cert)):
                raise SuiteError(f"baseline certificate mismatch for {engine}")

        killed = {}
        for name, old, new, reason in changes:
            script.write_text(replace_once(source, old, new, name), encoding="utf-8")
            result = run_engine(script, scratch, pure=True)
            if rejection_kind(result) == ("math", reason):
                killed[name] = reason
            else:
                failures.append(f"{engine}, {name}: expected {reason}, got {outcome(result)}")
        report["source_mutations"][engine] = killed

        script.write_text(source, encoding="utf-8")
        refused = {}
        for name, reason, tampered in certificate_cases(cert):
            certificate_path.write_bytes(tampered)
            result = run_engine(script, scratch, pure=False)
            if rejection_kind(result) == ("certificate", reason):
                refused[name] = reason
            else:
                failures.append(f"{engine}, {name}: expected {reason}, got {outcome(result)}")
        report["certificate_tampers"][engine] = refused

        certificate_path.write_bytes(cert)
        controls = [(True, error, line) for error, line in CRASH_LINES]
        controls.extend((False, error, line) for error, line in CRASH_LINES)
        observed = {}
        for pure, error, line in controls:
            anchor = math_anchor(engine) if pure else certificate_anchor(engine)
            stage = "math" if pure else "certificate"
            name = f"{stage}:{error}"
            script.write_text(replace_once(source, anchor, anchor + f"    {line}\n", name),
                              encoding="utf-8")
            result = run_engine(script, scratch, pure=pure)
            kind, _ = rejection_kind(result)
            crash_as_kill += kind in ("math", "certificate")
            lines = result.stderr.splitlines()
            marker = (error + ":").encode("ascii")
            if (result.returncode == 1 and not result.stdout and kind is None
                    and lines and lines[-1].startswith(marker)):
                observed[name] = result.returncode
            else:
                failures.append(f"{engine}, {name}: {outcome(result)}")
        report["crash_controls"][engine] = observed

    report["crash_as_kill"] = crash_as_kill
    if failures:
        raise SuiteError("\n".join(failures))
    return report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", default=str(Path(__file__).parent))
    args = cli.parse_args()
    try:
        checked_path(__file__)
        root = checked_path(args.root)
        if not root.is_dir():
            raise GuardError("root-directory")
        destination = outside_temp(root)
        screen_present_files(root)
        with tempfile.TemporaryDirectory(prefix="krawtchouk-mutations-", dir=destination) as tmp:
            report = run_suite(root, Path(tmp))
    except GuardError as err:
        print(f"guard-reject:{err}", file=sys.stderr)
        return 12
    except SuiteError as err:
        print(f"math-reject:{err}", file=sys.stderr)
        return 10
    except subprocess.TimeoutExpired:
        print("timeout", file=sys.stderr)
        return 13
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
