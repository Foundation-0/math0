#!/usr/bin/env python3
"""Exercise semantic refusals, certificate refusals, and crash controls.

Mutant jobs run in parallel batches of subprocesses; results are evaluated
in deterministic job order. Every mutant is pinned to the refusal label of
the check expected to detect it, so a mutant detected by the wrong check
counts as a wrong scorer.
"""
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


PRIMARY = "verify_cmi_dales_zelazko.py"
ORACLE = "independent_oracle.py"
CERT = "CERTIFICATES.json"

PRIMARY_MUTANTS = (
    ("ln2 bracket lower bound",
     "ln2_bracket = (F(693147, D), F(693148, D))",
     "ln2_bracket = (F(693148, D), F(693148, D))",
     "ln2 bracket"),
    ("binomial numerator off-by-one",
     "result = result * (n + 1 - j) // j",
     "result = result * (n + 2 - j) // j",
     "score distribution"),
    ("hypercube abs sum factor",
     "expected_abs_sum = 2 * n * choose(n - 1, (n - 1) // 2)",
     "expected_abs_sum = n * choose(n - 1, (n - 1) // 2)",
     "E|B_1| formula"),
    ("iid gap value",
     "gap / (256 * 4) == F(9, 32)",
     "gap / (256 * 4) == F(9, 64)",
     "iid gap 9/32"),
    ("K2 value",
     "K == F(7, 3) and K * F(3, 7) == 1",
     "K == F(7, 4) and K * F(3, 7) == 1",
     "K2 = 7/3"),
    ("vc risk value",
     "err / 8 == F(1, 4)",
     "err / 8 == F(1, 8)",
     "risk 1/4"),
    ("one-inclusion edge bound",
     "edges <= dim * len(V)",
     "edges <= dim * len(V) - 1",
     "one-inclusion"),
    ("truncated free layer factor",
     "layer_dim == 4 * mul(3, l)",
     "layer_dim == 4 * mul(3, l + 1)",
     "truncated free layer"),
    ("exterior weight distribution",
     "weight_dist == [1, 4, 6, 4, 1]",
     "weight_dist == [1, 4, 4, 4, 1]",
     "exterior weight distribution"),
    ("M3 J4 dimension",
     "len(P) == 9",
     "len(P) == 6",
     "dim J^4"),
    ("triangular multiplicity",
     "max_mult == 1 + (i > 0)",
     "max_mult == 1 + (i >= 0)",
     "top multiplicity"),
    ("balanced groups bound",
     "n - n // 5 <= 4 * (n // 5 + 1)",
     "n - n // 5 <= 3 * (n // 5 + 1)",
     "balanced groups"),
    ("120d constant",
     "6 * 5 * 4 == 120",
     "6 * 5 * 4 == 100",
     "120d constant"),
    ("exp pair sum",
     "F(3, 2) + F(1, 2) == 2",
     "F(3, 2) + F(1, 2) == 3",
     "exponential pair"),
    ("sqrt2 bracket",
     "14142 * 14142 < 2 * 10000 * 10000 < 14143 * 14143",
     "14143 * 14143 < 2 * 10000 * 10000 < 14143 * 14143",
     "sqrt2 bracket"),
    ("F4 field product",
     "(a * d + b * c + b * d) & 1",
     "(a * d + b * c) & 1",
     "F4 field"),
    ("word count commutative",
     "choose(r + i - 1, i) if comm else mul(r, i)",
     "choose(r + i, i) if comm else mul(r, i)",
     "word count comm=1"),
    ("e bracket lower bound",
     "e_bracket = (F(2718281, D), F(2718282, D))",
     "e_bracket = (F(2718282, D), F(2718282, D))",
     "e bracket"),
    ("gr bracket",
     "gr_bracket = (F(1618033, D), F(1618034, D))",
     "gr_bracket = (F(1618034, D), F(1618034, D))",
     "golden ratio bracket"),
    ("goodness bound",
     "(1 - F(1, 64) - F(1, 16)) / 2 - F(1, 8) >= F(1, 4)",
     "(1 - F(1, 64) - F(1, 16)) / 2 - F(1, 8) >= F(1, 2)",
     "goodness bound"),
    ("M3 AX+AY=M",
     "times_ext(A3, X) | times_ext(A3, Y) == M3",
     "times_ext(A3, X) | times_ext(A3, Y) == J3",
     "AX+AY=M"),
    ("truncated free dim",
     "len(A) == 160",
     "len(A) == 161",
     "truncated free dim"),
    ("truncated free 2-gen",
     "times_free(A, gen_set) == M",
     "times_free(A, gen_set) == J",
     "2-generator"),
    ("triangular generators",
     "times_tri(A_t, gens) == M_t",
     "times_tri(A_t, gens) == J_t",
     "generators"),
    ("BSC expected score",
     "expected_score == F(n, 2)",
     "expected_score == F(n, 4)",
     "BSC expected score"),
    ("common-sign epsilon",
     "4 * n * eps > 4 * n * eps * (1 - eps)",
     "4 * n * eps < 4 * n * eps * (1 - eps)",
     "common-sign epsilon"),
    ("prefix ratios",
     "prefix_ratios == {1 << r: 1}",
     "prefix_ratios == {1 << (r + 1): 1}",
     "prefix ratios"),
    ("iid distinct product",
     "terms == both",
     "terms != both",
     "iid distinct product"),
    ("iid collision info",
     "cache[key][1] < 2 * h[0]",
     "cache[key][1] > 2 * h[0]",
     "iid collision info"),
    ("iid h bracket",
     "inside(checks, h, F(23, 100), F(231, 1000)",
     "inside(checks, h, F(231, 1000), F(231, 1000)",
     "iid h(1/2) bracket"),
    ("coupon second moment",
     "second <= mu + mu * mu",
     "second >= mu + mu * mu",
     "coupon second moment"),
    ("word count noncomm",
     "mul(r, i)",
     "mul(r, i + 1)",
     "word count comm=0"),
)

ORACLE_MUTANTS = (
    ("binary_kl term skip",
     "for a, b in ((p, q), (1 - p, 1 - q)):",
     "for a, b in ((p, q),):",
     "D(3/4||1/2)"),
    ("row_cost mismatch",
     "m = p + q - 2 * p * q",
     "m = p + q - p * q",
     "tangent 61/100"),
    ("binom off-by-one",
     "result = result * (n - j) // (j + 1)",
     "result = result * (n - j + 1) // (j + 1)",
     "E|B_1|"),
    ("BSC score value",
     "bsc_score == Q(n, 2)",
     "bsc_score == Q(n, 4)",
     "BSC score"),
    ("768/385 bracket",
     "Q(eb[0]) < Q(eb[1]) < Q(eb[2])",
     "Q(eb[0]) > Q(eb[1]) < Q(eb[2])",
     "768/385 bracket"),
    ("sqrt2 bracket",
     "int(sq_lo * 10000) ** 2 < 2 * 10000 * 10000",
     "int(sq_lo * 10000) ** 2 > 2 * 10000 * 10000",
     "sqrt2 bracket"),
    ("inv_ln2 bracket",
     "inv_lo * my_hi < 1 < inv_hi * my_lo",
     "inv_lo * my_hi > 1 < inv_hi * my_lo",
     "1/ln2 bracket"),
    ("inv_sqrt bracket",
     "int(isq_lo * 1000) ** 2 * my_hi < 1000000",
     "int(isq_lo * 1000) ** 2 * my_hi > 1000000",
     "1/sqrt(ln2) bracket"),
    ("C2 bracket",
     "int(c2_lo * 1000) * phi_hi_hi < 1000",
     "int(c2_lo * 1000) * phi_hi_hi > 1000",
     "C2 bracket"),
    ("rare event",
     "1000 * (q - 2 * p) > 2078 * cost_hi",
     "1000 * (q - 2 * p) > 2079 * cost_hi",
     "rare event"),
    ("D34 bracket",
     "d34_lo < my_d34[0] <= my_d34[1] < d34_hi",
     "d34_lo > my_d34[0] <= my_d34[1] < d34_hi",
     "D(3/4||1/2)"),
    ("D12 bracket",
     "d12_lo < my_d12[0] <= my_d12[1] < d12_hi",
     "d12_lo > my_d12[0] <= my_d12[1] < d12_hi",
     "D(1/2||1/3)"),
    ("e bracket",
     "e_lo < my_e_lo <= my_e_hi < e_hi",
     "e_lo > my_e_lo <= my_e_hi < e_hi",
     "e bracket"),
    ("ln2 bracket",
     "ln2_lo < my_lo <= my_hi < ln2_hi",
     "ln2_lo > my_lo <= my_hi < ln2_hi",
     "ln2 bracket"),
    ("383 refutation",
     "3 * my_lo > 2",
     "3 * my_lo > 3",
     "383/100 refutation"),
    ("iid gap denominator",
     "gap / 1024 == Q(9, 32)",
     "gap / 512 == Q(9, 32)",
     "iid gap"),
    ("M3 J4 dimension",
     "len(prev) == 9",
     "len(prev) == 6",
     "dim J^4"),
)


def canonical(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


def certificate_mutants(raw):
    data = json.loads(raw)
    changes = (
        ("format value", ("format",), 2, "format"),
        ("ln2 bracket narrow", ("constants", "ln2_bracket", 0), "693148/1000000", "ln2 bracket"),
        ("e bracket narrow", ("constants", "e_bracket", 0), "2718282/1000000", "e bracket"),
        ("sqrt2 bracket narrow", ("constants", "sqrt2_bracket", 0), "14143/10000", "sqrt2 bracket"),
        ("C2 bracket narrow", ("constants", "C2_bracket", 0), "2079/1000", "C2 bracket"),
        ("contact bracket narrow", ("constants", "contact_a_bracket", 0), "61/100", "tangent 61/100"),
        ("golden ratio narrow", ("constants", "golden_ratio_bracket", 0), "1618034/1000000", "golden ratio"),
        ("hypercube abs_sum", ("hypercube", 0, "abs_sum"), 999, "cert abs_sum"),
        ("iid gap", ("iid_lookup", "gap"), "9/64", "cert gap"),
        ("vc risk", ("vc", "d2n1_risk"), "1/8", "cert vc risk"),
        ("algebra tf dim", ("algebra", "truncated_free", "dim"), 159, "cert tf dim"),
    )
    for name, path, value, oracle_label in changes:
        edited = copy.deepcopy(data)
        parent = edited
        for item in path[:-1]:
            parent = parent[item]
        if type(parent[path[-1]]) is type(value) and parent[path[-1]] == value:
            raise RuntimeError("certificate mutation has no effect " + name)
        parent[path[-1]] = value
        yield name, canonical(edited), "certificate bytes", oracle_label
    structural = (
        ("noncanonical CRLF", raw.replace(b"\n", b"\r\n"), "noncanonical JSON"),
        ("duplicate key", raw.replace(b'  "format": 1,', b'  "format": 1,\n  "format": 1,'),
         "noncanonical JSON"),
        ("noninteger number", raw.replace(b'  "format": 1,', b'  "format": 1.0,'),
         "noninteger JSON number"),
        ("extra key", canonical({**data, "extra": 1}), "certificate inventory"),
    )
    for name, modified, oracle_label in structural:
        yield name, modified, "certificate bytes", oracle_label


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


def spawn(script, *args):
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if sys.warnoptions == ["error"]:
        flags.extend(("-W", "error"))
    return subprocess.Popen([sys.executable, *flags, str(script), *map(str, args)],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)


def run_jobs(jobs, workers):
    """Run (script, args) pairs in parallel batches, results in job order."""
    results = [None] * len(jobs)
    for start in range(0, len(jobs), workers):
        processes = [spawn(script, *args) for script, args in jobs[start:start + workers]]
        for offset, process in enumerate(processes):
            try:
                stdout, stderr = process.communicate(timeout=120)
            except subprocess.TimeoutExpired:
                process.kill()
                process.communicate()
                raise
            results[start + offset] = subprocess.CompletedProcess(
                process.args, process.returncode, stdout, stderr)
    return results


def raw_verdict(result):
    return f"exit={result.returncode}; stdout={result.stdout!r}; stderr={result.stderr!r}"


def expect(result, role, label, expect_refusal):
    actual = outcome(result, role)
    if expect_refusal:
        if actual[0] != "refused":
            raise RuntimeError(f"{label} {role}: {actual}, expected refused; {raw_verdict(result)}")
    elif actual != ("accepted", None):
        raise RuntimeError(f"{label} {role}: {actual}, expected accepted; {raw_verdict(result)}")


def classify_crashes(results):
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
    engines = (
        ("primary", PRIMARY, PRIMARY_MUTANTS,
         ("--check-math", "--certificate", temp.joinpath("absent.json")), "def constants_suite(checks):"),
        ("oracle", ORACLE, ORACLE_MUTANTS,
         ("--certificate", cert), "def constants_check(audit, data):"),
    )
    jobs = []
    crash_sources = []
    serial = 0

    def stage(source, filename):
        nonlocal serial
        serial += 1
        path = temp.joinpath(f"job{serial:04d}-" + filename)
        path.write_text(source, encoding="utf-8")
        return path

    for role, filename, mutants, args, anchor in engines:
        script = root.joinpath(filename)
        source = script.read_text(encoding="utf-8")
        jobs.append(("baseline", role, "baseline", None, script, args))
        for name, old, new, pin in mutants:
            edited = stage(replace_once(source, old, new), filename)
            jobs.append(("math", role, name, pin, edited, args))
        crash_sources.append((role, filename, source, args, anchor))

    raw = cert.read_bytes()
    for name, modified, primary_pin, oracle_pin in certificate_mutants(raw):
        if raw == modified:
            raise RuntimeError("certificate mutation has no effect " + name)
        serial += 1
        bad_certificate = temp.joinpath(f"job{serial:04d}-" + CERT)
        bad_certificate.write_bytes(modified)
        for role, filename, pin in (("primary", PRIMARY, primary_pin),
                                    ("oracle", ORACLE, oracle_pin)):
            jobs.append(("cert", role, name, pin, root.joinpath(filename),
                         ("--certificate", bad_certificate)))

    for kind in CRASH_TYPES:
        injected = f'\n    raise {kind}("crash control")'
        for role, filename, source, args, anchor in crash_sources:
            edited = stage(replace_once(source, anchor, anchor + injected), filename)
            jobs.append(("crash", role, kind, None, edited, args))

    workers = min(16, len(jobs), max(1, os.cpu_count() or 1))
    results = run_jobs([(script, args) for _, _, _, _, script, args in jobs], workers)

    kills = {"primary": 0, "oracle": 0}
    tampers = 0
    wrong_scorer = 0
    errors = []
    crash_results = []
    for (category, role, label, pin, script, args), result in zip(jobs, results):
        if category == "crash":
            crash_results.append((label, role, result, outcome(result, role)[0]))
            continue
        expect(result, role, label, category != "baseline")
        if category == "math":
            kills[role] += 1
        elif category == "cert" and role == "oracle":
            tampers += 1
        if pin is not None:
            reason = outcome(result, role)[1]
            if pin not in reason:
                wrong_scorer += 1
                errors.append(f"{label} {role}: wrong scorer ({reason}); expected {pin}")
    crash_report, crash_errors = classify_crashes(crash_results)
    errors.extend(crash_errors)
    report = {"primary_math_mutants": kills["primary"],
              "oracle_math_mutants": kills["oracle"],
              "certificate_mutants": tampers,
              **crash_report, "wrong_scorer": wrong_scorer}
    return report, errors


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
        with TemporaryDirectory(prefix="cmi-dz-mutations-", dir=temporary) as folder:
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
