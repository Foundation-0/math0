"""R4 parity harness.

run_r4.py --write   run everything, write R4_RECEIPT.json and SHA256SUMS.txt
run_r4.py --check   run everything again and compare with the stored files
"""
import ast
import hashlib
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODES = {"plain": ["-I", "-B"], "optimized": ["-I", "-O", "-B"], "warnings": ["-I", "-B", "-W", "error"]}
RECEIPT = HERE / "R4_RECEIPT.json"
SUMS = HERE / "SHA256SUMS.txt"
VERIFY = HERE / "verify_szz_powers.py"
MUTATE = HERE / "mutate_szz_powers.py"
SELF = HERE / "run_r4.py"
DOCS = [HERE / "MANUSCRIPT.md", HERE / "SUMMARY.md"]

# Pinned expectations: verifier counts, mutation inventory and tallies.
EXPECTED_COUNTS = {
    "decode": 167008, "relabel": 2048, "partitions": 1830, "auxiliary": 5783,
    "binomial_sum": 3075, "subdivision_power": 216, "closure": 59,
    "forest_bound": 64, "first_moment": 296, "case_one": 32608, "case_two": 3091,
    "dyadic_sum": 4005, "edge_moments": 518, "traces": 6420, "upper_distinct": 2368,
    "falling": 2400, "constants": 3055, "fixed_r_threshold": 21943,
    "branch_split": 257036, "subprocess_rules": 18,
}
EXPECTED_CHECKS = 20
EXPECTED_CASES = 513841
EXPECTED_MUTANTS = 74
EXPECTED_KINDS = {"semantic": 53, "pinned_count": 20, "manifest": 1}
EXPECTED_TALLY = {"KILLED": 74, "SURVIVED": 0, "MISATTRIBUTED": 0, "CRASHED": 0,
                  "BAD_ANCHOR": 0, "INCONSISTENT": 0}
EXPECTED_MUTATE_SELF_TEST = {"status": "PASS", "cases": 18, "failures": []}
VERIFY_KEYS = {"status", "first_failure", "detail", "counts", "checks", "cases"}
MUTATE_KEYS = {"status", "mutants", "kinds", "tally",
               "every_check_has_semantic_mutant", "self_test", "results"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def scan(path):
    tree = ast.walk(ast.parse(path.read_text()))
    row = {"asserts": 0, "complex": 0, "float_calls": 0, "floats": 0, "true_division": 0}
    for node in tree:
        if isinstance(node, ast.Assert):
            row["asserts"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "complex":
            row["complex"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            row["floats"] += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            row["float_calls"] += 1
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            left = node.left if isinstance(node, ast.BinOp) else None
            is_path = (isinstance(left, ast.Name) and left.id == "HERE") or (
                isinstance(left, ast.Call) and isinstance(left.func, ast.Name) and left.func.id == "Path")
            if not is_path or path == VERIFY:
                row["true_division"] += 1
    return row


def execute(job):
    script, flags, args = job
    p = subprocess.run([sys.executable] + flags + [str(script)] + args,
                       capture_output=True, timeout=300)
    return p.returncode, p.stdout, p.stderr


def int_dict_ok(got, expected):
    """Exact key set and int-typed values matching the expected dict."""
    return (type(got) is dict and set(got.keys()) == set(expected.keys())
            and all(type(got[k]) is int and got[k] == expected[k] for k in expected))


def validate_child(label, rc, out_bytes, err_bytes, schema, problems):
    """Strict validation of one child run.  Requires rc == 0, empty stderr,
    strict UTF-8 stdout parsing to a JSON object with the exact expected keys,
    types and pinned values, and explicit status == "PASS".  Appends structured
    problems and returns the parsed object, or None.  Never raises."""
    try:
        out = out_bytes.decode("utf-8", "strict")
        err = err_bytes.decode("utf-8", "strict")
    except UnicodeDecodeError:
        problems.append("%s: invalid UTF-8" % label)
        return None
    if rc != 0:
        problems.append("%s: exit %d" % (label, rc))
        return None
    if err:
        problems.append("%s: stderr not empty" % label)
        return None
    try:
        data = json.loads(out)
    except json.JSONDecodeError as exc:
        problems.append("%s: invalid JSON: %s" % (label, exc))
        return None
    if not isinstance(data, dict):
        problems.append("%s: JSON not an object" % label)
        return None
    if schema == "verify":
        if set(data.keys()) != VERIFY_KEYS:
            problems.append("%s: verify keys %s" % (label, sorted(data.keys())))
            return None
        if type(data["status"]) is not str or data["status"] != "PASS":
            problems.append("%s: status is not PASS" % label)
        if data["first_failure"] is not None:
            problems.append("%s: first_failure is not null" % label)
        if data["detail"] != "":
            problems.append("%s: detail is not empty" % label)
        if not int_dict_ok(data["counts"], EXPECTED_COUNTS):
            problems.append("%s: counts mismatch" % label)
        if type(data["checks"]) is not int or data["checks"] != EXPECTED_CHECKS:
            problems.append("%s: checks mismatch" % label)
        if type(data["cases"]) is not int or data["cases"] != EXPECTED_CASES:
            problems.append("%s: cases mismatch" % label)
    else:
        if set(data.keys()) != MUTATE_KEYS:
            problems.append("%s: mutate keys %s" % (label, sorted(data.keys())))
            return None
        if type(data["status"]) is not str or data["status"] != "PASS":
            problems.append("%s: status is not PASS" % label)
        if type(data["mutants"]) is not int or data["mutants"] != EXPECTED_MUTANTS:
            problems.append("%s: mutants mismatch" % label)
        if not int_dict_ok(data["kinds"], EXPECTED_KINDS):
            problems.append("%s: kinds mismatch" % label)
        if not int_dict_ok(data["tally"], EXPECTED_TALLY):
            problems.append("%s: tally mismatch" % label)
        if data["every_check_has_semantic_mutant"] is not True:
            problems.append("%s: semantic coverage not true" % label)
        if data["self_test"] != EXPECTED_MUTATE_SELF_TEST:
            problems.append("%s: self_test mismatch" % label)
        if type(data["results"]) is not list or len(data["results"]) != EXPECTED_MUTANTS:
            problems.append("%s: results mismatch" % label)
    return data


def validation_self_test():
    """Feed synthetic child results through validate_child: every bad case must
    yield a problem with no uncaught exception, and the positive controls must
    yield none.  Returns (ok, cases, failures)."""
    J = json.dumps

    def vdict(**kw):
        d = {"status": "PASS", "first_failure": None, "detail": "",
             "counts": EXPECTED_COUNTS, "checks": EXPECTED_CHECKS, "cases": EXPECTED_CASES}
        d.update(kw)
        return d

    def mdict(**kw):
        d = {"status": "PASS", "mutants": EXPECTED_MUTANTS, "kinds": EXPECTED_KINDS,
             "tally": EXPECTED_TALLY, "every_check_has_semantic_mutant": True,
             "self_test": EXPECTED_MUTATE_SELF_TEST,
             "results": [{} for _ in range(EXPECTED_MUTANTS)]}
        d.update(kw)
        return d

    bad_tally = dict(EXPECTED_TALLY)
    bad_tally["KILLED"] = EXPECTED_MUTANTS - 1
    cases = [
        ("invalid-json", 0, b"{bad", b"", "verify", True),
        ("nonzero-exit", 1, J(vdict()).encode(), b"", "verify", True),
        ("nonempty-stderr", 0, J(vdict()).encode(), b"x", "verify", True),
        ("exit0-json-fail", 0, J({"status": "FAIL"}).encode(), b"", "verify", True),
        ("json-null", 0, b"null", b"", "verify", True),
        ("json-missing-status", 0,
         J({"first_failure": None, "detail": "", "counts": EXPECTED_COUNTS,
            "checks": EXPECTED_CHECKS, "cases": EXPECTED_CASES}).encode(), b"", "verify", True),
        ("json-array", 0, b"[]", b"", "verify", True),
        ("invalid-utf8", 0, b"\xff\xfe", b"", "verify", True),
        ("invalid-utf8-stderr", 0, J(vdict()).encode(), b"\xff", "verify", True),
        ("good-verify", 0, J(vdict()).encode(), b"", "verify", False),
        ("wrong-cases", 0, J(vdict(cases=EXPECTED_CASES + 1)).encode(), b"", "verify", True),
        ("extra-key", 0, J(vdict(extra=1)).encode(), b"", "verify", True),
        ("wrong-type", 0, J(vdict(checks="20")).encode(), b"", "verify", True),
        ("good-mutate", 0, J(mdict()).encode(), b"", "mutate", False),
        ("bad-tally", 0, J(mdict(tally=bad_tally)).encode(), b"", "mutate", True),
        ("bad-kinds", 0, J(mdict(kinds={"semantic": 52, "pinned_count": 20, "manifest": 1})).encode(),
         b"", "mutate", True),
    ]
    missing = vdict()
    del missing["detail"]
    cases.append(("missing-key", 0, J(missing).encode(), b"", "verify", True))
    failures = []
    for label, rc, out, err, schema, want_problems in cases:
        problems = []
        try:
            validate_child(label, rc, out, err, schema, problems)
        except Exception as exc:
            failures.append("%s: uncaught %r" % (label, exc))
            continue
        if (len(problems) > 0) != want_problems:
            failures.append("%s: want_problems=%s got %s" % (label, want_problems, problems))
    return (not failures, len(cases), failures)


def build():
    problems = []
    st_ok, st_cases, st_failures = validation_self_test()
    for f in st_failures:
        problems.append("validation self-test: %s" % f)
    receipt = {"scripts": {}, "ast_hygiene": {}, "modes": sorted(MODES),
               "self_test": {"status": "PASS" if st_ok else "FAIL", "cases": st_cases}}
    jobs = {}
    for script in (VERIFY, MUTATE):
        for args in ([], ["--json"]):
            for mode, flags in MODES.items():
                jobs[(script.name, " ".join(args) or "text", mode)] = (script, flags, args)
    probe_jobs = {}
    for script in (VERIFY, MUTATE, SELF):
        for flagset in (["--bogus"], ["-h", "--bogus"]):
            probe_jobs[(script.name, " ".join(flagset))] = (script, MODES["plain"], flagset)
    all_jobs = dict(jobs)
    all_jobs.update(probe_jobs)
    with ThreadPoolExecutor(max_workers=3) as pool:
        done = dict(zip(all_jobs, pool.map(execute, all_jobs.values())))
    for script in (VERIFY, MUTATE):
        entry = {}
        for kind in ("text", "--json"):
            runs = [done[(script.name, kind, mode)] for mode in MODES]
            for mode, (rc, out, err) in zip(MODES, runs):
                if rc != 0:
                    problems.append("%s %s [%s]: exit %d" % (script.name, kind, mode, rc))
                if err:
                    problems.append("%s %s [%s]: stderr not empty" % (script.name, kind, mode))
            if len({r[1] for r in runs}) != 1:
                problems.append("%s %s: stdout differs between modes" % (script.name, kind))
            entry["text" if kind == "text" else "json"] = {
                "sha256": sha(runs[0][1]), "bytes": len(runs[0][1])}
        rc, out, err = done[(script.name, "--json", "plain")]
        schema = "verify" if script == VERIFY else "mutate"
        data = validate_child("%s --json" % script.name, rc, out, err, schema, problems)
        if data is not None:
            entry["summary"] = {k: v for k, v in data.items() if k != "results"}
        receipt["scripts"][script.name] = entry
    flag_probes = {}
    for script in (VERIFY, MUTATE, SELF):
        row = {}
        for flagset in (["--bogus"], ["-h", "--bogus"]):
            key = " ".join(flagset)
            rc, out, err = done[(script.name, key)]
            row[key] = rc
            if rc != 2 or err or b"usage" not in out:
                problems.append("%s %s: flag probe not clean (exit %d)"
                                % (script.name, key, rc))
        flag_probes[script.name] = row
    receipt["flag_probes"] = flag_probes
    for path in sorted(HERE.glob("*.py")):
        row = scan(path)
        receipt["ast_hygiene"][path.name] = row
        if any(row.values()):
            problems.append("%s: hygiene %s" % (path.name, row))
    if any(HERE.rglob("__pycache__")):
        problems.append("__pycache__ present")
    receipt["problems"] = problems
    receipt["status"] = "FAIL" if problems else "PASS"
    return receipt


def sums_text():
    files = sorted(list(HERE.glob("*.py")) + DOCS + [RECEIPT], key=lambda p: p.name)
    return "".join("%s  %s\n" % (sha(p.read_bytes()), p.name) for p in files)


def main(argv):
    if argv not in (["--write"], ["--check"]):
        sys.stdout.write("usage: run_r4.py --write | --check\n")
        return 2
    receipt = build()
    text = json.dumps(receipt, sort_keys=True, indent=1) + "\n"
    if argv == ["--check"]:
        same = RECEIPT.is_file() and RECEIPT.read_text() == text
        sums = SUMS.is_file() and SUMS.read_text() == sums_text()
        ok = receipt["status"] == "PASS" and same and sums
        sys.stdout.write("R4 check %s (runs %s, receipt match %s, sums match %s)\n"
                         % ("PASS" if ok else "FAIL", receipt["status"], same, sums))
        return 0 if ok else 1
    RECEIPT.write_text(text)
    SUMS.write_text(sums_text())
    sys.stdout.write("R4 %s\n%s" % (receipt["status"], "".join(p + "\n" for p in receipt["problems"])))
    return 0 if receipt["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
