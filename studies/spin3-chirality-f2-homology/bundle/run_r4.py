"""Complete reproducibility run.

Usage: run_r4.py (--write | --check) [--jobs N]

  --write   run everything; if every test passes, replace R4_RECEIPT.json and
            SHA256SUMS.txt
  --check   run everything again and compare with the two stored files

The run starts with the verifier.  If it does not pass, the run stops there.
Then follow: the verifier (text and JSON output) and the perturbation suite in
three interpreter modes, whose outputs are compared; recomputation of the
certificate and comparison of its raw bytes; attempts to seal false statements
and weakened checks; command line and tampering tests; a syntax tree scan; a
format scan of all files including the receipt; and the absence of bytecode
caches.

The two seals are first written to staging files and moved into place only
after a complete pass.  A failed --write leaves them untouched and stores its
diagnostics in R4_FAILURE.json, which is not part of the sealed bundle and is
removed by the next successful --write, before the seals are moved.

--write needs a usable path for R4_FAILURE.json.  This is tested at the start and
again before the seals are moved; if a directory or another special file is in the
way, the run stops with exit code 1.  Missing inputs and errors of the file system
are reported like failed tests.  If the diagnostics cannot be stored they are
printed instead.
"""
import ast
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFY, MUTATE, SELF = "verify_spin3_homology.py", "mutate_spin3_homology.py", "run_r4.py"
CERT = "spin3_chirality_homology_certificates.json"
DOCS = ("MANUSCRIPT.md", "STUDY_REPORT.md")
RECEIPT, SUMS, FAILURE = "R4_RECEIPT.json", "SHA256SUMS.txt", "R4_FAILURE.json"
INPUTS = (VERIFY, MUTATE, SELF, CERT) + DOCS
MODES = {"plain": ["-I", "-B"], "optimized": ["-I", "-O", "-B"], "warnings": ["-I", "-B", "-W", "error"]}
# Exact sizes.  Any other number, larger or smaller, is an error.
EXPECTED = {"checks": 41, "cases": 52993, "facts": 164}
EXPECTED_PERTURBATIONS = {"data": 80, "source": 63, "text": 49}
EXPECTED_RESEAL = 15
IMPORTS = {
    VERIFY: {"hashlib", "json", "re", "sys", "fractions.Fraction", "itertools.combinations",
             "itertools.permutations", "itertools.product", "math.gcd", "math.isqrt",
             "pathlib.Path"},
    MUTATE: {"ast", "copy", "json", "subprocess", "sys", "tempfile",
             "concurrent.futures.ProcessPoolExecutor", "pathlib.Path"},
    SELF: {"ast", "hashlib", "json", "re", "subprocess", "sys", "tempfile",
           "concurrent.futures.ThreadPoolExecutor", "pathlib.Path"},
}
# Generic formats that do not belong in a distributed file.  Searches for private
# names are not part of this bundle; they need a list that must not be published.
FORMATS = {
    "unix_home_path": r"/(?:home|Users)/[A-Za-z0-9._-]+/",
    "windows_home_path": r"[A-Za-z]:\\+Users\\+",
    "email_address": r"[A-Za-z0-9._%+-]+@[A-Za-z0-9-]+\.[A-Za-z]{2,}",
    "outside_ascii": r"[^\x00-\x7f]",
}
DASHES = r"[\u2013\u2014]"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(name):
    return HERE.joinpath(name).read_bytes()


def execute(job):
    script, flags, args = job
    try:
        p = subprocess.run([sys.executable] + flags + [str(script)] + args, capture_output=True,
                           timeout=600)
    except subprocess.TimeoutExpired:
        return -1, b"", b"time limit exceeded"
    return p.returncode, p.stdout, p.stderr


def parsed(out):
    """The JSON object printed by a child process, or None."""
    try:
        value = json.loads(out)
    except ValueError:
        return None
    return value if isinstance(value, dict) else None


def diagnostics(result):
    """Description of one child process, kept separately for every mode."""
    rc, out, err = result

    def tail(data):
        return data.decode("utf-8", "replace").replace(str(HERE), ".")[-600:]
    return {"exit": rc, "stdout_bytes": len(out), "stdout_sha256": sha(out),
            "stdout_tail": tail(out), "stderr_bytes": len(err), "stderr_tail": tail(err),
            "stdout_is_json": parsed(out) is not None}


def tamper_test(change):
    """Run one script on a changed copy of the inputs in a scratch directory."""
    script, args, name, old, new = change
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        for f in INPUTS:
            data = read(f)
            if f == name:
                if data.count(old) < 1:
                    return "anchor missing"
                data = data.replace(old, new, 1)
            base.joinpath(f).write_bytes(data)
        rc, out, err = execute((base.joinpath(script), MODES["plain"], args))
    if args == ["--json"]:
        rep = parsed(out) or {}
        last = "%s at %s" % (rep.get("status"), rep.get("first_failure"))
    else:
        last = out.decode().strip().split("\n")[-1].split(":")[0]
    return "exit %d, %s, stderr %d" % (rc, last, len(err))


def scan_code(name):
    """Count forbidden constructs in one Python file."""
    row = {"assert": 0, "float_or_complex_constant": 0, "float_or_complex_name": 0,
           "true_division": 0, "foreign_import": 0}
    for node in ast.walk(ast.parse(read(name))):
        if isinstance(node, ast.Assert):
            row["assert"] += 1
        elif isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            row["float_or_complex_constant"] += 1
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            row["float_or_complex_name"] += 1
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            row["true_division"] += 1
        elif isinstance(node, ast.Import):
            row["foreign_import"] += sum(a.name not in IMPORTS[name] for a in node.names)
        elif isinstance(node, ast.ImportFrom):
            row["foreign_import"] += sum("%s.%s" % (node.module, a.name) not in IMPORTS[name]
                                         for a in node.names)
    return row


def scan_formats(name, data):
    """Number of matches of every generic format; dashes are counted in prose."""
    text = data.decode("utf-8", "replace")
    row = {k: len(re.findall(p, text)) for k, p in FORMATS.items()}
    if name in DOCS:
        row["dashes"] = len(re.findall(DASHES, text))
    return row


def refuse(token):
    raise ValueError("inexact number %s" % token)


def child_tasks():
    tasks = {}
    for mode, flags in MODES.items():
        # longest first, so that the workers stay busy
        tasks[("mutate_json", mode)] = (HERE.joinpath(MUTATE), flags, ["--json"])
    tasks[("reseal", "plain")] = (HERE.joinpath(MUTATE), MODES["plain"], ["--json", "--reseal"])
    for mode, flags in MODES.items():
        tasks[("verify_text", mode)] = (HERE.joinpath(VERIFY), flags, [])
        if mode != "plain":  # the plain JSON run is the first stage
            tasks[("verify_json", mode)] = (HERE.joinpath(VERIFY), flags, ["--json"])
    tasks[("emit", "plain")] = (HERE.joinpath(VERIFY), MODES["plain"], ["--emit"])
    usage = {VERIFY: [["--bogus"], ["-h"], ["--json", "--facts"]],
             MUTATE: [["--bogus"], ["--jobs"], ["--jobs", "0"], ["--json", "--json"]],
             SELF: [[], ["--bogus"], ["--write", "--check"], ["--check", "--jobs", "x"]]}
    for name, lists in usage.items():
        for args in lists:
            tasks[("usage", "%s %s" % (name, " ".join(args)))] = (HERE.joinpath(name),
                                                                  MODES["plain"], args)
    return tasks


CHANGES = {
    "certificate": (VERIFY, [], CERT, b'"norm":3', b'"norm":4'),
    "manuscript": (VERIFY, [], DOCS[0], b"P2.min_degree_centred = 9", b"P2.min_degree_centred = 8"),
    "not_json": (VERIFY, [], CERT, b"{", b"["),
    "failing_baseline": (MUTATE, ["--json"], VERIFY, b"w = 4 * l * (2 * l + 1)",
                         b"w = 8 * l * (2 * l + 1)"),
}
TAMPERED = {"certificate": "exit 1, RESULT FAIL, stderr 0",
            "manuscript": "exit 1, RESULT FAIL, stderr 0",
            "not_json": "exit 1, RESULT ERROR, stderr 0",
            "failing_baseline": "exit 1, BASELINE_FAIL at p1_jacobian, stderr 0"}


def build(jobs):
    """Run everything.  Returns (receipt, diagnostics of failed child processes)."""
    problems, failed = [], {}

    def need(cond, msg):
        if not cond:
            problems.append(msg)

    absent = [n for n in INPUTS if not HERE.joinpath(n).is_file()]
    if absent:
        return ({"status": "FAIL", "stage": "inputs", "missing": absent,
                 "problems": ["input missing or not a regular file: %s" % n for n in absent]}, {})
    inputs = {n: sha(read(n)) for n in INPUTS}
    first = execute((HERE.joinpath(VERIFY), MODES["plain"], ["--json"]))
    ver = parsed(first[1]) or {}
    if first[0] != 0 or first[2] or ver.get("status") != "PASS":
        problems.append("the verifier does not pass: %s: %s" % (ver.get("first_failure"),
                                                               ver.get("detail")))
        return ({"status": "FAIL", "stage": "verifier", "problems": problems,
                 "verifier": {k: ver.get(k) for k in ("status", "first_failure", "detail")}},
                {"verify_json [plain]": diagnostics(first)})

    tasks = child_tasks()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        done = dict(zip(tasks, pool.map(execute, tasks.values())))
        tampered = dict(zip(CHANGES, pool.map(tamper_test, CHANGES.values())))
    done[("verify_json", "plain")] = first

    receipt = {"modes": {k: " ".join(v) for k, v in MODES.items()}, "outputs": {},
               "modes_agree": {}, "inputs": inputs}
    reports = {}
    for kind in ("verify_text", "verify_json", "mutate_json"):
        for mode in MODES:
            rc, out, err = done[(kind, mode)]
            good = rc == 0 and not err
            need(good, "%s [%s]: exit %d, stderr %d bytes" % (kind, mode, rc, len(err)))
            if kind != "verify_text":
                reports[(kind, mode)] = parsed(out)
                need(reports[(kind, mode)] is not None, "%s [%s]: output is not JSON" % (kind, mode))
                good = good and reports[(kind, mode)] is not None
            if not good:
                failed["%s [%s]" % (kind, mode)] = diagnostics(done[(kind, mode)])
        same = len({done[(kind, m)][1] for m in MODES}) == 1
        if kind != "verify_text":
            values = [reports[(kind, m)] for m in MODES]
            same = same and values[0] is not None and all(v == values[0] for v in values)
        need(same, "%s: outputs of the modes differ" % kind)
        if not same:
            for m in MODES:
                failed["%s [%s]" % (kind, m)] = diagnostics(done[(kind, m)])
        receipt["modes_agree"][kind] = same
        receipt["outputs"][kind] = sha(done[(kind, "plain")][1])

    size = {"checks": len(ver.get("checks", {})), "cases": ver.get("cases"), "facts": ver.get("facts")}
    need(size == EXPECTED, "size of the verifier run: %s, expected %s" % (size, EXPECTED))
    # a mode that could not be parsed does not hide the reports of the others
    mut = next((reports[("mutate_json", m)] for m in MODES if reports[("mutate_json", m)]), {})
    n = sum(EXPECTED_PERTURBATIONS.values())
    need(mut.get("status") == "PASS", "perturbation status")
    need(mut.get("perturbations") == n and mut.get("kinds") == EXPECTED_PERTURBATIONS,
         "number of perturbations: %s, expected %d" % (mut.get("perturbations"), n))
    need(mut.get("tally") == {"REJECTED": n, "SURVIVED": 0, "MISATTRIBUTED": 0, "EXCEPTION": 0,
                              "BAD_ANCHOR": 0}, "perturbation tally")
    need(mut.get("checks_without_perturbation") == [], "check without perturbation")
    receipt["verifier"] = {k: ver.get(k) for k in ("status", "checks", "cases", "facts")}
    receipt["perturbations"] = {k: mut.get(k) for k in ("status", "perturbations", "kinds", "tally",
                                                       "checks_without_perturbation")}
    seal = parsed(done[("reseal", "plain")][1]) or {}
    good = (done[("reseal", "plain")][0] == 0 and not done[("reseal", "plain")][2]
            and seal.get("status") == "PASS"
            and seal.get("cases") == seal.get("rejected") == EXPECTED_RESEAL)
    need(good, "attempts to seal false statements: %s of %s refused, expected %d"
         % (seal.get("rejected"), seal.get("cases"), EXPECTED_RESEAL))
    if not good:
        failed["reseal [plain]"] = diagnostics(done[("reseal", "plain")])
    receipt["fresh_writes_refused"] = {k: seal.get(k) for k in ("status", "cases", "rejected")}

    rc, out, err = done[("emit", "plain")]
    same = rc == 0 and not err and out == read(CERT)
    need(same, "recomputed certificate differs")
    receipt["certificate_recomputed_identically"] = same
    receipt["usage_tests"] = {}
    for (kind, label), (rc, out, err) in done.items():
        if kind == "usage":
            ok = rc == 2 and not err and out.startswith(b"usage: ")
            need(ok, "usage test: %s" % label)
            receipt["usage_tests"][label.strip()] = "exit 2 with usage line" if ok else "FAIL"
    need(tampered == TAMPERED, "tampering tests: %s" % tampered)
    receipt["tampering_tests"] = tampered
    receipt["syntax_scan"] = {}
    for name in (VERIFY, MUTATE, SELF):
        row = scan_code(name)
        receipt["syntax_scan"][name] = row
        need(not any(row.values()), "syntax scan %s: %s" % (name, row))
    receipt["format_scan"] = {name: scan_formats(name, read(name)) for name in INPUTS}
    receipt["format_scan"][RECEIPT] = {k: 0 for k in FORMATS}  # confirmed below
    for name, row in receipt["format_scan"].items():
        need(not any(row.values()), "format scan %s: %s" % (name, row))
    for name in DOCS:
        text = read(name).decode()
        need(all(t in text for t in ("`N0`", "`N1_prov`", "`N2_prov`")), "novelty tags in %s" % name)
    try:
        json.loads(read(CERT), parse_float=refuse, parse_constant=refuse)
    except ValueError as exc:
        need(False, "certificate: %s" % exc)
    caches = sum(1 for _ in HERE.rglob("__pycache__")) + sum(1 for _ in HERE.rglob("*.pyc"))
    need(caches == 0, "bytecode caches present")
    receipt["pycache"] = caches
    need(inputs == {n: sha(read(n)) for n in INPUTS}, "an input changed during the run")
    receipt["problems"] = problems
    receipt["status"] = "FAIL" if problems else "PASS"
    row = scan_formats(RECEIPT, receipt_text(receipt).encode())
    if any(row.values()):
        problems.append("format scan %s: %s" % (RECEIPT, row))
        receipt["format_scan"][RECEIPT] = row
        receipt["status"] = "FAIL"
    return receipt, failed


def receipt_text(receipt):
    return json.dumps(receipt, sort_keys=True, indent=1) + "\n"


def sums_text(receipt):
    """Checksum file for the tested inputs together with the given receipt."""
    sums = dict(receipt["inputs"])
    sums[RECEIPT] = sha(receipt_text(receipt).encode())
    return "".join("%s  %s\n" % (sums[n], n) for n in sorted(sums))


def described(exc):
    """Short description of an exception, without absolute paths."""
    trace, line = exc.__traceback__, 0
    while trace is not None:
        if trace.tb_frame.f_code.co_filename == __file__:
            line = trace.tb_lineno
        trace = trace.tb_next
    return {"type": type(exc).__name__, "message": str(exc).replace(str(HERE), "."),
            "raised_from": "%s:%d" % (SELF, line)}


def failed_stage(stage, exc):
    """Report for a run that was stopped by an exception."""
    row = described(exc)
    return {"status": "FAIL", "stage": stage, "error": row,
            "problems": ["%s: %s: %s" % (stage, row["type"], row["message"])]}


def staging(name, suffix="staged"):
    return HERE.joinpath(".%s.%s" % (name, suffix))


def discard(paths):
    """Remove files made by this run; an error here must not hide another one."""
    for path in paths:
        try:
            path.unlink(missing_ok=True)
        except OSError:
            pass


def failure_path_problem():
    """Why R4_FAILURE.json cannot be stored, or None if it can.

    The path must be free or a regular file, and a file staged next to it must be
    writable, because the diagnostics are moved into place from there."""
    path, probe = HERE.joinpath(FAILURE), staging(FAILURE)
    try:
        if path.is_symlink() or path.exists() and not path.is_file():
            return "%s is occupied by something that is not a regular file" % FAILURE
        probe.write_bytes(b"")
        probe.unlink()
    except OSError as exc:
        return "%s cannot be written: %s" % (FAILURE, type(exc).__name__)
    return None


def store(texts, obsolete=()):
    """Write all files to staging names, then move them into place.

    Copies of the old files are staged as well.  If anything fails, files that were
    already replaced are restored from these copies.  Obsolete files are removed
    after the staging and before the first move, so nothing is left to do after the
    last move and an error can always be answered by restoring."""
    made, moved = [], []
    old = {n: read(n) if HERE.joinpath(n).is_file() else None for n in texts}
    try:
        for n in texts:
            for suffix, data in (("staged", texts[n].encode()), ("previous", old[n])):
                if data is not None:
                    staging(n, suffix).write_bytes(data)
                    made.append(staging(n, suffix))
        for n in obsolete:
            HERE.joinpath(n).unlink(missing_ok=True)
        for n in texts:
            staging(n).replace(HERE.joinpath(n))
            moved.append(n)
    except BaseException:
        for n in moved:
            try:
                if old[n] is None:
                    HERE.joinpath(n).unlink()
                else:
                    staging(n, "previous").replace(HERE.joinpath(n))
            except OSError:  # keep the copy of a file that could not be restored
                made = [path for path in made if path != staging(n, "previous")]
        raise
    finally:
        discard(made)


def seals():
    """Current contents of the two seals; None for a seal that cannot be read."""
    out = {}
    for n in (RECEIPT, SUMS):
        try:
            out[n] = read(n)
        except OSError:
            out[n] = None
    return out


def record_failure(receipt, failed, before):
    """Store the diagnostics of a failed --write, or print them; returns the lines."""
    text = json.dumps(dict(receipt, child_processes=failed), sort_keys=True, indent=1) + "\n"
    lines = ["previous seals untouched: %s" % (seals() == before)]
    problem = failure_path_problem()
    if problem is None:
        try:
            store({FAILURE: text})
            return lines + ["diagnostics in %s" % FAILURE]
        except OSError as exc:
            problem = "%s cannot be written: %s" % (FAILURE, type(exc).__name__)
    return lines + ["diagnostics not stored: %s" % problem, "DIAGNOSTICS", text.rstrip("\n")]


def parse(argv):
    mode, jobs, i = None, 1, 0
    while i < len(argv):
        if argv[i] in ("--write", "--check") and mode is None:
            mode = argv[i]
        elif argv[i] == "--jobs" and i + 1 < len(argv) and argv[i + 1] in map(str, range(1, 65)):
            jobs = int(argv[i + 1])
            i += 1
        else:
            return None
        i += 1
    return (mode, jobs) if mode else None


def summary(receipt):
    if "stage" in receipt:
        return ["stopped at stage: %s; the run is incomplete" % receipt["stage"]]
    agree = receipt["modes_agree"]
    return ["verifier: %d checks, %s cases, %s facts" % (
                len(receipt["verifier"]["checks"] or {}), receipt["verifier"]["cases"],
                receipt["verifier"]["facts"]),
            "outputs of the %d modes agree: %s" % (len(MODES), ", ".join(
                "%s %s" % (k, "yes" if agree[k] else "NO") for k in sorted(agree))),
            "perturbations: %s of exactly %d, tally %s" % (
                receipt["perturbations"]["perturbations"], sum(EXPECTED_PERTURBATIONS.values()),
                json.dumps(receipt["perturbations"]["tally"], sort_keys=True)),
            "fresh writes of false bundles refused: %s of exactly %d" % (
                receipt["fresh_writes_refused"]["rejected"], EXPECTED_RESEAL),
            "PYCACHE=%d" % receipt["pycache"]]


def main(argv):
    opts = parse(argv)
    if opts is None:
        sys.stdout.write("usage: run_r4.py (--write | --check) [--jobs N]\n")
        return 2
    mode, jobs = opts
    before, failed = seals(), {}
    problem = failure_path_problem() if mode == "--write" else None
    if problem is not None:
        receipt = {"status": "FAIL", "stage": "failure path", "problems": [problem]}
    else:
        try:
            receipt, failed = build(jobs)
        except Exception as exc:
            receipt = failed_stage("tests", exc)
    if mode == "--write" and receipt["status"] == "PASS":
        # the run takes a while, so the path is tested again before the commit
        problem = failure_path_problem()
        if problem is not None:
            receipt = {"status": "FAIL", "stage": "failure path", "problems": [problem]}
        else:
            try:
                store({RECEIPT: receipt_text(receipt), SUMS: sums_text(receipt)}, [FAILURE])
            except Exception as exc:
                receipt = failed_stage("commit", exc)
    ok = receipt["status"] == "PASS"
    lines = summary(receipt) + ["PROBLEM " + p for p in receipt["problems"]]
    for name, row in failed.items():
        lines.append("CHILD %s: exit %d, stdout %d bytes (JSON: %s), stderr %d bytes" % (
            name, row["exit"], row["stdout_bytes"], row["stdout_is_json"], row["stderr_bytes"]))
    if mode == "--write" and ok:
        lines.append("R4 WRITE PASS")
    elif mode == "--write":
        lines += record_failure(receipt, failed, before)
        lines.append("R4 WRITE FAIL")
    else:
        r = s = False
        if ok:
            r = before[RECEIPT] == receipt_text(receipt).encode()
            s = before[SUMS] == sums_text(receipt).encode()
        ok = ok and r and s
        lines.append("receipt identical: %s" % r)
        lines.append("checksums identical: %s" % s)
        lines.append("R4 CHECK %s" % ("PASS" if ok else "FAIL"))
    sys.stdout.write("\n".join(lines) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
