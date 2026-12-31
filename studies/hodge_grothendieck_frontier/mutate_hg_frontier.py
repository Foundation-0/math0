#!/usr/bin/env python3
"""Change mathematical inputs and formulas, then require named test failures.

Each source mutation changes one computation or witness in an isolated copy.
Prose mutations and on-disk refusal tests have their own result categories.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
VERIFY = "verify_hg_frontier.py"
RUNNER = "run_r4.py"
CERTS = "hg_frontier_certificates.json"
MANUSCRIPT = "MANUSCRIPT.md"
REPORT = "STUDY_REPORT.md"
SEALS = (CERTS, "R4_RECEIPT.json", "SHA256SUMS.txt")

# Name, group, source fragment, replacement, named check and semantic diagnostic.
MATH = (
    ("Glennie normalization", "v1_t6",
     "return Fraction(T(G8(A, B, C), C), 3)",
     "return Fraction(T(G8(A, B, C), C), 6)",
     "V1 T6 Glennie obstruction", "T6 invariants wrong:"),
    ("Glennie bound", "v1_t6", "** 2, 2592)", "** 2, 5192)",
     "V1 T6 Glennie obstruction", "T6 invariants wrong:"),
    ("associative quadratic operator", "v1_t6",
     "return wmul(wmul(p, q), p)", "return wmul(wmul(p, p), q)",
     "V1 T6 Glennie obstruction", "H8 word expansion"),
    ("Strike-3 input", "v1_strike3_data",
     "def strike3_triples():\n    A = mk((0, 0, 0), e(0), e(0), e(1))",
     "def strike3_triples():\n    A = mk((0, 0, 0), e(0), e(0), e(3))",
     "V1 strike-3 separation", "expected 12 differing entries"),
    ("RR multiplier", "v2_rrlock",
     "if all(2 * k * defect % 12 == 0 for defect in defects)",
     "if all(k * defect % 12 == 0 for defect in defects)",
     "V2 RR additivity", "RR scan differs"),
    ("nef arc quadratic coefficient", "v2_violator",
     "return add(add(f1, scale(m, w)), scale(m * m, f2))",
     "return add(add(f1, scale(m, w)), scale(m, f2))",
     "V2 trace witness", "trace arc is not rank one"),
    ("complementary degree", "v3_truthtable",
     "for v in graded_basis.get(self.d - k, [])",
     "for v in graded_basis.get(k, [])",
     "V3 GOOD", "GOOD D fails"),
    ("primitive degree-one witness", "v3_truthtable",
     "v1 = {idx['l']: F(1), idx['x']: F(-2)}",
     "v1 = {idx['l']: F(1), idx['x']: F(-1)}",
     "V3 W1 witness", "W1: l-2x not in ker"),
    ("hyperbolic Frobenius", "v3_truthtable",
     "H1: {H1: F(1)}, H2: {H2: F(16)}, H3: {H3: F(4)}",
     "H1: {H1: F(4)}, H2: {H2: F(4)}, H3: {H3: F(4)}",
     "V3 W2 hyperbolic witness", "W2 W unexpectedly holds"),
    ("restricted generator", "x_b1",
     "n = g.cup(g.basis_vec(1), g.basis_vec(2))  # h1 h2",
     "n = g.cup(L, L)",
     "X/B1 negative certificate", "h1 h2 must be nonzero and square-zero"),
    ("symmetric witness sign", "x_b1",
     "v[j] = v[j] + F(sign * c)", "v[j] = v[j] + F(c)",
     "X/B1 clause-3 identity-sub-type", "Q8 not distinct"),
    ("Gram parameter", "v3_seidel3a", "def test_seidel():\n    a = F(7)",
     "def test_seidel():\n    a = F(6)",
     "V3 Target 3A", "det values"),
)

PROSE = (
    ("truth-table hypothesis", MANUSCRIPT, "Every row declares `A_alg = A`",
     "Every row declares `A_alg = Q`", "Prose statement pins", "statement changed in MANUSCRIPT.md"),
    ("study premise", REPORT, "The study follows three ways", "The study follows four ways",
     "Prose section digests", "section digest mismatch in STUDY_REPORT.md"),
)

# Name, file, unique replacement (or append when the old text is empty), reason.
REFUSALS = (
    ("bare assertion", VERIFY, "", "\n" + "assert" + " True\n", "assert statement"),
    ("inexact code", VERIFY, "", "\nx = 1" + ".5\n", "inexact literal"),
    ("runner import", RUNNER, "", "\nimport socket\n", "import socket"),
    ("mutator import", "mutate_hg_frontier.py", "", "\nimport socket\n", "import socket"),
    ("inexact certificate", CERTS, '"exact_values": "', '"extra": 1' + '.5, "exact_values": "', "inexact value"),
    ("broken certificate", CERTS, '', "{\n", "certificates: invalid JSON"),
    ("receipt provenance", SEALS[1], "", "", "id-shape"),
    ("prose dash", MANUSCRIPT, "", "\n" + chr(0x2014) + "\n", "em/en-dash"),
    ("prose identifier", MANUSCRIPT, "", "\nABC" + "-123\n", "id-shape"),
    ("prose mention", REPORT, "", "\ncc @" + "someone\n", "at-mention"),
    ("unsupported prose edit", MANUSCRIPT, "Every row declares `A_alg = A`",
     "Every row declares `A_alg = Q`", "statement changed in MANUSCRIPT.md"),
    ("missing deliverable", "README.md", "", "", "missing deliverable README.md"),
)


def copy_bundle(work):
    for name in os.listdir(HERE):
        if name.endswith((".py", ".md")) or name in SEALS:
            path = os.path.join(HERE, name)
            if os.path.isfile(path):
                shutil.copyfile(path, os.path.join(work, name))


def replace(work, name, old, new):
    path = os.path.join(work, name)
    with open(path, encoding="utf-8") as f:
        original = f.read()
    if old and original.count(old) != 1:
        raise ValueError("mutation target occurs %d times in %s" % (original.count(old), name))
    with open(path, "w", encoding="utf-8") as f:
        f.write(original.replace(old, new, 1) if old else original + new)


def run(work, script, *args):
    mode = ["-I", "-B"]
    if sys.flags.optimize:
        mode.append("-O")
    if "error" in sys.warnoptions:
        mode.extend(("-W", "error"))
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", HG_R4_DEPTH="1")
    return subprocess.run([sys.executable, *mode, script, *args], cwd=work,
                          env=env, capture_output=True, timeout=900)


RELATED_FAILURES = {
    "V2 RR additivity": ("V2 J3(Z)",),
    "V3 GOOD": ("V3 W1 witness", "V3 W2 hyperbolic witness"),
    "Prose statement pins": ("Prose section digests",),
}


def named_failure(proc, group, label, diagnostic):
    lines = proc.stdout.decode().splitlines()
    failed = [i for i, line in enumerate(lines) if line.startswith("FAIL " + group + ": ")]
    expected = [i for i in failed if lines[i].startswith("FAIL " + group + ": " + label)
                and i + 1 < len(lines) and diagnostic in lines[i + 1]]
    permitted = (label, *RELATED_FAILURES.get(label, ()))
    return (proc.returncode == 1 and not proc.stderr and bool(expected)
            and not any(line.startswith("ERROR ") for line in lines)
            and all(any(lines[i].startswith("FAIL " + group + ": " + target)
                        for target in permitted) for i in failed))


def diagnostic(proc):
    return (proc.stdout + proc.stderr).decode()[-900:].strip()


def semantic_test(work, case, prose=False):
    if prose:
        name, file, old, new, label, reason = case
        group = "prose_bind"
    else:
        name, group, old, new, label, reason = case
        file = VERIFY
    replace(work, file, old, new)
    proc = run(work, VERIFY, "--group", group)
    passed = named_failure(proc, group, label, reason)
    family = "prose" if prose else "math"
    return ("killed " + family + " " + name if passed else "FAILED " + name + ": " + diagnostic(proc),
            passed)


def snapshot(work, names=SEALS):
    state = {}
    for name in names:
        path = os.path.join(work, name)
        with open(path, "rb") as f:
            state[name] = (f.read(), os.fstat(f.fileno()).st_mtime_ns)
    return state


def refusal(work, case):
    title, file, old, new, reason = case
    path = os.path.join(work, file)
    if file == "README.md":
        os.remove(path)
    elif file == SEALS[1]:
        with open(path, encoding="utf-8") as f:
            data = json.load(f)
        data["note"] = "ABC" + "-123"
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f)
    else:
        replace(work, file, old, new)
    before = snapshot(work)
    proc = run(work, RUNNER, "--write", "--jobs", "1")
    after = snapshot(work)
    record = os.path.join(work, "R4_FAILURE.json")
    if proc.returncode == 1 and not proc.stderr and before == after and os.path.isfile(record):
        with open(record, encoding="utf-8") as f:
            data = json.load(f)
        if data["status"] == "FAIL" and any(reason in line for line in data["errors"]):
            return "refused " + title + " (" + reason + ")", True
    return "FAILED refusal " + title + ": " + diagnostic(proc), False


def pristine(work):
    proc = run(work, RUNNER, "--write", "--jobs", "2")
    if proc.returncode or proc.stderr or not proc.stdout.startswith(b"R4 PASS: "):
        return "FAILED pristine write: " + diagnostic(proc), False
    path = os.path.join(work, CERTS)
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
    data["certificates"]["v1_t6.q8"]["value"] = [-5, 1]
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f)
    before = snapshot(work)
    proc = run(work, RUNNER, "--check", "--jobs", "1")
    if (proc.returncode != 1 or proc.stderr or before != snapshot(work)
            or proc.stdout != b"FAIL: checksum mismatch: hg_frontier_certificates.json\n"):
        return "FAILED read-only check on tampered certificate: " + diagnostic(proc), False
    oracle = run(work, "independent_checks.py")
    if (oracle.returncode != 1 or oracle.stderr
            or b"FAIL v1_t6.q8: value mismatch:" not in oracle.stdout):
        return "FAILED independent value check of tampered certificate: " + diagnostic(oracle), False
    return "passed control pristine write and read-only refusal of a changed certificate", True


def execute(task):
    family, case = task
    try:
        with tempfile.TemporaryDirectory(prefix="hg_mutation_") as work:
            copy_bundle(work)
            if family == "refusal":
                return refusal(work, case)
            if family == "control":
                return pristine(work)
            return semantic_test(work, case, prose=(family == "prose"))
    except (OSError, ValueError, subprocess.TimeoutExpired) as err:
        title = case[0] if case else family
        return "FAILED %s: %s: %s" % (title, type(err).__name__, err), False


def main():
    argv = sys.argv[1:]
    jobs = 2
    if argv:
        if len(argv) != 2 or argv[0] != "--jobs" or argv[1] not in ("1", "2"):
            sys.stderr.write("usage: mutate_hg_frontier.py [--jobs 1..2]\n")
            return 2
        jobs = int(argv[1])
    tasks = ([("math", case) for case in MATH] + [("prose", case) for case in PROSE]
             + [("refusal", case) for case in REFUSALS] + [("control", ())])
    if jobs == 1:
        results = list(map(execute, tasks))
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(execute, tasks))
    for message, _ in results:
        print(message)
    passed = sum(ok for _, ok in results)
    print("%s: %d/%d mutation, refusal and control cases" %
          ("PASS" if passed == len(tasks) else "FAIL", passed, len(tasks)))
    return int(passed != len(tasks))


if __name__ == "__main__":
    sys.exit(main())
