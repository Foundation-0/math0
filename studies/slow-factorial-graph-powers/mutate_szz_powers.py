"""Mutation suite: every mutant must fail first at its assigned check.

Semantic mutants must fail on a mathematical condition (not on a case count);
pinned-count mutants alter one pinned count each and must fail on that count.
All mutants execute entirely in memory via stdin; no disk writes.
Usage: mutate_szz_powers.py [--json]
"""
import json
import subprocess
import sys
import warnings
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
TARGET = HERE / "verify_szz_powers.py"

# Pinned mutation-kind inventory, verified independently here and by run_r4.py.
EXPECTED_KINDS = {"semantic": 53, "pinned_count": 20, "manifest": 1}
EXPECTED_SELF_TEST_CASES = 18


def child_flags():
    """Interpreter flags for mutant children: propagate -I -B, -O/-OO, -W error."""
    flags = ["-I", "-B"]
    if sys.flags.optimize == 1:
        flags.append("-O")
    elif sys.flags.optimize >= 2:
        flags.append("-OO")
    if any(action == "error" for action, *_ in warnings.filters):
        flags.extend(["-W", "error"])
    return flags


SEMANTIC = [
    # decode
    ("decode", "pool = list(A) + representatives(dr, A, n)", "pool = list(A)"),
    ("decode", "dr[u][w] <= 1 and dr[w][v] <= r", "dr[u][w] <= 1 and dr[w][v] <= r + 1"),
    # relabel
    ("relabel", "seen.setdefault(tuple(dr[w][a] for a in A), w)",
     "seen.setdefault(tuple(dr[w][a] for a in A) + (w,), w)"),
    # partitions
    ("partitions", "comb(n - 1, m - 1)", "comb(n - 1, m)"),
    ("partitions", "factorial(n) * 2 ** n, \"comp", "factorial(n), \"comp"),
    # auxiliary: K_2 collision, w-notin-A guard, empty auxiliary graph, corrected bound
    ("auxiliary", "need(trace(0) == trace(1), \"K_2 collision not reproduced\")",
     "need(trace(0) != trace(1), \"K_2 collision not reproduced\")"),
    ("auxiliary", "outside = [w for w in range(n) if w not in A_set]",
     "outside = [w for w in range(n)]"),
    ("auxiliary", "return frozenset(\n                            (a, i) for a in A for i in range(1, r + 1) if d[w][a] <= i)",
     "return frozenset()"),
    ("auxiliary", "need(len(all_profiles) <= len(outside_traces) + len(A),",
     "need(len(all_profiles) <= len(outside_traces),"),
    ("auxiliary", "rec = r + 1\n                            for i in range(1, r + 1):",
     "rec = 0\n                            for i in range(1, r + 1):"),
    # binomial_sum
    ("binomial_sum", "(S + 1) * (2 * c) ** (n + S)", "(S + 1) * c ** (n + S)"),
    # subdivision_power
    ("subdivision_power", "if d[u][v] <= ell + 1]", "if d[u][v] <= ell]"),
    ("subdivision_power", "if d[u][v] <= ell + 1]", "if d[u][v] <= 2 * ell + 2]"),
    # closure: degree-1 factor removed from the larger (N = 6,7,8) calculation,
    # factor-effectiveness inversion, intrinsic description, collision pair
    ("closure", "continue  # infeasible partition contributes 0\n                for b1 in range(N - a - b + 1):\n                    ways = comb(N, a) * comb(N - a, b) * comb(N - a - b, b1)\n                    encoded += ways * comb(a, 2) ** b * a ** b1",
     "continue  # infeasible partition contributes 0\n                for b1 in range(N - a - b + 1):\n                    ways = comb(N, a) * comb(N - a, b) * comb(N - a - b, b1)\n                    encoded += ways * comb(a, 2) ** b"),
    ("closure", "need(encoded_no_b1 < encoded, \"degree-1 factor has no effect\")",
     "need(encoded_no_b1 > encoded, \"degree-1 factor has no effect\")"),
    ("closure", "any(nb[v] - A or len(nb[v]) > 2 for v in rest)",
     "any(len(nb[v]) > 2 for v in rest)"),
    ("closure", "need(f1 in direct4 and f2 in direct4, \"collision pair not in class\")",
     "need(f1 in direct4 and f2 not in direct4, \"collision pair not in class\")"),
    # forest_bound
    ("forest_bound", "need(size <= 2 ** N * (N + 1) ** (N - 1) * N ** (N // ell), \"forest bound\")",
     "need(size <= N ** (N // ell), \"forest bound\")"),
    ("forest_bound", "need(bound < total,", "need(bound < total // 2,"),
    # first_moment
    ("first_moment", "n ** a * p ** len(K)", "n * p ** len(K)"),
    ("first_moment", "n ** a * p ** len(K)", "n ** a * p ** (3 * len(K))"),
    # case_one
    ("case_one", ">= c0 * N, \"case", ">= 3 * c0 * N, \"case"),
    ("case_one", "== (1 + eps) * b + a, \"exp", "== (1 + eps) * b - a, \"exp"),
    # case_two: feasibility guard boundary, inequality corruption
    ("case_two", "2 ** (8 * N + j", "2 ** (8 * N - 2 * N * j + j"),
    ("case_two", "need(falling == 0, \"feasibility guard: b > C(a,2) must give 0\")",
     "need(falling == 1, \"feasibility guard: b > C(a,2) must give 0\")"),
    ("case_two", "need(left <= right, \"case 2 inequality\")",
     "need(right <= left, \"case 2 inequality\")"),
    # dyadic_sum: bound corruption, tail ratio, non-dyadic exponent
    ("dyadic_sum", "need((1 + j) ** 48 <= 2 ** (j + 256), \"C1 bound dyadic\")",
     "need((1 + j) ** 48 <= 2 ** (j + 200), \"C1 bound dyadic\")"),
    ("dyadic_sum", "need(Q(72, 71) ** 48 <= 2, \"tail ratio\")",
     "need(Q(72, 71) ** 48 <= 1, \"tail ratio\")"),
    ("dyadic_sum", "need((k + 2) ** 48 <= 2 ** (256 + k), \"C1 bound non-dyadic\")",
     "need((k + 2) ** 48 <= 2 ** (200 + k), \"C1 bound non-dyadic\")"),
    # edge_moments
    ("edge_moments", "4 * comb(n, 2) >= n * n", "2 * comb(n, 2) >= n * n"),
    ("edge_moments", "var == 6 * p * (1 - p)", "var == 6 * p"),
    # traces
    ("traces", "A = set(range(size))", "A = set(range(size - 2))"),
    # upper_distinct
    ("upper_distinct", "if trace not in seen:", "if trace is not None:"),
    # falling
    ("falling", "2 ** t * falling >= x ** t", "falling >= x ** t"),
    # constants: exp_bounds upper bound corruption, term lower bound removal
    ("constants", "need(terms >= 2 * x, \"exp_bounds: terms too small for tail factor 2\")\n    tail = term * x * Q(1, terms) * Q(2)",
     "need(terms >= 2 * x, \"exp_bounds: terms too small for tail factor 2\")\n    tail = term * x * Q(1, terms)"),
    ("constants", "need(terms >= required_min_terms(x),",
     "need(terms >= 0,"),
    ("constants", "[1] < 11", "[1] < 10"),
    ("constants", "<= 3 * n * L", "<= 2 * n * L"),
    ("constants", "e_low ** N * factorial(N)", "2 ** N * factorial(N)"),
    # fixed_r_threshold: threshold direction, nonterminal bound (r-2)b variant,
    # tightened bound, rigidity uniqueness, essentiality
    ("fixed_r_threshold", "need(lhs > rhs0,", "need(lhs < rhs0,"),
    ("fixed_r_threshold", "need(lhs < rhs1,", "need(lhs > rhs1,"),
    ("fixed_r_threshold", "need(rhs1 > rhs0 > 0,", "need(rhs1 < rhs0 > 0,"),
    ("fixed_r_threshold", "need(s <= (r - 1) * b, \"minimal realization bound s <= (r-1)b\")",
     "need(s <= (r - 2) * b, \"minimal realization bound s <= (r-1)b\")"),
    ("fixed_r_threshold", "need(s <= (r - 1) * b, \"minimal realization bound s <= (r-1)b\")",
     "need(s <= (r - 1) * b - 1, \"minimal realization bound s <= (r-1)b\")"),
    ("fixed_r_threshold", "need(uniq == [w], \"rigidity: path position not unique\")",
     "need(uniq == [], \"rigidity: path position not unique\")"),
    ("fixed_r_threshold", "need(i + d[w][x] == L, \"nonterminal not on a shortest witness path\")",
     "need(i + d[w][x] == L + 1, \"nonterminal not on a shortest witness path\")"),
    # branch_split: elementary factorial bound, case a <= N/M, prefactor,
    # refined count direction
    ("branch_split", "need(N ** N <= 3 ** N * factorial(N), \"elementary N^N <= 3^N N!\")",
     "need(N ** N <= 2 ** N * factorial(N), \"elementary N^N <= 3^N N!\")"),
    ("branch_split", "need(a ** (N - a) * M ** N <= N ** N, \"branch split case a <= N/M\")",
     "need(a ** (N - a) * M ** N <= N ** (N - 1), \"branch split case a <= N/M\")"),
    ("branch_split", "need(N * 4 ** N * (N + 1) ** (N - 1) <= 3 * 12 ** N * factorial(N),",
     "need(N * 4 ** N * (N + 1) ** (N - 1) <= 3 * 12 ** (N - 1) * factorial(N),"),
    ("branch_split", "need(size <= 4 ** N * (N + 1) ** (N - 1) * best, \"refined branch count\")",
     "need(size >= 4 ** N * (N + 1) ** (N - 1) * best, \"refined branch count\")"),
    # subprocess_rules: object-schema verdict, exit/status consistency, detail channel
    ("subprocess_rules", "return (\"CRASHED\", \"JSON not an object\")",
     "return (\"KILLED\", \"JSON not an object\")"),
    ("subprocess_rules", "if status != \"PASS\":", "if status == \"PASS\":"),
    ("subprocess_rules", "by_count = detail.startswith(\"case count\")",
     "by_count = not detail.startswith(\"case count\")"),
]


def mutants(source):
    block = source[source.index("PINNED = {"):]
    block = block[:block.index("}")]
    rows = [("semantic", c, a, b) for c, a, b in SEMANTIC]
    first = None
    for line in block.splitlines()[1:]:
        name, value = line.strip().rstrip(",").split(": ")
        first = first or line + "\n"
        rows.append(("pinned_count", name.strip('"'), line,
                     line.replace(value, str(int(value) + 1))))
    rows.append(("manifest", "manifest", first, ""))
    return rows


def judge(kind, check, rc, out_bytes, err_bytes):
    """Strict verdict for one mutant child run; never raises.  Returns
    (result, detail).  KILLED requires consistent failure reporting:
    rc == 1, empty stderr, stdout decoding as strict UTF-8 to a JSON object
    with status == "FAIL", first_failure == check, and the detail channel
    matching the kind ("case count ..." exactly for pinned_count mutants).
    Exit 0 with JSON FAIL, exit 1 with missing status, non-object JSON and
    invalid UTF-8 are rejected as INCONSISTENT or CRASHED, never accepted."""
    try:
        out = out_bytes.decode("utf-8", "strict")
        err = err_bytes.decode("utf-8", "strict")
    except UnicodeDecodeError:
        return ("CRASHED", "invalid UTF-8")
    if err:
        return ("CRASHED", "stderr not empty")
    if rc not in (0, 1):
        return ("CRASHED", "exit %d" % rc)
    try:
        data = json.loads(out)
    except json.JSONDecodeError:
        return ("CRASHED", "invalid JSON")
    if not isinstance(data, dict):
        return ("CRASHED", "JSON not an object")
    status = data.get("status")
    if not isinstance(status, str):
        return ("INCONSISTENT", "missing status")
    if rc == 0:
        if status != "PASS":
            return ("INCONSISTENT", "exit 0 with status %s" % status)
        if not isinstance(data.get("counts"), dict):
            return ("INCONSISTENT", "PASS without counts")
        return ("SURVIVED", "")
    if status != "FAIL":
        return ("INCONSISTENT", "exit 1 with status %s" % status)
    ff = data.get("first_failure")
    detail = data.get("detail")
    if not isinstance(ff, str) or not isinstance(detail, str):
        return ("INCONSISTENT", "missing first_failure or detail")
    if ff != check:
        return ("MISATTRIBUTED", "first_failure %s" % ff)
    by_count = detail.startswith("case count")
    if by_count != (kind == "pinned_count"):
        return ("MISATTRIBUTED", "detail channel mismatch")
    return ("KILLED", detail)


def self_test():
    """Feed every synthetic subprocess edge case through judge(); each must be
    rejected cleanly with zero uncaught exceptions.  Returns (ok, cases,
    failures)."""
    J = json.dumps
    fail = J({"status": "FAIL", "first_failure": "decode", "detail": "boom"}).encode()
    count_fail = J({"status": "FAIL", "first_failure": "decode",
                    "detail": "case count 5, pinned 4"}).encode()
    cases = [
        ("semantic", "decode", 1, b"\xff\xfe", b"", "CRASHED"),
        ("semantic", "decode", 1, fail, b"\xff", "CRASHED"),
        ("semantic", "decode", 1, b"{not json", b"", "CRASHED"),
        ("semantic", "decode", 1, b"null", b"", "CRASHED"),
        ("semantic", "decode", 1, b"[1, 2]", b"", "CRASHED"),
        ("semantic", "decode", 1,
         J({"first_failure": "decode", "detail": "boom"}).encode(), b"", "INCONSISTENT"),
        ("semantic", "decode", 0, fail, b"", "INCONSISTENT"),
        ("semantic", "decode", 1, J({"status": "PASS", "counts": {}}).encode(), b"",
         "INCONSISTENT"),
        ("semantic", "decode", 2, fail, b"", "CRASHED"),
        ("semantic", "decode", 1, fail, b"warning", "CRASHED"),
        ("semantic", "decode", 1,
         J({"status": "FAIL", "first_failure": "relabel", "detail": "boom"}).encode(),
         b"", "MISATTRIBUTED"),
        ("pinned_count", "decode", 1, fail, b"", "MISATTRIBUTED"),
        ("semantic", "decode", 1, count_fail, b"", "MISATTRIBUTED"),
        ("semantic", "decode", 1, J({"status": "FAIL", "detail": "boom"}).encode(),
         b"", "INCONSISTENT"),
        ("semantic", "decode", 1, fail, b"", "KILLED"),
        ("pinned_count", "decode", 1, count_fail, b"", "KILLED"),
        ("semantic", "decode", 0, J({"status": "PASS", "counts": {"decode": 1}}).encode(),
         b"", "SURVIVED"),
        ("semantic", "decode", 0, J({"status": "PASS"}).encode(), b"", "INCONSISTENT"),
    ]
    failures = []
    for kind, check, rc, out, err, want in cases:
        try:
            got, _detail = judge(kind, check, rc, out, err)
        except Exception as exc:
            failures.append("uncaught %r" % (exc,))
            continue
        if got != want:
            failures.append("expected %s, got %s" % (want, got))
    return (not failures, len(cases), failures)


def run_mutant(args):
    index, (kind, check, old, new), source = args
    if source.count(old) != 1:
        return {"id": index, "kind": kind, "check": check, "result": "BAD_ANCHOR"}
    mutated = source.replace(old, new)
    try:
        proc = subprocess.run(
            [sys.executable] + child_flags() + ["-", "--json"],
            input=mutated.encode("utf-8"), capture_output=True, check=False,
            timeout=120)
    except subprocess.TimeoutExpired:
        return {"id": index, "kind": kind, "check": check,
                "result": "CRASHED", "detail": "timeout"}
    result, detail = judge(kind, check, proc.returncode, proc.stdout, proc.stderr)
    return {"id": index, "kind": kind, "check": check,
            "result": result, "detail": detail}


def main(argv):
    if argv not in ([], ["--json"]):
        sys.stdout.write("usage: mutate_szz_powers.py [--json]\n")
        return 2
    source = TARGET.read_text()
    rows = mutants(source)
    # Independently verify the mutation-kind inventory against the pin.
    kinds = {"semantic": 0, "pinned_count": 0, "manifest": 0}
    for kind, _check, _old, _new in rows:
        kinds[kind] += 1
    kind_ok = kinds == EXPECTED_KINDS
    st_ok, st_cases, st_failures = self_test()
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(run_mutant, [(i, r, source) for i, r in enumerate(rows)]))
    names = {line.strip().split('"')[1]
             for line in source[source.index("PINNED = {"):].split("}")[0].splitlines()[1:]}
    tally = {k: sum(r["result"] == k for r in results)
             for k in ("KILLED", "SURVIVED", "MISATTRIBUTED", "CRASHED",
                       "BAD_ANCHOR", "INCONSISTENT")}
    covered = {r["check"] for r in results if r["kind"] == "semantic"} == names
    ok = (tally["KILLED"] == len(results) and covered and kind_ok and st_ok
          and st_cases == EXPECTED_SELF_TEST_CASES)
    summary = {"status": "PASS" if ok else "FAIL", "mutants": len(results),
               "kinds": kinds, "tally": tally,
               "every_check_has_semantic_mutant": covered,
               "self_test": {"status": "PASS" if st_ok and st_cases == EXPECTED_SELF_TEST_CASES
                             else "FAIL", "cases": st_cases, "failures": st_failures}}
    if argv:
        sys.stdout.write(json.dumps(dict(summary, results=results),
                                    sort_keys=True, indent=1) + "\n")
    else:
        for r in results:
            if r["result"] != "KILLED":
                sys.stdout.write(json.dumps(r, sort_keys=True) + "\n")
        for f in st_failures:
            sys.stdout.write("self-test failure: %s\n" % f)
        if not kind_ok:
            sys.stdout.write("kind inventory mismatch: %s\n" % json.dumps(kinds, sort_keys=True))
        sys.stdout.write("%s: %d mutants, %s\n" % (summary["status"], len(results),
                                                   json.dumps(tally, sort_keys=True)))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
