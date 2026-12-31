#!/usr/bin/env python3
"""Change executable mathematics and check whether exact probes detect it."""
import ast
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
PRIMARY = ROOT.joinpath("verify_junglew_d16.py")
ORACLE = ROOT.joinpath("independent_oracle.py")


class SemanticMismatch(Exception):
    pass


def outcome(probe):
    try:
        probe()
    except SemanticMismatch:
        return "semantic"
    except (Exception, SystemExit, KeyboardInterrupt):
        return "crash"
    return "survived"


def expect(actual, expected):
    if actual != expected:
        raise SemanticMismatch()


def primary_observation(scope, probe):
    if probe == "classification":
        with redirect_stdout(StringIO()):
            table, exceptions = scope["classify"](9)
        return table, exceptions, tuple(scope["FAILS"])
    if probe == "numbers":
        return tuple((scope["T"](n), scope["C2"](n)) for n in (0, 1, 4))
    if probe == "maxwell":
        return tuple(scope["maxwell_ok"](t, m) for t, m in
                     (((4, 2), 3), ((4, 2), 4), ((4, 4), 3), ((3, 3), 3)))
    if probe == "pair":
        return tuple(scope["pair_fails_sum"](s, m) for s, m in
                     ((6, 3), (9, 5), (10, 6), (8, 5), (13, 7)))
    if probe == "all_pairs":
        return scope["pair_test_ok"]((2, 7, 7), 8)
    if probe == "triple":
        return tuple(scope["triple_test_ok"](p, m) for p, m in
                     (((2, 2, 2), 2), ((4, 4, 4), 4), ((3, 3, 3), 3), ((10, 6, 4), 11),
                      ((17, 8, 6, 5), 19), ((6, 6, 6), 20)))
    if probe == "star":
        return tuple(scope["star_excess"](p, m) for p, m in
                     (((17, 8, 6, 5), 19), ((10, 6, 4), 11),
                      ((26, 6, 6, 6), 27), ((6, 4, 2), 8)))
    if probe == "symbolic":
        with redirect_stdout(StringIO()):
            scope["section_triple_theorem"]()
        return tuple(scope["FAILS"])
    if probe == "products":
        return scope["sym_row"]([2, 3], [5, 7], 2)
    if probe == "gale":
        rows = scope["gale_witness_rows"]((3, 2, 2), 4, 0)
        return len(rows), tuple(map(len, rows)), scope["gale_rank_mod"]((3, 2, 2), 4, 0)
    if probe == "primal":
        return scope["rigidity_rows"]((2, 1), [(0, 0), (1, 1), (2, 3)])
    if probe == "kernel":
        pts = [(0, 0), (1, 0), (0, 1), (2, 3)]
        return scope["gale_dual"]((2, 2), pts)
    if probe == "rank":
        rank = scope["rank_mod"]
        p = scope["PRIME"]
        return (rank([[1, 2, 3], [2, 4, 6]], p),
                rank([[1, 0, p - 1], [2, 0, p - 1], [0, 1, 0]], p))
    if probe == "bareiss":
        return scope["integer_rank"]([[0, 2, 4], [0, 3, 6], [1, 4, 8]])
    if probe == "subspace":
        return scope["sym2_basis_rows"]([[2, 3], [5, 7]])
    raise ValueError(probe)


def oracle_observation(scope, probe):
    if probe == "numbers":
        return tuple(scope["triangle"](n) for n in (0, 1, 4))
    if probe == "pair":
        return tuple(scope["pair_failure"](total, m) for total, m in
                     ((6, 3), (9, 5), (10, 6), (8, 5), (13, 7)))
    if probe == "obstructions":
        return tuple(scope["failures"](parts, m) for parts, m in
                     (((4, 4, 4), 4), ((12, 6, 5), 13), ((17, 8, 6, 5), 19)))
    if probe == "count":
        return tuple(scope["budget_count"](mass, cap, budget) for mass, cap, budget in
                     ((6, 2, 3), (9, 5, 8), (9, 5, 9), (9, 5, 12), (10, 5, 20)))
    if probe == "interval":
        return tuple(tuple(scope["interval_partitions"](10, 5, lower, upper))
                     for lower, upper in ((5, 5), (8, 8), (10, 12)))
    if probe == "insertion":
        return tuple(scope["insert_at_top"]((4, 3, 3, 2)))
    if probe == "frontier":
        return tuple(scope["frontier"](20, 8, ()))
    if probe == "stress":
        return scope["stress_rank"]((3, 2, 2), 4, scope["inverse_table"](), 0)
    if probe == "rank":
        return scope["column_rank"]([[1, 2], [2, 5]], 2, scope["inverse_table"]())
    raise ValueError(probe)


# Each replacement is constrained to the named definition and must match once.
# The records contain only executable coefficient, dimension and logic changes.
PRIMARY_MUTATIONS = (
    ("triangle uses strict pairs", "T", "n + 1", "n - 1", "numbers"),
    ("missing edges use diagonal", "C2", "n - 1", "n + 1", "numbers"),
    ("Maxwell rejects equality", "maxwell_ok", " <= T(m)", " < T(m)", "maxwell"),
    ("Maxwell loses one dimension", "maxwell_ok", "T(m)", "T(m - 1)", "maxwell"),
    ("pair uses smaller ambient", "pair_fails_sum", "z = s - m", "z = s - m + 1", "pair"),
    ("pair uses larger ambient", "pair_fails_sum", "z = s - m", "z = s - m - 1", "pair"),
    ("pair rejects equality", "pair_fails_sum", "s < T(z)", "s <= T(z)", "pair"),
    ("pair omits last vertex class", "pair_test_ok", "range(i + 1, n)", "range(i + 1, n - 1)", "all_pairs"),
    ("triple drops common intersection", "triple_test_ok", "s -= T(max(0, sum(tri) - 2 * m))", "s -= 0", "triple"),
    ("triple reverses common intersection", "triple_test_ok", "s -= T", "s += T", "triple"),
    ("triple rejects equality", "triple_test_ok", "s > sum(tri)", "s >= sum(tri)", "triple"),
    ("triple ambient cut too large", "triple_test_ok", "sum(tri) - 2 * m", "sum(tri) - 3 * m", "triple"),
    ("star loses center budget", "star_excess", "total - a1", "total - a1 - 1", "star"),
    ("star charges wrong leaf budget", "star_excess", "T(z) - b", "T(z) - a1", "star"),
    ("star ignores first leaf", "star_excess", "parts[1:]", "parts[2:]", "star"),
    ("star overlap loses one dimension", "star_excess", "a1 + b - m", "a1 + b - m - 1", "star"),
    ("triangular polynomial coefficient", "Tpoly", "F(1, 2)", "F(1, 3)", "symbolic"),
    ("alternating kernel coefficient", "C2poly", "n - 1", "n + 1", "symbolic"),
    ("mixed projection loses diagonal", "section_triple_theorem", "l = x + y - t + h", "l = x + y - t - h", "symbolic"),
    ("Gale symmetrization changes sign", "sym_row", "x[p] * y[q] + x[q] * y[p]", "x[p] * y[q] - x[q] * y[p]", "products"),
    ("Gale diagonal counts twice", "sym_row", "out.append(x[p] * y[p])", "out.append(2 * x[p] * y[p])", "products"),
    ("Gale quotient deletes too much", "gale_witness_rows", "if j >= a1", "if j > a1", "gale"),
    ("Gale skips last part", "gale_witness_rows", "parts[1:]", "parts[1:-1]", "gale"),
    ("primal treats nonedges as edges", "rigidity_rows", "lab[u] != lab[v]", "lab[u] == lab[v]", "primal"),
    ("primal reverses endpoint sign", "rigidity_rows", "= -diff", "= diff", "primal"),
    ("Gale kernel reverses sign", "nullspace_q", "-rows[i][fc]", "rows[i][fc]", "kernel"),
    ("Gale loses a free coordinate", "nullspace_q", "v[fc] = F(1)", "v[fc] = F(0)", "kernel"),
    ("modular rank discards a column", "packed_rank", 'value = int.from_bytes(packed, "little")', 'value = int.from_bytes(packed, "little") >> 32', "rank"),
    ("Bareiss drops pivot candidate", "integer_rank", "range(rank, len(rows))", "range(rank, len(rows) - 1)", "bareiss"),
    ("subspace drops square generators", "sym2_basis_rows", "range(i, k)", "range(i + 1, k)", "subspace"),
    ("generating function counts the wrong edge cost", "classify",
     "shift = GF_BITS * C2(part)", "shift = GF_BITS * (C2(part) + 1)", "classification"),
    ("ways drops the budget boundary", "classify",
     "budget < left // 2", "budget <= left // 2", "classification"),
    ("tails drop partitions using the full budget", "classify",
     "if C2(j) > budget:", "if C2(j) >= budget:", "classification"),
    ("known forgets exceptions", "classify",
     "return tuple(t) not in exceptions[d]", "return True", "classification"),
    ("known keeps the ambient dimension after removing a singleton", "classify",
     "d -= 1", "d -= 0", "classification"),
    ("grouped deletion ignores failing predecessors", "classify",
     "and not (possible & {a - 1, a})", "and True", "classification"),
    ("grouped deletion ignores the smaller pair bound", "classify",
     "and not pair_fails_sum(a + b, m - 1)", "and not pair_fails_sum(a + b, m)", "classification"),
    ("merge forgets the added missing edges", "classify",
     "known(s, N, c + t[-2] * t[-1], d)", "known(s, N, c, d)", "classification"),
    ("classifier reverses the triple test", "classify",
     "if not triple_test_ok(t, m):", "if triple_test_ok(t, m):", "classification"),
)

ORACLE_MUTATIONS = (
    ("triangle uses strict pairs", "triangle", "comb(n + 1, 2)", "comb(n, 2)", "numbers"),
    ("pair rejects equality", "pair_failure", "> total", ">= total", "pair"),
    ("triple drops common intersection", "failures",
     "- triangle(max(0, size - 2 * m))", "- 0", "obstructions"),
    ("star ignores its first leaf", "failures", "ids[1:]", "ids[2:]", "obstructions"),
    ("budget count rejects equality", "budget_count",
     "budget < mass // 2", "budget <= mass // 2", "count"),
    ("partition interval drops its upper boundary", "interval_partitions",
     "if cost <= upper:", "if cost < upper:", "interval"),
    ("inverse deletion forbids increasing a smaller part", "insert_at_top",
     "a - 1 in predecessor", "a + 1 in predecessor", "insertion"),
    ("frontier raises its lower bound", "frontier",
     "triangle(m - 1) + a", "triangle(m - 1) + a + 1", "frontier"),
    ("stress rank drops the last part", "stress_rank", "parts[1:]", "parts[1:-1]", "stress"),
    ("column elimination skips the last pivot column", "column_rank",
     "range(width)", "range(width - 1)", "rank"),
)


def mutated_source(source, functions, name, old, new):
    start, end = functions[name]
    body = source[start:end]
    if body.count(old) != 1:
        raise ValueError(f"mutation anchor in {name}")
    return source[:start] + body.replace(old, new, 1) + source[end:]


def load(path, source):
    scope = {"__file__": str(path), "__name__": "mutation_subject"}
    exec(compile(source, path.name, "exec", dont_inherit=True), scope)
    return scope


def check_mutations(path, label, mutations, observation):
    raw = path.read_text(encoding="utf-8")
    starts = [0]
    for line in raw.splitlines(keepends=True):
        starts.append(starts[-1] + len(line))
    definitions = {node.name: (starts[node.lineno - 1], starts[node.end_lineno])
                   for node in ast.parse(raw).body if isinstance(node, ast.FunctionDef)}
    original = load(path, raw)
    baselines = {probe: observation(original, probe) for probe in sorted({row[-1] for row in mutations})}
    results = []
    classifier = []
    for description, function, old, new, probe in mutations:
        source = mutated_source(raw, definitions, function, old, new)
        result = outcome(lambda: expect(observation(load(path, source), probe), baselines[probe]))
        results.append(result)
        if probe == "classification":
            classifier.append(result)
        print(f"MUTANT {label} {result} {function}: {description}")
    return original, baselines, results, classifier


def baselines_ok(primary, oracle):
    table, exceptions, failures = primary["classification"]
    return (
        not failures and not primary["symbolic"]
        and table[8][:7] == (74255, 190, 1, 16, 20, 1, 220)
        and table[9][:7] == (384575, 379, 4, 26, 31, 3, 480)
        and exceptions[8] == {(10, 6, 4)}
        and exceptions[9] == {(12, 6, 5), (13, 6, 5), (14, 7, 4), (15, 7, 4)}
        and primary["numbers"] == ((0, 0), (1, 0), (10, 6))
        and primary["rank"] == (1, 3) and primary["bareiss"] == 2
        and primary["kernel"] == ([[Fraction(4)], [Fraction(-2)], [Fraction(-3)],
                                    [Fraction(1)]], 1)
        and oracle == {
            "numbers": (0, 1, 10), "pair": (False, True, False, False, True),
            "obstructions": (8, 2, 1), "count": (1, 1, 2, 4, 7),
            "interval": (((2, 2, 2, 2, 2),), ((3, 3, 2, 2),), ((4, 3, 3),)),
            "insertion": ((5, 3, 3, 2), (4, 4, 3, 2)),
            "frontier": ((2,) * 10, (10, 6, 4), (10, 5, 5)), "stress": 5, "rank": 2,
        }
    )


def certificate_variants(stored, scope):
    for label, path, value in (
        ("ambient field changed", ("prime",), 257),
        ("dimension reduced", ("dmax",), 15),
        ("Maxwell total changed", ("table", "16", 0), 0),
        ("pair count changed", ("table", "16", 1), 0),
        ("flex count changed", ("table", "16", 2), None),
        ("rank witness count changed", ("table", "13", 3), 0),
        ("exception digest changed", ("table", "16", 7), "0" * 64),
        ("classification digest changed", ("classification_sha256",), "0" * 64),
    ):
        record = json.loads(stored)
        node = record
        for name in path[:-1]:
            node = node[name]
        node[path[-1]] = value
        yield label, scope["canonical_bytes"](record)
    yield "empty certificate", b"{}\n"
    yield "null certificate", b"null\n"


def raise_control(kind):
    raise kind("classifier control")


def main():
    if sys.argv[1:]:
        print("usage: python3 mutate_junglew_d16.py", file=sys.stderr)
        return 2
    original, primary_base, primary, classifier = check_mutations(
        PRIMARY, "primary", PRIMARY_MUTATIONS, primary_observation)
    _, oracle_base, oracle, _ = check_mutations(ORACLE, "oracle", ORACLE_MUTATIONS, oracle_observation)
    if not baselines_ok(primary_base, oracle_base):
        print("MUTATION FAIL: invalid baseline")
        return 1
    stored = original["read_certificate"]()
    compare = original["certificate_error"]
    if compare(stored, stored) is not None:
        print("MUTATION FAIL: valid baseline certificate")
        return 1
    tamper = []
    for label, variant in certificate_variants(stored, original):
        refused = compare(variant, stored) is not None
        tamper.append(refused)
        print(f"CERTIFICATE {'refused' if refused else 'accepted'} {label}")
    controls = []
    for kind in (RuntimeError, TypeError, KeyError, ZeroDivisionError, ValueError,
                 IndexError, AttributeError, SystemExit, KeyboardInterrupt):
        classification = outcome(lambda: raise_control(kind))
        controls.append(classification)
        print(f"CONTROL {kind.__name__} {classification}")
    crash_as_kill = controls.count("semantic")
    results = primary + oracle
    killed = results.count("semantic")
    print(f"MUTATION primary={primary.count('semantic')}/{len(primary)} "
          f"classifier={classifier.count('semantic')}/{len(classifier)} "
          f"oracle={oracle.count('semantic')}/{len(oracle)} semantic_kills={killed} "
          f"certificate_refusals={sum(tamper)}/{len(tamper)} crashes={results.count('crash')} "
          f"crash_controls={controls.count('crash')} crash_as_kill={crash_as_kill}")
    return int(killed != len(results) or killed < 25 or not (primary and classifier and oracle)
               or not tamper or not all(tamper) or controls.count("crash") != len(controls))


if __name__ == "__main__":
    sys.exit(main())
