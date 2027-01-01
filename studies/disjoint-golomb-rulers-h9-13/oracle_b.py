#!/usr/bin/env python3
"""Oracle B: exact independent verification of disjoint Golomb ruler witnesses.

Second, fully independent implementation. Reads raw witness marks from a
plain-text file (default: witnesses.txt located next to this script) and
re-derives every claim with integer arithmetic only:

  scope 9/13/134: nine strictly increasing 13-mark rulers inside [1, 134],
    pairwise disjoint, each with 78 distinct positive pairwise differences
    and 91 distinct unordered pair sums including doubles, 117 distinct
    marks in the union, 17 unused positions. Witnesses H(9,13) <= 134.

  scope 2/24/427: two strictly increasing 24-mark rulers inside [1, 427],
    pairwise disjoint, each with 276 distinct positive pairwise differences
    and 300 distinct unordered pair sums including doubles, 48 distinct
    marks in the union. Witnesses H(2,24) <= 427.

  endpoint implication: taking as established input that no single 24-mark
    Golomb ruler fits in [1, 425] (optimal span 425), verifies the chain
    span >= 425 => H(2,24) >= 427 => H(2,24) = 427, including the
    endpoint-pigeonhole step that any 24-mark ruler in [1, 426] must
    contain both 1 and 426.

A built-in tamper self-test perturbs one mark in R1 and one mark in B and
confirms this oracle rejects both perturbed copies.

Stdlib only. No float literals. No assert statements. Exit status 0 iff
every check passes, 1 on verification failure, 2 on usage or IO error.
"""

import itertools
import os
import sys

TAMPER_R1_OLD = 15
TAMPER_R1_NEW = 18
TAMPER_B_OLD = 11
TAMPER_B_NEW = 23


class Scope(object):
    """One scope block: declared parameters plus named rulers."""

    def __init__(self, ruler_count, marks_per_ruler, positions):
        self.ruler_count = ruler_count
        self.marks_per_ruler = marks_per_ruler
        self.positions = positions
        self.rulers = {}


def parse_witnesses(path):
    """Parse the plain-text witness file into (scopes, established)."""
    scopes = []
    established = {}
    current = None
    with open(path, "r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if parts[0] == "scope":
                current = Scope(int(parts[1]), int(parts[2]), int(parts[3]))
                scopes.append(current)
            elif parts[0] == "established":
                established[parts[1]] = int(parts[2])
            else:
                if current is None:
                    raise ValueError("ruler line before any scope line")
                name = parts[0]
                marks = [int(t) for t in parts[1:]]
                if name in current.rulers:
                    raise ValueError("duplicate ruler name %s" % name)
                current.rulers[name] = marks
    return scopes, established


def diff_multiset(marks):
    """Dict mapping each positive pairwise difference to its count."""
    counts = {}
    for a, b in itertools.combinations(marks, 2):
        d = b - a
        counts[d] = counts.get(d, 0) + 1
    return counts


def sum_multiset(marks):
    """Dict mapping each unordered pair sum (doubles included) to count."""
    counts = {}
    for a, b in itertools.combinations_with_replacement(marks, 2):
        s = a + b
        counts[s] = counts.get(s, 0) + 1
    return counts


def audit_ruler(name, marks, scope, problems, lines):
    """Audit a single ruler against its scope parameters."""
    m = scope.marks_per_ruler
    if len(marks) != m:
        problems.append("%s: expected %d marks, found %d"
                        % (name, m, len(marks)))
        return
    ordered = all(marks[i] < marks[i + 1] for i in range(len(marks) - 1))
    if not ordered:
        problems.append("%s: marks not strictly increasing" % name)
    inside = all(1 <= x <= scope.positions for x in marks)
    if not inside:
        problems.append("%s: mark outside [1, %d]" % (name, scope.positions))
    dcounts = diff_multiset(marks)
    repeated = sorted(d for d, c in dcounts.items() if c > 1)
    nonpositive = sorted(d for d in dcounts if d <= 0)
    if nonpositive:
        problems.append("%s: non-positive differences %s" % (name, nonpositive))
    if repeated:
        problems.append("%s: repeated differences %s" % (name, repeated))
    want_d = m * (m - 1) // 2
    if len(dcounts) != want_d or sum(dcounts.values()) != want_d:
        problems.append("%s: %d distinct differences over %d pairs, "
                        "expected %d" % (name, len(dcounts),
                                         sum(dcounts.values()), want_d))
    scounts = sum_multiset(marks)
    repeated_s = sorted(s for s, c in scounts.items() if c > 1)
    if repeated_s:
        problems.append("%s: repeated pair sums %s" % (name, repeated_s))
    want_s = m * (m + 1) // 2
    if len(scounts) != want_s or sum(scounts.values()) != want_s:
        problems.append("%s: %d distinct pair sums over %d pairs, "
                        "expected %d" % (name, len(scounts),
                                         sum(scounts.values()), want_s))
    lines.append("  %s len=%d increasing=%s in_range=%s diffs=%d/%d "
                 "sums=%d/%d span=%d"
                 % (name, len(marks), ordered, inside, len(dcounts),
                    sum(dcounts.values()), len(scounts),
                    sum(scounts.values()), max(marks) - min(marks)))


def audit_scope(scope, problems, lines):
    """Audit one scope: rulers, pairwise disjointness, union, unused."""
    lines.append("scope %dx%d in [1, %d]"
                 % (scope.ruler_count, scope.marks_per_ruler,
                    scope.positions))
    names = sorted(scope.rulers)
    if len(names) != scope.ruler_count:
        problems.append("scope declares %d rulers but file lists %d"
                        % (scope.ruler_count, len(names)))
    for name in names:
        audit_ruler(name, scope.rulers[name], scope, problems, lines)
    mark_owner = {}
    collisions = []
    for name in names:
        for x in scope.rulers[name]:
            if x in mark_owner:
                collisions.append((x, mark_owner[x], name))
            else:
                mark_owner[x] = name
    for x, first, second in sorted(collisions):
        problems.append("mark %d appears in both %s and %s"
                        % (x, first, second))
    union = set(mark_owner)
    want_union = scope.ruler_count * scope.marks_per_ruler
    if len(union) != want_union:
        problems.append("union has %d distinct marks, expected %d"
                        % (len(union), want_union))
    free = sorted(set(range(1, scope.positions + 1)) - union)
    want_free = scope.positions - want_union
    if len(free) != want_free:
        problems.append("%d unused positions, expected %d"
                        % (len(free), want_free))
    lines.append("  union=%d distinct marks (expected %d), unused=%d "
                 "positions (expected %d)"
                 % (len(union), want_union, len(free), want_free))
    lines.append("  unused list: %s" % free)
    return union


def audit_endpoint_chain(scopes, established, problems, lines):
    """Verify the endpoint-pigeonhole implication for the 24-mark scope.

    Established input: no 24-mark Golomb ruler fits in [1, est], est = 425.
    Any 24-mark ruler inside [1, est + 1] that avoided mark 1 would occupy
    the est-position window [2, est + 1]; shifting every mark down by one
    preserves all pairwise differences (checked directly on the witness
    rulers below) and would land in [1, est], contradiction. So every such
    ruler contains 1, and symmetrically est + 1. Two disjoint rulers cannot
    both contain 1, hence no two-ruler packing fits in [1, est + 1] or any
    smaller scope, so H(2, 24) >= est + 2. The witnessed packing inside
    [1, positions] with positions == est + 2 gives H(2, 24) <= est + 2.
    """
    est = established.get("ogr24_min_span")
    if est is None:
        problems.append("established input ogr24_min_span missing")
        return
    scope2 = None
    for scope in scopes:
        if scope.marks_per_ruler == 24:
            scope2 = scope
    if scope2 is None:
        problems.append("no 24-mark scope found")
        return
    lines.append("endpoint chain: est=%d positions=%d marks=%d"
                 % (est, scope2.positions, scope2.marks_per_ruler))
    full = len(range(1, est + 2))
    lower = len(range(2, est + 2))
    base = len(range(1, est + 1))
    lines.append("endpoint chain: |[1,%d]|=%d |[2,%d]|=%d |[1,%d]|=%d"
                 % (est + 1, full, est + 1, lower, est, base))
    if (full, lower, base) != (est + 1, est, est):
        problems.append("endpoint window arithmetic broken")
    for name in sorted(scope2.rulers):
        marks = scope2.rulers[name]
        shifted = [x - 1 for x in marks]
        if diff_multiset(shifted) != diff_multiset(marks):
            problems.append("%s: shift by -1 changes the difference "
                            "multiset" % name)
        else:
            lines.append("endpoint chain: %s shift-invariance of all %d "
                         "differences confirmed"
                         % (name, sum(diff_multiset(marks).values())))
    for name in sorted(scope2.rulers):
        marks = scope2.rulers[name]
        if max(marks) <= est + 1:
            if min(marks) != 1 or max(marks) != est + 1:
                problems.append("%s: ruler inside [1, %d] does not contain "
                                "both endpoints" % (name, est + 1))
            else:
                lines.append("endpoint chain: %s lies in [1, %d] and "
                             "contains both 1 and %d, matching the "
                             "pigeonhole conclusion"
                             % (name, est + 1, est + 1))
    if scope2.positions != est + 2:
        problems.append("positions %d != est + 2 = %d; exact threshold "
                        "does not follow" % (scope2.positions, est + 2))
    else:
        lines.append("endpoint chain: H(2, 24) >= %d (pigeonhole) and "
                     "H(2, 24) <= %d (witnessed pair), positions == "
                     "est + 2, therefore H(2, 24) = %d"
                     % (est + 2, scope2.positions, scope2.positions))


def run_audit(scopes, established):
    """Full audit; returns (problems, lines)."""
    problems = []
    lines = []
    if len(scopes) != 2:
        problems.append("expected exactly 2 scope blocks, found %d"
                        % len(scopes))
    for scope in scopes:
        audit_scope(scope, problems, lines)
    audit_endpoint_chain(scopes, established, problems, lines)
    return problems, lines


def perturb(scopes, scope_index, ruler_name, old, new):
    """Return a deep-copied scope list with one mark replaced."""
    import copy
    copied = copy.deepcopy(scopes)
    marks = copied[scope_index].rulers[ruler_name]
    if old not in marks:
        raise ValueError("tamper target %d not in %s" % (old, ruler_name))
    marks[marks.index(old)] = new
    return copied


def tamper_self_test(scopes, established):
    """Perturb one mark in R1 and one in B; both must be rejected."""
    results = []
    for label, scope_index, ruler, old, new in (
            ("R1 %d->%d" % (TAMPER_R1_OLD, TAMPER_R1_NEW), 0, "R1",
             TAMPER_R1_OLD, TAMPER_R1_NEW),
            ("B %d->%d" % (TAMPER_B_OLD, TAMPER_B_NEW), 1, "B",
             TAMPER_B_OLD, TAMPER_B_NEW)):
        try:
            tweaked = perturb(scopes, scope_index, ruler, old, new)
        except ValueError as exc:
            results.append((label, None, str(exc)))
            continue
        problems, _ = run_audit(tweaked, established)
        results.append((label, problems, None))
    return results


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "witnesses.txt")
    i = 0
    while i < len(argv):
        if argv[i] == "--witnesses" and i + 1 < len(argv):
            path = argv[i + 1]
            i += 2
        else:
            sys.stderr.write("usage: oracle_b.py [--witnesses PATH]\n")
            return 2
    try:
        scopes, established = parse_witnesses(path)
    except (OSError, ValueError) as exc:
        sys.stderr.write("oracle_b: cannot load witnesses: %s\n" % exc)
        return 2
    problems, lines = run_audit(scopes, established)
    for line in lines:
        print(line)
    results = tamper_self_test(scopes, established)
    for label, tproblems, error in results:
        if error is not None:
            print("tamper self-test: %s could not be applied: %s"
                  % (label, error))
        elif tproblems:
            print("tamper self-test: %s rejected cleanly (%d problems, "
                  "first: %s)" % (label, len(tproblems),
                                  sorted(tproblems)[0]))
        else:
            print("tamper self-test: %s NOT rejected" % label)
    if problems:
        print("ORACLE-B VERDICT: REJECT (%d problems)" % len(problems))
        for p in sorted(problems):
            print("  problem: %s" % p)
        return 1
    failed = [label for label, tproblems, error in results
              if error is not None or not tproblems]
    if failed:
        print("ORACLE-B VERDICT: REJECT (tamper self-test failed: %s)"
              % failed)
        return 1
    print("ORACLE-B VERDICT: ACCEPT")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
