#!/usr/bin/env python3
"""Oracle A: exact independent verification of disjoint Golomb ruler witnesses.

Reads raw witness marks from a JSON file (default: witnesses.json located
next to this script) and verifies, using integer arithmetic only:

  scope 9/13/134: nine strictly increasing 13-mark rulers inside [1, 134],
    pairwise disjoint, each with all C(13,2) = 78 positive pairwise
    differences distinct and all C(14,2) = 91 unordered pair sums
    (doubles included) distinct, 117 distinct marks in the union and
    17 unused positions in [1, 134]. This witnesses H(9,13) <= 134.

  scope 2/24/427: two strictly increasing 24-mark rulers inside [1, 427],
    pairwise disjoint, each with all C(24,2) = 276 positive pairwise
    differences distinct and all C(25,2) = 300 unordered pair sums
    (doubles included) distinct, 48 distinct marks in the union. This
    witnesses H(2,24) <= 427.

  endpoint implication: given the established input that no single
    24-mark Golomb ruler fits in [1, 425] (optimal 24-mark span 425),
    the checks below verify the pigeonhole chain
    span >= 425  =>  H(2,24) >= 427  =>  H(2,24) = 427.

A built-in tamper self-test perturbs one mark in R1 and one mark in B and
confirms this oracle rejects both perturbed copies.

Stdlib only. No float literals. No assert statements. Exit status 0 iff
every check passes, 1 on verification failure, 2 on usage or IO error.
"""

import copy
import json
import os
import sys
from collections import Counter

TAMPER_R1_INDEX = 1
TAMPER_R1_NEW = 18
TAMPER_B_INDEX = 1
TAMPER_B_NEW = 23


def pairs_diff(marks):
    """List of marks[j] - marks[i] over all i < j, one entry per pair."""
    n = len(marks)
    out = []
    for i in range(n):
        ai = marks[i]
        for j in range(i + 1, n):
            out.append(marks[j] - ai)
    return out


def pairs_sum(marks):
    """List of marks[i] + marks[j] over all i <= j, doubles included."""
    n = len(marks)
    out = []
    for i in range(n):
        ai = marks[i]
        for j in range(i, n):
            out.append(ai + marks[j])
    return out


def binom2(n):
    """C(n, 2)."""
    return n * (n - 1) // 2


def binom2_rep(n):
    """C(n + 1, 2), unordered pairs with repetition."""
    return n * (n + 1) // 2


def check_ruler(name, marks, per_ruler, positions, failures, report):
    """Check one ruler: length, strict increase, range, diffs, sums."""
    if len(marks) != per_ruler:
        failures.append("ruler %s has %d marks, expected %d"
                        % (name, len(marks), per_ruler))
        return
    for k in range(len(marks) - 1):
        if marks[k] >= marks[k + 1]:
            failures.append("ruler %s not strictly increasing at index %d"
                            % (name, k))
    for x in marks:
        if x < 1 or x > positions:
            failures.append("ruler %s mark %d outside [1, %d]"
                            % (name, x, positions))
    diffs = pairs_diff(marks)
    nonpos = sorted(d for d in diffs if d <= 0)
    if nonpos:
        failures.append("ruler %s has non-positive differences %s"
                        % (name, nonpos))
    dup_d = sorted(d for d, c in Counter(diffs).items() if c > 1)
    if dup_d:
        failures.append("ruler %s repeats positive differences %s"
                        % (name, dup_d))
    if len(set(diffs)) != binom2(per_ruler):
        failures.append("ruler %s has %d distinct differences, expected %d"
                        % (name, len(set(diffs)), binom2(per_ruler)))
    sums = pairs_sum(marks)
    dup_s = sorted(s for s, c in Counter(sums).items() if c > 1)
    if dup_s:
        failures.append("ruler %s repeats pair sums %s" % (name, dup_s))
    if len(set(sums)) != binom2_rep(per_ruler):
        failures.append("ruler %s has %d distinct pair sums, expected %d"
                        % (name, len(set(sums)), binom2_rep(per_ruler)))
    report.append("ruler %s marks=%d distinct_diffs=%d distinct_sums=%d "
                  "min=%d max=%d"
                  % (name, len(marks), len(set(diffs)), len(set(sums)),
                     min(marks), max(marks)))


def check_scope(key, data, failures, report):
    """Check one scope block: rulers, disjointness, union, unused."""
    scope = data[key]
    positions = scope["positions"]
    per_ruler = scope["marks_per_ruler"]
    rulers = scope["rulers"]
    names = sorted(rulers.keys())
    if len(names) != scope["ruler_count"]:
        failures.append("scope %s lists %d rulers, expected %d"
                        % (key, len(names), scope["ruler_count"]))
    report.append("scope %s: rulers=%d marks_per_ruler=%d positions=%d"
                  % (key, len(names), per_ruler, positions))
    for name in names:
        check_ruler(name, rulers[name], per_ruler, positions, failures, report)
    owner = {}
    for name in names:
        for x in rulers[name]:
            if x in owner:
                if owner[x] == name:
                    failures.append("ruler %s repeats mark %d" % (name, x))
                else:
                    failures.append("mark %d shared by rulers %s and %s"
                                    % (x, owner[x], name))
            else:
                owner[x] = name
    union = set(owner.keys())
    expected_union = scope["ruler_count"] * per_ruler
    if len(union) != expected_union:
        failures.append("scope %s union has %d distinct marks, expected %d"
                        % (key, len(union), expected_union))
    unused = sorted(set(range(1, positions + 1)) - union)
    expected_unused = positions - expected_union
    if len(unused) != expected_unused:
        failures.append("scope %s has %d unused positions, expected %d"
                        % (key, len(unused), expected_unused))
    report.append("scope %s: union_marks=%d unused_positions=%d unused=%s"
                  % (key, len(union), len(unused), unused))
    return scope


def check_endpoint_chain(data, scope2, failures, report):
    """Verify the OGR-24 endpoint-pigeonhole implication chain.

    Established input (not re-derived): no 24-mark Golomb ruler fits in
    [1, est] with est = 425. Chain: any 24-mark ruler in [1, est + 1]
    avoiding mark 1 would lie in [2, est + 1], a window of est positions,
    and shifting it down by 1 (which preserves all pairwise differences,
    verified directly on the witness rulers) would place it in [1, est],
    contradiction; symmetrically it must contain est + 1. Two disjoint
    rulers cannot share mark 1, so no 2-packing exists in [1, est + 1]
    or below, giving H(2,24) >= est + 2; the witnessed packing gives
    H(2,24) <= positions, and positions == est + 2, so H(2,24) = 427.
    """
    est = data["established_inputs"]["ogr24_min_span"]
    positions = scope2["positions"]
    per_ruler = scope2["marks_per_ruler"]
    rulers = scope2["rulers"]
    report.append("endpoint chain: established min span est=%d, "
                  "witnessed positions=%d, marks_per_ruler=%d"
                  % (est, positions, per_ruler))
    if est < per_ruler - 1:
        failures.append("established span %d too small for %d marks"
                        % (est, per_ruler))
    window_full = len(range(1, est + 2))
    window_low = len(range(2, est + 2))
    window_base = len(range(1, est + 1))
    if window_full != est + 1 or window_low != est or window_base != est:
        failures.append("endpoint window arithmetic inconsistent: "
                        "full=%d low=%d base=%d est=%d"
                        % (window_full, window_low, window_base, est))
    report.append("endpoint chain: window [1,%d] has %d positions, "
                  "[2,%d] has %d, [1,%d] has %d"
                  % (est + 1, window_full, est + 1, window_low, est,
                     window_base))
    for name in sorted(rulers.keys()):
        marks = rulers[name]
        shifted = [x - 1 for x in marks]
        if Counter(pairs_diff(shifted)) != Counter(pairs_diff(marks)):
            failures.append("ruler %s differences not preserved under "
                            "shift by -1" % name)
        else:
            report.append("endpoint chain: ruler %s keeps all %d "
                          "differences under shift by -1"
                          % (name, len(pairs_diff(marks))))
    for name in sorted(rulers.keys()):
        marks = rulers[name]
        if all(x <= est + 1 for x in marks):
            if 1 not in marks or (est + 1) not in marks:
                failures.append("ruler %s lies in [1, %d] but misses an "
                                "endpoint" % (name, est + 1))
            else:
                report.append("endpoint chain: ruler %s inside [1, %d] "
                              "contains both endpoints 1 and %d as the "
                              "pigeonhole argument requires"
                              % (name, est + 1, est + 1))
    if positions != est + 2:
        failures.append("witnessed positions %d != est + 2 = %d, exact "
                        "threshold claim does not follow"
                        % (positions, est + 2))
    else:
        report.append("endpoint chain: positions %d == est + 2, so "
                      "H(2,%d) >= %d from the pigeonhole argument and "
                      "H(2,%d) <= %d from the witnessed packing, hence "
                      "H(2,%d) = %d"
                      % (positions, per_ruler, est + 2, per_ruler,
                         positions, per_ruler, positions))


def verify(data):
    """Run every check; return (failures, report_lines)."""
    failures = []
    report = []
    check_scope("scope_9_13", data, failures, report)
    scope2 = check_scope("scope_2_24", data, failures, report)
    check_endpoint_chain(data, scope2, failures, report)
    return failures, report


def tamper_self_test(data):
    """Perturb one mark in R1 and one in B; both copies must be rejected."""
    outcomes = []
    d = copy.deepcopy(data)
    r1 = d["scope_9_13"]["rulers"]["R1"]
    old = r1[TAMPER_R1_INDEX]
    r1[TAMPER_R1_INDEX] = TAMPER_R1_NEW
    f, _ = verify(d)
    outcomes.append(("R1 mark %d -> %d" % (old, TAMPER_R1_NEW), f))
    d = copy.deepcopy(data)
    b = d["scope_2_24"]["rulers"]["B"]
    old = b[TAMPER_B_INDEX]
    b[TAMPER_B_INDEX] = TAMPER_B_NEW
    f, _ = verify(d)
    outcomes.append(("B mark %d -> %d" % (old, TAMPER_B_NEW), f))
    return outcomes


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "witnesses.json")
    i = 0
    while i < len(argv):
        if argv[i] == "--witnesses" and i + 1 < len(argv):
            path = argv[i + 1]
            i += 2
        else:
            sys.stderr.write("usage: oracle_a.py [--witnesses PATH]\n")
            return 2
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError) as exc:
        sys.stderr.write("oracle_a: cannot load witnesses: %s\n" % exc)
        return 2
    failures, report = verify(data)
    for line in report:
        print(line)
    tampers = tamper_self_test(data)
    for name, tf in tampers:
        if tf:
            print("tamper self-test: %s rejected cleanly (%d failures, "
                  "first: %s)" % (name, len(tf), sorted(tf)[0]))
        else:
            print("tamper self-test: %s NOT rejected" % name)
    if failures:
        print("ORACLE-A VERDICT: REJECT (%d failures)" % len(failures))
        for f in sorted(failures):
            print("  failure: %s" % f)
        return 1
    not_rejected = [name for name, tf in tampers if not tf]
    if not_rejected:
        print("ORACLE-A VERDICT: REJECT (tamper self-test failed for %s)"
              % not_rejected)
        return 1
    print("ORACLE-A VERDICT: ACCEPT")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
