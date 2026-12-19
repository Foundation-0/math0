"""Negative controls. A fault must reach the intended mathematical rejection."""

from copy import deepcopy
from fractions import Fraction
from unittest.mock import patch

import chains
import morse
from morse import Complex, require
import records
import rounding


def rejected(reason, procedure, *args):
    try:
        procedure(*args)
    except ValueError as exc:
        require(str(exc) == reason, f"expected {reason!r}, got {exc!r}")
        return
    raise ValueError(f"surviving mutation: {reason}")


# Each change is applied to a fresh proof before any byte or checksum comparison.
EDITS = [
    (("circle", "euler"), False, "invalid certificate scalar"),
    (("circle", "cells", 2, 0), 3, "wrong complex"),
    (("circle", "euler"), 1, "wrong complex"),
    (("circle", "pairs", 0, 0), 2, "non-cover"),
    (("circle", "pairs", 1, 1), 5, "Hasse order"),
    (("circle", "pairs", 1), [0, 3], "reused cell"),
    (("circle", "order", 1), 5, "not a permutation"),
    (("circle", "critical"), [5], "critical cells"),
    (("circle", "counts", 0), 2, "critical cells"),
    (("circle", "boundary", 1, 2), -1, "oriented incidence"),
    (("circle", "boundary", 1, 2), 0, "invalid matrix entry"),
    (("circle", "inclusion", 1, 2), -1, "inclusion chain map"),
    (("circle", "projection", 1, 2), -1, "projection chain map"),
    (("circle", "projection", 3, 2), 2, "left inverse"),
    (("circle", "homotopy", 0, 2), -1, "homotopy identity"),
    (("circle", "paths"), [], "missing paths"),
    (("circle", "paths", 0, 1), 1, "path orientation"),
    (("circle", "paths", 1, 0), [5, 1, 3, 0], "invalid or duplicate path"),
    (("circle", "paths", 1, 0), [5, 0], "invalid downward arc"),
    (("circle", "paths", 1, 0), [5, 2, 3, 0], "invalid upward arc"),
    (("circle", "rational", "ranks", 1), 3, "homology data"),
    (("projective", "mod_two", "betti", 2), 0, "homology data"),
    (("projective", "reduced", 0, 2), -1, "inclusion chain map"),
    (("ball", "rational", "slack", 1), -1, "homology data"),
    (("ball", "reduced", 0, 2), 1, "boundary square"),
    (("cancellations", 0, "path"), [9, 8], "cancellation is not unique"),
    (("circle_reversals", 1, "pairs"), [], "wrong flip"),
    (("projective_reversals", 0, "cycle"), [], "not a simple cycle"),
    (("dunce_reversals", 1, "path"), [52, 21], "reversal coverage"),
    (("cyclic", "cycle"), [0, 1, 2, 3, 0], "undirected cycle step"),
    (("cyclic", "counts"), [1, 1], "missing cyclic obstruction"),
    (("binary32", "binary32", "ranks", 0), 2, "incorrect triangle elimination record"),
    (("binary32", "basis1", 0, 0), 8192, "incorrect triangle elimination record"),
    (("binary32", "exact", "residual", 1), "0", "incorrect triangle elimination record"),
]


def proof_faults(data):
    for keys, value, reason in EDITS:
        changed = data.copy()
        changed[keys[0]] = deepcopy(data[keys[0]])
        node = changed
        for key in keys[:-1]:
            node = node[key]
        node[keys[-1]] = value
        rejected(reason, records.verify, changed)
    return len(EDITS)


def code_faults():
    """Replace one calculation at a time and rerun the relevant proof."""
    k = Complex([(0, 1), (0, 2), (1, 2)])
    pairs = [(1, 3), (2, 4)]
    good = records.field(k, pairs)
    paths = Complex.paths
    contract = chains.contract
    rank = morse.rank

    def unsigned(self, mate):
        return ((path, 1) for path, _ in paths(self, mate))

    def forget_homotopy(complex_, matching):
        delta, p, i, _ = contract(complex_, matching)
        return delta, p, i, {j: {} for j in complex_.ids}

    def rebuild():
        records.check_field(k, records.field(k, pairs))

    def reround():
        rounding.verify(rounding.witness())

    tests = [
        (Complex, "paths", unsigned, rebuild, "path orientation"),
        (Complex, "paths", lambda self, mate: (), rebuild, "missing paths"),
        (Complex, "classify", lambda self, mate: (list(self.ids), []), rebuild, "Hasse order"),
        (chains, "contract", forget_homotopy, rebuild, "homotopy identity"),
        (morse, "rank", lambda cols, mod: max(0, rank(cols, mod)-1),
         lambda: records.check_field(k, good), "homology changed"),
        (rounding, "binary32", Fraction, reround, "missing binary32 rank loss"),
    ]
    for owner, attr, mutant, case, reason in tests:
        with patch.object(owner, attr, mutant):
            rejected(reason, case)
    return len(tests)


def edge_cases():
    k = Complex([(0, 1), (0, 2), (1, 2)])
    pairs = [(1, 3), (2, 4)]
    rejected("expected one gradient path", k.cancel, pairs, 5, 0)
    rejected("expected one gradient path", k.cancel, [], 5, 0)
    rejected("cyclic input", k.cancel, [(0, 3), (1, 5), (2, 4)], 5, 0)
    rejected("bad simplex", Complex, [(1, 1)])
    rejected("non-cover", k.partners, [(1, 2)])
    rejected("reused cell", k.partners, [(1, 3), (1, 5)])
    rejected("weak Morse bound", morse.inequalities, [0, 0], [1, 1])
    rejected("strong Morse bound", morse.inequalities, [2, 0, 0, 1], [1, 0, 0, 0])
    rejected("critical Euler sum", morse.inequalities, [1, 1], [1, 0])
    # An isolated vertex and a full 5-simplex exercise mixed dimensions.
    k = Complex([(6,), tuple(range(6))])
    pairs = [(i, k.index[(0,) + s]) for i, s in enumerate(k.cells) if 0 < s[0] < 6]
    record = records.field(k, pairs)
    records.check_field(k, record)
    require(record["counts"] == [2, 0, 0, 0, 0, 0], "disconnected cone")
