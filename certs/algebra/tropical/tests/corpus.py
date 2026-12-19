"""Positive controls and deterministic inputs with falsified claims."""

from fractions import Fraction as Q
from itertools import product
from random import Random

from tropical import encode, prove
from tropical.geometry import newton, relu
from tropical.io import MAX_FIELD
from tropical.opt import assignment, spectral


def controls():
    """Include valid alternate proofs to catch an equality-to-generator test."""
    yield "GRAPH max 2 2 0 1 3 1 0 1 MEAN 2 CYCLE 2 1 0 POT 6 5 CRITICAL 2 0 1 1 0 PERIOD 2 DIVERGES\n"
    yield "RELU 2 1 0 0 1 -1 0 0 -1 F 2 0 0 0 1 0 0 G 2 0 0 0 -1 0 0 LINES 0 REGIONS 1 0 0 0 1 0 0\n"
    for value in (MAX_FIELD, -MAX_FIELD, Q(1, MAX_FIELD)):
        yield prove(f"ASSIGN 1 {value}\n")
    yield encode(spectral(64, [(0, 63, 2), (63, 0, -2)]))
    yield encode(assignment([[0] * 32 for _ in range(32)]))
    yield encode(relu([(1, k, -k*k, 1) for k in range(10)]))
    yield encode(relu([(1, 0, -1, 1), (1, 0, -1 - Q(1, 10**24), 1)]))
    yield encode(newton([(i, j, -i*j) for i, j in product(range(4), range(5))]))
    rng = Random(93203)
    for n in range(1, 7):
        def weight():
            return Q(rng.randrange(-8, 9), rng.randrange(1, 6))

        for _ in range(4):
            arcs = [(i, j, weight()) for i, j in product(range(n), repeat=2)
                    if rng.randrange(3) == 0]
            for mode in ("min", "max"):
                yield encode(spectral(n, arcs, mode))
            yield encode(assignment([[weight() for _ in range(n)] for _ in range(n)]))
            yield encode(relu([tuple(weight() for _ in range(4)) for _ in range(n)]))
        for d in (2, 3):
            yield encode(newton([(*point, weight()) for point in product(range(2), repeat=d)]))


def changed(fields, i):
    """Perturb one exact field without breaking rational spelling."""
    new = fields.copy()
    new[i] = 0 if fields[i] == "X" else Q(fields[i]) + Q(7, 13)
    return encode(new)


def changes(cases):
    """Change source data and proof values with an exact reason for rejection."""
    for proof in cases.values():
        t = proof.split()
        if t[0] == "GRAPH":
            # No shortest-path distance can be perturbed. Critical edges
            # participate in tight cycles and cannot move individually.
            if "STAR" in t:
                for i in range(t.index("STAR") + 1, len(t)):
                    yield "evidence", changed(t, i)
            c = t.index("CRITICAL")
            for i in range(c + 2, t.index("PERIOD"), 2):
                u, v = t[i:i + 2]
                for k in range(4, t.index("MEAN"), 3):
                    if t[k:k+2] == [u, v]:
                        yield "instance", changed(t, k + 2)
            if t[c + 1] != "0":
                yield "evidence", changed(t, t.index("MEAN") + 1)
                yield "evidence", changed(t, t.index("POT") + 1 + int(t[c + 2]))
            i = t.index("PERIOD") + 1
            yield "evidence", encode([*t[:i], int(t[i]) + 1, *t[i+1:]])
        if t[0] == "ASSIGN":
            # The primal value fixes all individual chosen costs. All
            # displayed prices contribute to a checked dual sum.
            k, n = t.index("BEST"), int(t[1])
            for i in range(n):
                yield "instance", changed(t, 2 + i*n + int(t[k + 2 + i]))
            yield "evidence", changed(t, k + 1)
            for i in range(k + 2 + n, k + 2 + 3*n):
                yield "evidence", changed(t, i)
            if "GAP" in t:
                yield "evidence", changed(t, t.index("GAP") + 1)
                for i in range(t.index("BAN"), len(t)):
                    if t[i] != "BAN":
                        yield "evidence", changed(t, i)
        if t[0] == "NEWTON":
            d = int(t[1])
            # Only perturb marked lifts, never an invisible term.
            k = t.index("CELLS") + 2
            used = 0
            for i in range(k, t.index("DUAL"), d + 2):
                used |= int(t[i])
                for j in range(i + 1, i + d + 2):
                    yield "evidence", changed(t, j)
            for i in range(int(t[2])):
                if used & (1 << i):
                    yield "instance", changed(t, 3 + i*(d + 1) + d)
        if t[0] == "RELU":
            # Each nonzero unit has a singleton term in F or G.
            for i in range(2, t.index("F")):
                yield "instance", changed(t, i)
            for left, right in (("F", "G"), ("G", "LINES"), ("LINES", "REGIONS")):
                start, end = t.index(left) + 2, t.index(right)
                # Check the first and last serialized form in each expansion.
                for i in range(start, end):
                    if i < start + 3 or i >= end - 3:
                        yield "evidence", changed(t, i)
            for i in range(t.index("REGIONS") + 2, len(t), 6):
                # Witness locations are flexible. Slopes and offsets are fixed.
                yield "evidence", changed(t, i + 3 + ((i // 6) % 3))


def malformed(cases):
    sample = cases["singleton"]
    for token in ("-0", "+1", "01", "-02", "0/1", "0/7", "2/2", "2/03",
                  "2/0", "1/-2", "1e0", "2.0", "NaN", str(MAX_FIELD + 1),
                  "1/" + str(MAX_FIELD + 1), "9"*200):
        # Replacing all occurrences would still prove the singleton for
        # any legitimate rational, isolating the numeric grammar.
        yield sample.replace("-2/7", token)
    for record in ("\n", " \n", "unknown\n", sample[:-1] + " 0\n",
                   " " + sample, sample.replace(" ", "  "), sample.replace(" ", "\t"),
                   sample.replace(" ", "\x00"), sample[:-1] + "\r\n"):
        yield record
    # Checked arithmetic must fail closed even at the negative endpoint.
    for v in (MAX_FIELD, -MAX_FIELD):
        yield f"ASSIGN 2 {v} 0 0 {v} BEST 0 0 1 0 0 0 0 TIE 1 0\n"
        yield f"RELU 1 {v} 0 1 2 F 2 0 0 0 1 0 2 G 1 0 0 0 LINES 0 REGIONS 1 0 1 1 1 1 1\n"
    yield f"ASSIGN 2 {-MAX_FIELD} 0 0 -1 BEST 0 0 1 0 0 0 0 TIE 1 0\n"
    for name in ("dag", "positive", "unique", "singular", "grid", "mixed", "concurrent"):
        t = cases[name].split()
        for stop in range(1, len(t)):
            yield encode(t[:stop])
    # A consistent edge list cannot excuse an omitted upper cell.
    yield "NEWTON 2 4 0 0 0 1 0 0 0 1 0 1 1 1 CELLS 1 11 0 -1 1 DUAL 0\n"
    # Spurious reachability supported by a disconnected zero cycle.
    yield "GRAPH max 2 1 1 1 0 MEAN 0 CYCLE 1 1 POT 0 0 CRITICAL 1 1 1 PERIOD 1 STAR 0 5 X 0\n"
    yield cases["coincident"].replace("1 2 0 4 0 -4", "1 1 0 4 0 -4")
    yield cases["coincident"].replace("1 2 0 4 0 -4", "0 0 0 0 0 0")
