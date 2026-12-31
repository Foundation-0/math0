"""Binary fault propagation for the compact one-ancilla schedules."""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

from collections import Counter
from functools import reduce
from operator import xor
from codes import bits, mask
from distance import logical_labels, run, roots_for, check_word


def columns(a, sector, rounds):
    """Return (detectors, logical parity, multiplicity) after merging exact duplicates.

    Data errors propagate into opposite check readouts. The propagating
    ancilla component fans out to a suffix of the same-type check.
    """
    n = a["n"]
    x = len(a["X"])
    g, h = a[sector], a["Z" if sector == "X" else "X"]
    m = len(h)
    tg, th = a["times"][:x], a["times"][x:]
    if sector == "Z":
        tg, th = th, tg
    labels = logical_labels(h, g, n)
    read = [{} for _ in range(n)]
    for j, (r, t) in enumerate(zip(h, th)):
        for q, u in zip(r, t):
            read[q][j] = u
    syn = [mask(r) for r in read]
    if rounds == 0:
        return [(v, b, 1) for v, b in zip(syn, labels)], m
    events = Counter()
    for cycle in range(rounds):

        def add(det, lab):
            if det or lab:
                events[(det << (cycle * m), lab)] += 1

        for j in range(m):
            # Wrong eigenstate at reset or outcome at measurement
            add((1 << j) | (1 << (m + j)), 0)
            add((1 << j) | (1 << (m + j)), 0)

        def wire(q, t):
            now = mask(j for j, u in read[q].items() if u > t)
            return now | ((syn[q] ^ now) << m)

        # A storage location before the first gate on each wire.
        for q in range(n):
            add(syn[q], labels[q])
        for r, t in zip(h, th):
            for q, u in zip(r, t):
                add(wire(q, u), labels[q])
                j = next(j for j, v in read[q].items() if v == u)
                add((1 << j) | (1 << (m + j)), 0)
        for r, t in zip(g, tg):
            det = lab = 0
            for u, q in sorted(zip(t, r), reverse=True):
                add(det, lab)
                delta = wire(q, u)
                add(delta, labels[q])
                det ^= delta
                lab ^= labels[q]
            if not (not det and not lab): raise VerificationError("circuits.py:63: not det and not lab")
    return [(v, b, mul) for (v, b), mul in events.items()], (rounds + 1) * m


def compact_bound(a, sector, binary, cap):
    """Relax time information. Any number of rounds can only be harder."""
    n, d = a["n"], a["target"]
    g, h = a[sector], a["Z" if sector == "X" else "X"]
    tg = a["times"][: len(g)] if sector == "X" else a["times"][len(a["X"]) :]
    effects = [1 << q for q in range(n)]
    hooks = []
    roots = roots_for(a)
    stride = a["orbits"][0]
    for start in range(0, len(g), stride):
        for cut in range(2, len(g[start]) - 1):
            roots.append((len(effects), len(effects) + stride))
            for i in range(start, start + stride):
                effects.append(mask(q for u, q in sorted(zip(tg[i], g[i]))[cut:]))
                hooks.append((i, cut))
    # The translation action must preserve the schedule too.
    if not (all(tg[j] == tg[j // stride * stride] for j in range(len(tg)))):
        raise VerificationError("circuits.py:83: all(tg[j] == tg[j // stride * stride] for j in range(len(tg)))")
    cols = logical_labels(h, g, n)
    labels = [reduce(xor, (cols[j] for j in bits(v)), 0) for v in effects]
    rows = [
        [j for j, v in enumerate(effects) if (v & mask(r)).bit_count() % 2] for r in h
    ]
    lower = (d + max(map(len, g)) // 2 - 1) // (max(map(len, g)) // 2)
    tests = []
    for w in range(lower, min(cap, d - 1) + 1):
        result = run(binary, rows, labels, roots, w)
        tests.append(result)
        if result["support"]:
            v = reduce(xor, (effects[j] for j in result["support"]), 0)
            check_word(list(bits(v)), h, g, n)
            break
        lower = w + 1
    out = dict(lower=lower, upper=d, relaxation=tests)
    if tests and tests[-1]["support"]:
        th = a["times"][len(g) :] if sector == "X" else a["times"][: len(h)]
        schedule = [dict(zip(r, t)) for r, t in zip(h, th)]

        def reads(q, u):
            return mask(j for j, r in enumerate(schedule) if r.get(q, -1) > u)

        choices = {0: []}
        for z in tests[-1]["support"]:
            if z < n:
                options = {
                    reads(z, t): ["data", z, t]
                    for t in [-1] + sorted(r[z] for r in schedule if z in r)
                }
            else:
                i, cut = hooks[z - n]
                suffix = sorted(zip(tg[i], g[i]))[cut:]
                options = {
                    reduce(xor, (reads(q, t) for t, q in suffix), 0): [
                        "ancilla",
                        i,
                        cut,
                    ]
                }
            choices = {
                a0 ^ b0: f + [v0]
                for a0, f in choices.items()
                for b0, v0 in options.items()
            }
        s = min(choices, key=int.bit_count)
        faults = choices[s] + [["read", j] for j in bits(s)]
        if len(faults) < d:
            out.update(upper=len(faults), one_round_faults=faults)
    return out


def flagged_bound(a, sector, binary, cap=None):
    """A flag between data gates 1 and 2 and between w-1 and w.
    Undetected propagating faults on a check combine into intervals,
    each of cost at least two unless equivalent to a single site.
    """
    n, d = a["n"], a["target"]
    g, h = a[sector], a["Z" if sector == "X" else "X"]
    tg = a["times"][: len(g)] if sector == "X" else a["times"][len(a["X"]) :]
    effects = [1 << q for q in range(n)]
    roots = roots_for(a)
    stride = a["orbits"][0]
    w = len(g[0])
    for start in range(0, len(g), stride):
        if not (all(tg[i] == tg[start] for i in range(start, start + stride))):
            raise VerificationError("circuits.py:149: all(tg[i] == tg[start] for i in range(start, start + stride))")
        for size in range(3, 1 + w // 2):
            for cut in range(w if size * 2 != w else size):
                roots.append((len(effects), len(effects) + stride))
                for i in range(start, start + stride):
                    qubits = [q for u, q in sorted(zip(tg[i], g[i]))]
                    effects.append(mask((qubits * 2)[cut : cut + size]))
    cols = logical_labels(h, g, n)
    labels = [reduce(xor, (cols[j] for j in bits(v)), 0) for v in effects]
    rows = [
        [j for j, v in enumerate(effects) if (v & mask(r)).bit_count() % 2] for r in h
    ]
    costs = [1] * n + [2] * (len(labels) - n)
    limit = min(cap or d - 1, d - 1)
    proof = run(binary, rows, labels, roots, limit, costs)
    while proof["support"]:
        v = reduce(xor, (effects[j] for j in proof["support"]), 0)
        check_word(list(bits(v)), h, g, n)
        limit = sum(costs[j] for j in proof["support"]) - 1
        proof = run(binary, rows, labels, roots, limit, costs)
    return dict(lower=limit + 1, upper=d, exclusion=proof)
