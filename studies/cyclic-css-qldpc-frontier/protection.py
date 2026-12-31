"""Schedules and exact local Pauli propagation for protected checks.

Probe pair measurements commute with the data couplings on their own legs.
Condition on their outcomes, and subtract the resulting Pauli frame.
"""


class VerificationError(Exception):
    """Raised when an exact verification check fails."""

from collections import Counter
from functools import reduce
from operator import xor
from codes import mask, bits, audit
from distance import logical_labels

# Data slots 0..b-1 and b+2..2b+1. Leg i meets data i and b+i
# in the compact time order. Each tuple is (CNOT slot, parity probe).
PROBES = {
    3: [[(1, 0), (2, 2), (3, 1)], [(2, 0), (3, 3), (4, 1)], [(3, 2), (4, 3)]],
    4: [
        [(1, 0), (3, 3), (4, 4), (5, 7)],
        [(2, 0), (4, 1), (5, 4), (6, 5)],
        [(3, 1), (4, 2), (5, 5), (6, 6)],
        [(4, 3), (5, 2), (6, 7), (7, 6)],
    ],
}
P14_ORDER = "532104201534425301340251205143410235354102104325512403351240"


def scheme(a, style):
    b = len(a["X"][0]) // 2
    order = a["times"]
    if style == "flag":
        if not (a["n"] == 168): raise VerificationError("protection.py:31: a[\"n\"] == 168")
        order = [
            list(map(int, P14_ORDER[i : i + 6]))
            for i in range(0, 60, 6)
            for _ in range(14)
        ]
        legs = [[0, 1, 2, 3, 4, 5]]
        slots = [0, 2, 3, 4, 5, 7]
        taps = [[(1, 0), (6, 0)]]
    else:
        if not (style == "split"): raise VerificationError("protection.py:41: style == \"split\"")
        legs = [[i, i + b] for i in range(b)]
        slots = list(range(b)) + list(range(b + 2, 2 * b + 2))
        taps = PROBES[b]
    test = dict(a, times=order)
    audit(test)
    return order, legs, slots, taps


def local(legs, slots, taps):
    """Each probe reads the XOR of two leg bits (possibly the same leg).
    Choose a spanning tree, taking leg zero as the frame reference.
    """
    w = len(slots)
    e = 1 + max(j for t in taps for _, j in t)
    edges = [[] for _ in range(e)]
    for i, t in enumerate(taps):
        for _, j in t:
            edges[j].append(i)
    frame = {0: 0}
    tree = set()
    while len(frame) < len(legs):
        prev = len(frame)
        for j, (u, v) in enumerate(edges):
            if (u in frame) != (v in frame):
                if u not in frame:
                    u, v = v, u
                frame[v] = frame[u] ^ (1 << j)
                tree.add(j)
        if not (len(frame) > prev): raise VerificationError("protection.py:70: len(frame) > prev")
    cycles = [
        (1 << j) ^ frame[u] ^ frame[v]
        for j, (u, v) in enumerate(edges)
        if j not in tree
    ]

    def correct(data, z):
        for i, row in enumerate(legs):
            if (frame[i] & z).bit_count() % 2:
                data ^= mask(row)
        flags = mask(i for i, c in enumerate(cycles) if (z & c).bit_count() % 2)
        return data, flags

    # Each elementary fault is after a gate, on either or both outputs.
    # An idle leg flip has a suffix identical to one of these or a full
    # leg (zero after the frame, modulo the check).
    elementary = {(0, 0)}
    for i, row in enumerate(legs):
        events = [(slots[j], 1 << j, 0) for j in row] + [
            (t, 0, 1 << j) for t, j in taps[i]
        ]
        data = z = 0
        for _, d, p in sorted(events, reverse=True):
            elementary.update(
                (correct(data, z), correct(d, p), correct(data ^ d, z ^ p))
            )
            data ^= d
            z ^= p
        if not (correct(data, z) in [(0, 0), ((1 << w) - 1, 0)]):
            raise VerificationError("protection.py:99: correct(data, z) in [(0, 0), ((1 << w) - 1, 0)]")
    reachable = {(0, 0)}
    audit_log = []
    for cost in range(1, w // 2):
        reachable = {(a ^ c, b ^ d) for a, b in reachable for c, d in elementary}
        residuals = sorted({min(a, ((1 << w) - 1) ^ a) for a, b in reachable if b == 0})
        worst = max(
            v.bit_count() if v.bit_count() <= w // 2 else w - v.bit_count()
            for v in residuals
        )
        if len(legs) > 1:
            if not (worst <= cost): raise VerificationError("protection.py:110: worst <= cost")
        else:
            if not (worst <= cost or cost == 2):
                raise VerificationError("protection.py:112: worst <= cost or cost == 2")
            for v in residuals:
                if v.bit_count() == 3:
                    if not (v in (7, 14, 28)): raise VerificationError("protection.py:115: v in (7, 14, 28)")
        audit_log.append([cost, len(reachable), len(residuals), worst])
    return dict(
        frame=[frame[j] for j in range(len(legs))],
        cycles=cycles,
        probe_edges=edges,
        local_exhaustion=audit_log,
    )


def plan(a, style):
    order, legs, slots, taps = scheme(a, style)
    gadget = local(legs, slots, taps)
    rows = a["X"] + a["Z"]
    w = len(slots)
    count = len(legs) + len(gadget["probe_edges"])
    gates = [[] for _ in range(w + 2)]
    for i, (r, tt) in enumerate(zip(rows, order)):
        off = a["n"] + count * i
        data = [q for t, q in sorted(zip(tt, r))]
        if not (sorted(tt) == list(range(w))):
            raise VerificationError("protection.py:135: sorted(tt) == list(range(w))")

        def add(t, u, v):
            gates[t].append([u, v] if i < len(a["X"]) else [v, u])

        for j, row in enumerate(legs):
            for k in row:
                add(slots[k], off + j, data[k])
            for t, k in taps[j]:
                add(t, off + j, off + len(legs) + k)
    for layer in gates:
        if not (len({v for gate in layer for v in gate}) == 2 * len(layer)):
            raise VerificationError("protection.py:146: len({v for gate in layer for v in gate}) == 2 * len(layer)")
    return dict(
        **gadget,
        style=style,
        depth=len(gates),
        legs=legs,
        order=order,
        total_qubits=a["n"] + len(rows) * count,
        ancillas_per_check=count,
        gates=gates,
    )


def protected_columns(a, sector, rounds, design):
    """Backward propagation of each binary output coordinate through CNOTs.
    The raw outputs are opposite-check parity, final data, same-type probes.
    """
    n = a["n"]
    rows = a["X"] + a["Z"]
    h, g = (a["Z"], a["X"]) if sector == "X" else (a["X"], a["Z"])
    m = len(h)
    offset = 0 if sector == "X" else len(h)
    check_offset = len(g) if sector == "X" else 0
    labs = logical_labels(h, g, n)
    e = len(design["probe_edges"])
    b = len(design["legs"])
    nf = len(design["cycles"])
    stride = design["ancillas_per_check"]
    effects = [0] * design["total_qubits"]
    for q in range(n):
        effects[q] = 1 << (m + q)
    read = []
    for j in range(m):
        for k in range(b):
            q = n + (check_offset + j) * stride + k
            effects[q] = 1 << j
            read.append(q)
    for i in range(len(g)):
        for j in range(e):
            q = n + (offset + i) * stride + b + j
            effects[q] = 1 << (m + n + i * e + j)
            read.append(q)
    raw = Counter(effects[q] for q in read)  # measurement
    for layer in reversed(design["gates"]):
        for u, v in layer:
            raw[effects[u]] += 1
            raw[effects[v]] += 1
            if sector == "Z":
                u, v = v, u
            effects[u] ^= effects[v]
    raw.update(effects[q] for q in read)  # initialization
    raw.update(effects[:n])  # round input
    syn = [mask(j for j, r in enumerate(h) if q in r) for q in range(n)]

    def correct(v):
        p = v >> (n + m)
        now = v & ((1 << m) - 1)
        data = (v >> m) & ((1 << n) - 1)
        flags = 0
        while p:
            i = ((p & -p).bit_length() - 1) // e
            z = (p >> (i * e)) & ((1 << e) - 1)
            p ^= z << (i * e)
            flags |= mask(
                j for j, c in enumerate(design["cycles"]) if (c & z).bit_count() % 2
            ) << (i * nf)
            for j, f in enumerate(design["frame"]):
                if (f & z).bit_count() % 2:
                    leg = effects[n + (offset + i) * stride + j]
                    data ^= (leg >> m) & ((1 << n) - 1)
                    now ^= leg & ((1 << m) - 1)
        final = reduce(xor, (syn[q] for q in bits(data)), 0)
        label = reduce(xor, (labs[q] for q in bits(data)), 0)
        return now | ((now ^ final) << m), flags, label

    # An arbitrary initial leg bit must become only a frame choice.
    for i in range(len(g)):
        for j in range(b):
            if not (correct(effects[n + (offset + i) * stride + j]) == (0, 0, 0)):
                raise VerificationError("protection.py:224: correct(effects[n + (offset + i) * stride + j]) == (0, 0, 0)")
    events = Counter()
    for v, mul in raw.items():
        s, flags, label = correct(v)
        if s or flags or label:
            for t in range(rounds):
                det = (s << (m * t)) | (flags << ((rounds + 1) * m + t * len(g) * nf))
                events[det, label] += mul
    return [(s, l, v) for (s, l), v in events.items()], (rounds + 1) * m + rounds * len(
        g
    ) * nf
