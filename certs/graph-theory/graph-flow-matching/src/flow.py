"""Local exact checks for directed flow, circulation, and augmentation proofs."""

import struct
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from common import edges, fields, integer, rational, require, vertices


MAX_REPLAY_EDGES = 5_000_000
_FLOW = ("kind", "n", "edges", "capacities", "flow", "s", "t", "S", "T", "value")
_CIRC = ("kind", "n", "edges", "lower", "upper")


def _numbers(data, size):
    require(type(data) is list and len(data) == size, "wrong vector length")
    return [rational(x) for x in data]


def _partition(r, n):
    left, right = vertices(r["S"], n), vertices(r["T"], n)
    require(not (left & right) and len(left) + len(right) == n, "invalid bipartition")
    return left, right


def _balances(n, arcs, flow):
    net = [0] * n
    for (u, v), amount in zip(arcs, flow):
        net[u] += amount
        net[v] -= amount
    return net


def _outgoing(arcs, weights, side):
    return sum(w for (u, v), w in zip(arcs, weights) if u in side and v not in side)


def _network(r):
    n = integer(r["n"], 2, 200_000)
    s, t = (integer(r[key], 0, n - 1) for key in ("s", "t"))
    left, right = _partition(r, n)
    require(s in left and t in right, "cut must separate the terminals")
    arcs = edges(r["edges"], n, directed=True)
    caps = _numbers(r["capacities"], len(arcs))
    flow = _numbers(r["flow"], len(arcs))
    for f, c in zip(flow, caps):
        require(0 <= f <= c, "capacity violation")
    return n, s, t, left, arcs, caps, flow, rational(r["value"])


def _maximum(r):
    fields(r, *_FLOW)
    require(r["kind"] == "max_flow", "expected a max-flow certificate")
    n, s, t, left, arcs, caps, flow, value = _network(r)
    net = _balances(n, arcs, flow)
    require(all(b == 0 for v, b in enumerate(net) if v not in (s, t)), "nonconserving flow")
    require(net[s] == value and net[t] == -value, "incorrect flow value")
    require(_outgoing(arcs, caps, left) == value, "positive duality gap")
    return s, t, arcs, caps, value


def _circulation(r):
    feasible = r["kind"] == "circulation"
    extra = ("flow",) if feasible else ("S", "T", "incoming", "outgoing")
    fields(r, *_CIRC, *extra)
    n = integer(r["n"], 1, 200_000)
    arcs = edges(r["edges"], n, directed=True)
    lower, upper = (_numbers(r[key], len(arcs)) for key in ("lower", "upper"))
    require(all(a <= b for a, b in zip(lower, upper)), "inverted bounds")
    if feasible:
        flow = _numbers(r["flow"], len(arcs))
        require(all(a <= f <= b for a, f, b in zip(lower, flow, upper)), "bound violation")
        require(not any(_balances(n, arcs, flow)), "unbalanced circulation")
    else:
        left, right = _partition(r, n)
        incoming = _outgoing(arcs, lower, right)
        outgoing = _outgoing(arcs, upper, left)
        require(incoming == rational(r["incoming"]), "wrong inbound lower sum")
        require(outgoing == rational(r["outgoing"]), "wrong outbound upper sum")
        require(incoming > outgoing, "Hoffman inequality holds on this cut")


def _replay(r):
    """Check full bottleneck augmentations with a repeated path schedule."""
    fields(r, "kind", "optimum", "start", "cycle", "amounts", "total")
    s, t, arcs, caps, optimum = _maximum(r["optimum"])
    require(type(r["start"]) is list and type(r["cycle"]) is list, "bad schedule")
    start, cycle = r["start"], r["cycle"]
    amounts = r["amounts"]
    require(type(amounts) is list and cycle and len(amounts) >= len(start) + len(cycle),
            "truncated schedule")
    residual = {}
    for (u, v), c in zip(arcs, caps):
        require((u, v) not in residual, "ambiguous antiparallel trace")
        residual[u, v], residual[v, u] = c, 0
    for path in start + cycle:
        vertices(path, r["optimum"]["n"])
        require(len(path) >= 2 and path[0] == s and path[-1] == t, "bad path terminals")
        require(all(e in residual for e in zip(path, path[1:])), "absent residual edge")
    # Bound work even when a very long path is represented only once.
    repeats, tail = divmod(len(amounts) - len(start), len(cycle))
    steps_needed = sum(len(path) - 1 for path in start + cycle[:tail])
    steps_needed += repeats * sum(len(path) - 1 for path in cycle)
    require(steps_needed <= MAX_REPLAY_EDGES, "trace exceeds replay limit")
    total = 0
    for i, amount in enumerate(amounts):
        path = start[i] if i < len(start) else cycle[(i - len(start)) % len(cycle)]
        steps = list(zip(path, path[1:]))
        delta = min(residual[e] for e in steps)
        require(delta > 0 and delta == rational(amount), "incorrect bottleneck")
        for u, v in steps:
            residual[u, v] -= delta
            residual[v, u] += delta
        total += delta
    require(total == rational(r["total"]) and total <= optimum, "incorrect trace value")


def _drift(r):
    """Check an exact defect and reproduce a specific rounded false acceptance."""
    fields(r, *_FLOW, "bits", "fault")
    n, s, t, left, arcs, caps, flow, value = _network(r)
    bits = integer(r["bits"])
    require(bits in (32, 64), "unknown float format")
    # Conversion through binary64 must be exact for binary32 inputs.
    limit = 2**53 if bits == 32 else 2**63 - 1
    require(all(x.denominator == 1 and 0 <= x <= limit for x in caps + [value]),
            "expected small enough integer capacities")
    require(all(x.denominator == 1 for x in flow), "expected integer flow")
    net = _balances(n, arcs, flow)
    gap = _outgoing(arcs, caps, left) - value
    require(net[s] == value, "incorrect exact source value")
    internal = [b for i, b in enumerate(net) if i not in (s, t)]
    if r["fault"] == "gap":
        require(gap == 1 and not any(internal), "expected a unit gap")
    else:
        require(r["fault"] == "conservation", "unknown drift class")
        require(gap == 0 and sum(map(abs, internal)) == 1, "expected unit imbalance")

    # Round every operation in the supplied order, including conversion of inputs.
    fmt = struct.Struct(">f" if bits == 32 else ">d")

    def rounded(x):
        return fmt.unpack(fmt.pack(float(x)))[0]

    balance = [0.0] * n
    cut = 0.0
    for (u, v), c, f in zip(arcs, caps, flow):
        balance[u] = rounded(balance[u] + rounded(f))
        balance[v] = rounded(balance[v] - rounded(f))
        if u in left and v not in left:
            cut = rounded(cut + rounded(c))
    require(cut == rounded(value), "gap survives rounding")
    require(balance[s] == cut and balance[t] == -cut, "rounded terminal mismatch")
    require(all(b == 0 for i, b in enumerate(balance) if i not in (s, t)),
            "imbalance survives rounding")


def verify(r):
    require(type(r) is dict, "expected a flow record")
    kind = r.get("kind")
    if kind == "max_flow":
        _maximum(r)
    elif kind in ("circulation", "hoffman"):
        _circulation(r)
    elif kind == "augmentation":
        _replay(r)
    else:
        require(kind == "drift", "unknown flow record")
        _drift(r)
