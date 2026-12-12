"""Replay normal-play certificates using reverse moves and direct graph mex."""

from itertools import combinations
from math import prod


def _require(ok, reason):
    if not ok:
        raise ValueError(reason)


def _integers(xs):
    return type(xs) is list and all(type(x) is int for x in xs)


def _pins():
    # Insert one pin or two neighbors into an empty part of a destination.
    rows = [[] for _ in range(512)]
    additions = [2**k for k in range(9)] + [3 * 2**k for k in range(8)]
    for dst in range(len(rows)):
        for add in additions:
            if dst & add == 0:
                rows[dst + add].append(dst)
    return rows


def _partitions():
    # Enumerate by increasing allowed part size, then reverse unequal splits.
    buckets = [[] for _ in range(15)]
    buckets[0].append(())
    for h in range(1, 15):
        for n in range(h, 15):
            buckets[n].extend(p + (h,) for p in buckets[n - h])
    states = [p for bucket in buckets for p in sorted(bucket, key=lambda t: (-len(t), t))]
    index = dict(zip(states, range(len(states))))
    edges = [set() for _ in states]
    for j, parts in enumerate(states):
        for a, b in combinations(set(parts), 2):
            parent = list(parts)
            parent.remove(a)
            parent.remove(b)
            parent.append(a + b)
            edges[index[tuple(sorted(parent))]].add(j)
    return states, list(map(sorted, edges))


def _takeaway(moves, size):
    edges = [[] for _ in range(size)]
    for dst in range(size):
        for d in moves:
            if dst + d < size:
                edges[dst + d].append(dst)
    return edges


def _check_vertex(row, i, state, edges, values, decreasing=None):
    _require(row.keys() == {"graph", "id", "state", "edges", "g", "w", "outcome"},
             "incorrect DAG fields")
    _require(type(row["id"]) is int and row["id"] == i
             and _integers(row["state"]) and row["state"] == state, "invalid vertex mapping")
    _require(_integers(row["edges"]) and row["edges"] == edges, "edge set mismatch")
    reachable = 0
    first = {}
    for j in edges:
        _require(0 <= j < i, "invalid topological order")
        label = values[j]
        reachable |= 1 << label
        if decreasing is None or j in decreasing:
            first.setdefault(label, j)
    # Isolate the lowest unset bit, retaining *every* higher reachable value.
    g = ((reachable + 1) & ~reachable).bit_length() - 1
    _require(type(row["g"]) is int and row["g"] == g
             and (reachable >> g) & 1 == 0, "wrong direct mex")
    _require(row["outcome"] == ("N" if g else "P"), "wrong outcome")
    w = row["w"]
    _require(_integers(w) and len(w) == g, "invalid witness list")
    for r, j in enumerate(w):
        _require(j in edges and values[j] == r, "invalid witness transition")
        _require(first.get(r) == j, "expected the first lowering witness")
    if g == 0:
        _require(all(values[j] != 0 for j in edges), "P has P follower")
    else:
        _require(values[w[0]] == 0, "missing winning move")
    values.append(g)


def _product(rows, factors, tables):
    sizes = [size for _, size in factors]
    count = prod(sizes)
    _require(len(rows) == count, "incomplete product")
    strides = [prod(sizes[k + 1:]) for k in range(len(sizes))]
    direct = []
    for i, row in enumerate(rows):
        # Mixed-radix decoding covers every tuple exactly once. A change of
        # coordinate k translates the vertex by a multiple of its stride.
        state = []
        edges = []
        decreasing = set()
        total = 0
        for (name, size), stride in zip(factors, strides):
            moves, labels = tables[name]
            v = i // stride % size
            state.append(v)
            total ^= labels[v]
            for u in moves[v]:
                j = i - (v - u) * stride
                edges.append(j)
                if labels[u] < labels[v]:
                    decreasing.add(j)
        _check_vertex(row, i, state, sorted(edges), direct, decreasing)
        _require(direct[i] == total, "direct mex differs from component XOR")


def _period(proof, moves, values):
    _require(proof.keys() == {"graph", "moves", "n0", "period", "left", "right"}
             and all(_integers(proof[k]) for k in ("moves", "left", "right"))
             and proof["moves"] == moves, "wrong subtraction rules")
    n, p = proof["n0"], proof["period"]
    m = max(moves)
    _require(type(n) is int and type(p) is int and n >= 0 and p > 0
             and n + p + m <= len(values), "invalid window bounds")
    left, right = values[n:n + m], values[n + p:n + p + m]
    _require(proof["left"] == left and proof["right"] == right and left == right,
             "invalid period windows")
    # Each next mex uses only the preceding m labels. Equality persists by
    # induction. Pairwise distinct states before n+p certify first recurrence.
    windows = {tuple(values[i:i + m]) for i in range(n + p)}
    _require(len(windows) == n + p, "skipped earlier repeated window")
    _require(values[n:-p] == values[n + p:], "inconsistent continuation")


def check(data):
    _require(type(data) is dict and data.keys() == {"graphs.jsonl", "periods.jsonl"}
             and all(type(rows) is list for rows in data.values()), "wrong normal-play files")
    graphs = {}
    for row in data["graphs.jsonl"]:
        _require(type(row) is dict and type(row.get("graph")) is str, "missing graph label")
        graphs.setdefault(row["graph"], []).append(row)
    proofs = {}
    for record in data["periods.jsonl"]:
        _require(type(record) is dict, "invalid period record")
        name = record.get("graph")
        _require(type(name) is str and name not in proofs, "duplicate or invalid period label")
        proofs[name] = record

    tables = {}

    def base(name, edges, states=None):
        nodes = graphs.get(name, [])
        _require(len(nodes) == len(edges), "missing or extra base vertices")
        labels = []
        for i, row in enumerate(nodes):
            state = [i] if states is None else list(states[i])
            _check_vertex(row, i, state, edges[i], labels)
        tables[name] = edges, labels
        return labels

    base("heap", [list(range(i)) for i in range(16)])
    base("kayles", _pins())
    partitions, joins = _partitions()
    base("grundy", joins, partitions)
    rules = [[i + 1 for i in range(6) if bits >> i & 1] for bits in range(1, 64)]
    rules.extend([[2, 4, 7], [2, 5, 7], [1, 4, 10], [2, 3, 10, 13]])
    _require(len(proofs) == len(rules), "wrong number of period proofs")
    for moves in rules:
        name = "sub" + "".join(f"-{d}" for d in moves)
        labels = base(name, _takeaway(moves, 128 if moves[-1] > 6 else 32))
        _require(name in proofs, "missing period proof")
        _period(proofs[name], moves, labels)

    sums = {
        "nim3": [("heap", 8)] * 3,
        "nim4": [("heap", 5)] * 4,
        "pair": [("kayles", 32), ("grundy", 19)],
        "mixed": [("heap", 4), ("kayles", 8), ("grundy", 12), ("sub-1-3-4", 6)],
    }
    _require(graphs.keys() == tables.keys() | sums.keys(), "wrong graph family")
    for name, factors in sums.items():
        _product(graphs[name], factors, tables)

    rows = data["graphs.jsonl"]
    p_count = sum(row["g"] == 0 for row in rows)
    return {
        "graphs": len(graphs), "vertices": len(rows),
        "edges": sum(len(row["edges"]) for row in rows),
        "mex_witnesses": sum(len(row["w"]) for row in rows),
        "p_positions": p_count, "n_positions": len(rows) - p_count,
        "sum_vertices": sum(len(graphs[name]) for name in sums),
        "sum_edges": sum(len(row["edges"]) for name in sums for row in graphs[name]),
        "periods": len(proofs), "positive_preperiods": sum(r["n0"] > 0 for r in proofs.values()),
    }


def mutations(data):
    rows = data["graphs.jsonl"]
    proofs = data["periods.jsonl"]
    index = {(r["graph"], r["id"]): i for i, r in enumerate(rows)}

    def alter(name, v, **fields):
        i = index[name, v]
        result = rows.copy()
        result[i] = {**rows[i], **fields}
        return {**data, "graphs.jsonl": result}

    yield "heap duplicate vertex", alter("heap", 3, id=2)
    yield "heap omitted move", alter("heap", 2, edges=[0])
    yield "heap loop", alter("heap", 1, edges=[0, 1])
    yield "absent lower witness", alter("heap", 1, w=[])
    yield "repeated lower witness", alter("heap", 2, w=[0, 0])
    yield "illegal winning move", alter("heap", 2, w=[2, 1])
    yield "reachable mex", alter("heap", 2, g=1, w=[0])
    yield "false terminal outcome", alter("heap", 0, outcome="N")
    yield "Kayles removes separated pins", alter("kayles", 5, edges=[0, 1, 4])
    yield "Kayles omits adjacent pair", alter("kayles", 3, edges=[1, 2])
    yield "Grundy equal split", alter("grundy", 3, edges=[2])
    yield "illegal subtraction", alter("sub-2", 2, edges=[0, 1])
    yield "product tuple alias", alter("nim3", 1, state=[0, 0, 0])
    yield "product simultaneous move", alter("nim3", 9, edges=[0, 1, 8])
    yield "product wrong XOR", alter("nim3", 9, g=2)
    yield "non-first Nim witness", alter("nim3", 73, w=[72])
    yield "missing sum vertex", {**data, "graphs.jsonl": rows[:-1]}
    yield "duplicate window record", {**data, "periods.jsonl": proofs + [proofs[0]]}

    def change_proof(**fields):
        return {**data, "periods.jsonl": [{**proofs[0], **fields}, *proofs[1:]]}

    yield "zero period", change_proof(period=0)
    yield "false shift", change_proof(period=1, right=[1])
    yield "nonminimal period", change_proof(period=4)
    yield "truncated right window", change_proof(right=[])
    yield "wrong memory", change_proof(moves=[2])
