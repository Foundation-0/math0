"""Construct normal-play DAG certificates using forward moves and sum witnesses."""

from itertools import combinations, product


def _row(name, index, state, edges, g, witnesses):
    return {
        "graph": name, "id": index, "state": list(state), "edges": sorted(edges),
        "g": g, "w": witnesses, "outcome": "N" if g else "P",
    }


def _dag(name, states, followers):
    """Use the first transition in target-ID order witnessing each smaller value."""
    table = []
    ids = {s: i for i, s in enumerate(states)}
    for s, i in ids.items():
        edges = sorted({ids[t] for t in followers(s)})
        destinations = {}
        for j in edges:
            destinations.setdefault(table[j]["g"], j)
        mex = 0
        while mex in destinations:
            mex += 1
        table.append(_row(name, i, s, edges, mex, [destinations[k] for k in range(mex)]))
    return table


def _pins(state):
    mask, = state
    for i in range(mask.bit_length()):
        for removed in (1 << i, 3 << i):
            if mask & removed == removed:
                yield (mask ^ removed,)


def _partitions(n, lower=1):
    if n == 0:
        yield ()
    for first in range(lower, n + 1):
        for tail in _partitions(n - first, first):
            yield (first, *tail)


def _splits(parts):
    for i, h in enumerate(parts):
        for left in range(1, (h + 1) // 2):
            yield tuple(sorted((*parts[:i], *parts[i + 1:], left, h - left)))


def _subtraction(moves, count):
    name = "sub-" + "-".join(map(str, moves))

    def followers(state):
        n, = state
        return ((n - d,) for d in moves if d <= n)

    table = _dag(name, ((n,) for n in range(count)), followers)
    values = [row["g"] for row in table]
    memory = max(moves)
    seen = {}
    for i in range(count - memory + 1):
        window = tuple(values[i:i + memory])
        if window in seen:
            start = seen[window]
            proof = {
                "graph": name, "moves": list(moves), "n0": start, "period": i - start,
                "left": values[start:start + memory], "right": list(window),
            }
            return table, proof
        seen[window] = i
    raise ValueError("increase subtraction prefix to reach a repeated window")


def _sum(name, *factors):
    """Give each tuple a dense ID. Choose a lower option via the highest changed bit."""
    ids = {s: i for i, s in enumerate(product(*(range(len(f)) for f in factors)))}
    rows = []
    for state, index in ids.items():
        components = [factor[j] for factor, j in zip(factors, state)]
        total = 0
        edges = []
        for k, source in enumerate(components):
            total ^= source["g"]
            for j in source["edges"]:
                edges.append(ids[(*state[:k], j, *state[k + 1:])])
        witnesses = []
        for goal in range(total):
            for k, source in enumerate(components):
                required = source["g"] ^ total ^ goal
                if required < source["g"]:
                    target = source["w"][required]
                    witnesses.append(ids[(*state[:k], target, *state[k + 1:])])
                    break
            else:
                raise ValueError("missing XOR witness")
        rows.append(_row(name, index, state, edges, total, witnesses))
    return rows


def generate():
    heap = _dag("heap", ((h,) for h in range(16)), lambda s: ((k,) for k in range(s[0])))
    pins = _dag("kayles", ((x,) for x in range(512)), _pins)
    parts = [s for n in range(15) for s in _partitions(n)]
    parts.sort(key=lambda s: (sum(s), -len(s), s))
    splits = _dag("grundy", parts, _splits)
    graphs = heap + pins + splits
    periods = []
    small = [m for size in range(1, 7) for m in combinations(range(1, 7), size)]
    larger = [(2, 4, 7), (2, 5, 7), (1, 4, 10), (2, 3, 10, 13)]
    subtraction = {}
    for moves in small + larger:
        table, proof = _subtraction(moves, 32 if max(moves) <= 6 else 128)
        subtraction[moves] = table
        graphs.extend(table)
        periods.append(proof)

    graphs.extend(_sum("nim3", *([heap[:8]] * 3)))
    graphs.extend(_sum("nim4", *([heap[:5]] * 4)))
    graphs.extend(_sum("pair", pins[:32], [r for r in splits if sum(r["state"]) <= 5]))
    graphs.extend(_sum("mixed", heap[:4], pins[:8], [r for r in splits if sum(r["state"]) <= 4],
                       subtraction[1, 3, 4][:6]))
    return {"graphs.jsonl": graphs, "periods.jsonl": periods}
