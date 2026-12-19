"""Check integral primal/dual witnesses directly, independent of the producer."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
from struct import pack, unpack
import sys


# Named cases are checked for vertex count, edge count and optimum after
# validating the primal and dual independently of these coverage targets.
EXAMPLES = {
    "series_parallel": (7, 8, 8),
    "layered_blocking": (11, 15, 12),
    "bridge": (8, 10, 3),
    "diamond": (4, 5, 2),
    "asymmetric_pushback": (6, 7, 6),
    "parallel_antiparallel": (4, 8, 10),
    "circulation": (10, 13, 9),
    "pure_circulation": (5, 4, 0),
    "rational_face": (5, 5, 1),
    "binary32_16777216": (5, 5, 16_777_217),
    "binary32_100000000": (5, 5, 100_000_001),
    "wide_integers": (4, 5, 2**61 + 6),
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def validate_graph(row):
    require(type(row) is dict and type(row.get("name")) is str, "record")
    fields = set("name n edges flow value S initial steps paths cycles".split())
    if row["name"] == "rational_face":
        fields.add("fractional")
    require(set(row) == fields, "schema")
    n, edges, flow = row["n"], row["edges"], row["flow"]
    # The exhaustive cut check below is intentionally limited to small graphs.
    require(type(n) is int and 2 <= n <= 11, "vertex count")
    require(type(edges) is list and type(flow) is list and len(flow) == len(edges),
            "edge and flow dimensions")
    for edge in edges:
        require(type(edge) is list and len(edge) == 3 and
                all(type(x) is int for x in edge), "integer edge")
        u, v, c = edge
        require(0 <= u < n and 0 <= v < n and u != v and c > 0, "edge domain")
    require(sum(c for _, _, c in edges) < 2**63, "aggregate capacity")
    require(all(type(f) is int for f in flow), "integrality")
    require(type(row["value"]) is int and row["value"] >= 0, "integer value")
    side = row["S"]
    require(type(side) is list and all(type(v) is int and 0 <= v < n for v in side)
            and len(side) == len(set(side)) and 0 in side and n - 1 not in side,
            "cut partition")
    if row["name"] not in EXAMPLES:
        # Encode the actual graph independently and require every code exactly once.
        require(n in (3, 4), "exhaustive graph size")
        base, label = (2, "unit") if n == 4 else (3, "ternary")
        code, seen = 0, set()
        for u, v, c in edges:
            require((u, v) not in seen and c < base, "simple graph capacity")
            seen.add((u, v))
            position = u * (n - 1) + v - int(v > u)
            code += c * base**position
        require(row["name"] == f"{label}-{code}", "exhaustive graph code")


def divergence(n, edges, flow):
    net = [0] * n
    for (u, v, _), amount in zip(edges, flow, strict=True):
        net[u] += amount
        net[v] -= amount
    return net


def feasible(n, edges, flow, value):
    require(all(0 <= f <= edge[2] for f, edge in zip(flow, edges, strict=True)), "bounds")
    require(divergence(n, edges, flow) == [value] + [0] * (n - 2) + [-value],
            "divergence")


def check_dual(edges, flow, value, side):
    # For any feasible real x, sum_e (p_u-p_v)x_e = |x| <= sum_e y_e c_e.
    # Equality here gives an LP upper bound attained by the submitted primal.
    objective = 0
    for (u, v, cap), f in zip(edges, flow, strict=True):
        drop = int(u in side) - int(v in side)
        y = int(u in side and v not in side)
        require(y >= 0 and y >= drop, "dual feasibility")
        require(y * (cap - f) == 0, "forward saturation")
        require((y - drop) * f == 0, "backward crossing")
        objective += y * cap
    require(objective == value, "duality gap")


def all_cuts(n, edges, value, side):
    smallest = set(range(n))
    for bits in range(1 << (n - 2)):
        left = {0} | {v for v in range(1, n - 1) if bits & (1 << (v - 1))}
        cost = sum(cap for u, v, cap in edges if u in left and v not in left)
        require(cost >= value, "smaller cut")
        if cost == value:
            smallest.intersection_update(left)
    require(smallest == side, "intersection of all minimum cuts")


def residual(edges, flow):
    arcs = {}
    for i, (u, v, capacity) in enumerate(edges, 1):
        f = flow[i - 1]
        if capacity > f:
            arcs[i] = (u, v, capacity - f)
        if f:
            arcs[-i] = (v, u, f)
    return arcs


def levels(arcs):
    # Distance labels by relaxation. No augmenting path search or tie-breaking.
    distance = {0: 0}
    changed = True
    while changed:
        changed = False
        for u, v, _ in arcs.values():
            if u in distance and (v not in distance or distance[v] > distance[u] + 1):
                distance[v] = distance[u] + 1
                changed = True
    return distance


def walks(row, kind):
    """Validate every walk against edge identities, orientation and simplicity."""
    edges, n = row["edges"], row["n"]
    require(type(row[kind]) is list, "walk list")
    for pair in row[kind]:
        require(type(pair) is list and len(pair) == 2, "walk pair")
        amount, labels = pair
        require(type(amount) is int and amount > 0, "positive integer weight")
        require(type(labels) is list and labels, "empty walk")
        vertices = []
        for label in labels:
            require(type(label) is int and 1 <= abs(label) <= len(edges)
                    and (kind == "steps" or label > 0), "edge identity")
            u, v, _ = edges[abs(label) - 1]
            if label < 0:
                u, v = v, u
            if vertices:
                require(vertices[-1] == u, "walk adjacency")
            else:
                vertices.append(u)
            vertices.append(v)
        if kind in ("initial", "cycles"):
            require(vertices[0] == vertices[-1], "cycle closure")
            vertices.pop()
        else:
            require(vertices[0] == 0 and vertices[-1] == n - 1, "path terminals")
        require(len(set(vertices)) == len(vertices), "walk simplicity")
        yield amount, labels


def reconstruct(row):
    total = [0] * len(row["edges"])
    value = 0
    for kind in ("paths", "cycles"):
        for weight, walk in walks(row, kind):
            for i in walk:
                total[i - 1] += weight
            if kind == "paths":
                value += weight
    require(value == row["value"], "path weight")
    require(total == row["flow"], "decomposition")


def binary32(x):
    return unpack(">f", pack(">f", x))[0]


def check_rounding(row, partial):
    # At this prefix the only source edge still has exactly one unit available.
    big = int(row["name"].split("_")[1])
    require(row["edges"] == [[0, 1, big + 1], [1, 2, big], [1, 3, 1],
                             [2, 4, big], [3, 4, 1]], "rounding network")
    cap = row["edges"][0][2]
    require(cap - partial[0] == 1 and row["value"] == big + 1, "unit residual")
    require(binary32(binary32(cap) - binary32(partial[0])) == 0, "false saturation")
    incoming, outgoing, unit = row["flow"][:3]
    drift = binary32(binary32(binary32(incoming) - binary32(outgoing)) - unit)
    require(incoming - outgoing - unit == 0 and drift == -1, "binary32 drift")


def replay(row):
    n, edges, name = row["n"], row["edges"], row["name"]
    flow = [0] * len(edges)
    for amount, cycle in walks(row, "initial"):
        for i in cycle:
            flow[i - 1] += amount
    feasible(n, edges, flow, 0)
    arcs = residual(edges, flow)
    lengths, value = [], 0
    steps = list(walks(row, "steps"))
    if name.startswith("binary32_"):
        require(len(steps) == 2, "rounding prefix and correction")
    for index, (amount, path) in enumerate(steps):
        require(all(i in arcs for i in path), "missing residual arc")
        require(amount == min(arcs[i][2] for i in path), "bottleneck")
        if name != "diamond" or index:
            require(levels(arcs)[n - 1] == len(path), "shortest path")
        if name == "layered_blocking":
            if not lengths or len(path) != lengths[-1]:
                phase = levels(arcs)
                lengths.append(len(path))
            for i in path:
                u, v, _ = arcs[i]
                require(phase[v] == phase[u] + 1, "level graph")
        for i in path:
            flow[abs(i) - 1] += amount if i > 0 else -amount
        value += amount
        feasible(n, edges, flow, value)
        arcs = residual(edges, flow)
        if name == "layered_blocking":
            last = index + 1 == len(steps)
            if last or len(steps[index + 1][1]) != len(path):
                admissible = {i: a for i, a in arcs.items() if a[0] in phase and
                              phase.get(a[1]) == phase[a[0]] + 1}
                require(n - 1 not in levels(admissible), "unblocked level path")
        if name == "diamond" and index == 0:
            forward = {i: a for i, a in arcs.items() if i > 0}
            require(value == 1 and n - 1 not in levels(forward), "greedy trap")
            require(n - 1 in levels(arcs), "residual escape")
        if name.startswith("binary32_") and index == 0:
            check_rounding(row, flow)

    require(value == row["value"] and flow == row["flow"], "replay")
    reached = set(levels(arcs))
    require(n - 1 not in reached and reached == set(row["S"]), "residual cut")
    if name == "layered_blocking":
        require(lengths == [3, 4, 5], "blocking phases")
    if name == "asymmetric_pushback":
        require(any(i < 0 for _, path in row["steps"] for i in path), "no pushback")
    if name == "diamond":
        require(edges == [[0, 1, 1], [1, 2, 1], [2, 3, 1], [0, 2, 1], [1, 3, 1]]
                and row["steps"] == [[1, [1, 2, 3]], [1, [4, -2, 5]]], "diamond")
        # At value two, both terminal cuts force all four terminal arcs to one.
        # Conservation at vertex 1 then forces the remaining arc to zero.
        require(value == 2 and flow == [1, 0, 1, 1, 1], "unique optimum")
    if name in ("circulation", "pure_circulation"):
        require(row["cycles"] and bool(row["paths"]) == (name == "circulation"),
                "circulation example")


def verify_row(row):
    validate_graph(row)
    n, edges, flow, value = row["n"], row["edges"], row["flow"], row["value"]
    side = set(row["S"])
    feasible(n, edges, flow, value)
    check_dual(edges, flow, value, side)
    all_cuts(n, edges, value, side)
    reconstruct(row)
    replay(row)
    if row["name"] == "rational_face":
        pairs = row["fractional"]
        require(type(pairs) is list and len(pairs) == len(edges), "LP dimension")
        fractional = []
        for pair in pairs:
            require(type(pair) is list and len(pair) == 2 and
                    all(type(a) is int for a in pair) and pair[1] > 0, "rational")
            fractional.append(Fraction(*pair))
        require(any(f.denominator > 1 for f in fractional), "nonintegral optimum")
        feasible(n, edges, fractional, value)
        check_dual(edges, fractional, value, side)


def exercise_edges(row):
    # Keep bounds valid to isolate Kirchhoff's law. A direct terminal arc
    # changes only the specified terminal balances, never an interior balance.
    n, edges, flow, value = row["n"], row["edges"], row["flow"], row["value"]
    expected = [value] + [0] * (n - 2) + [-value]
    for i, (u, v, capacity) in enumerate(edges):
        test = flow.copy()
        delta = -1 if flow[i] == capacity else 1
        test[i] += delta
        net = divergence(n, edges, test)
        difference = {j: a - b for j, (a, b) in enumerate(zip(net, expected)) if a != b}
        require(difference == {u: delta, v: -delta}, "unit perturbation")
        if row["name"] in ("circulation", "pure_circulation"):
            require(any(net[1:-1]), "missing interior violation")
        try:
            feasible(n, edges, test, value)
        except ValueError as exc:
            require(str(exc) == "divergence", "wrong perturbation failure")
        else:
            raise ValueError("accepted altered edge")


def mutate(examples):
    # Each test must trip the intended mathematical check, independently of hashes.
    tests = [
        ("diamond", ("edges", 0, 2), 0, "edge domain"),
        ("diamond", ("flow", 0), True, "integrality"),
        ("diamond", ("flow", 0), 1.0, "integrality"),
        ("diamond", ("flow", 0), 2, "bounds"),
        ("diamond", ("flow", 1), -1, "bounds"),
        ("diamond", ("value",), 1, "divergence"),
        ("diamond", ("S",), [0, 3], "cut partition"),
        ("diamond", ("S",), [0, 0], "cut partition"),
        ("diamond", ("S",), [0, 1], "forward saturation"),
        ("diamond", ("S",), [0, 2], "intersection of all minimum cuts"),
        ("diamond", ("steps", 0, 0), 2, "bottleneck"),
        ("diamond", ("steps", 1, 1, 1), 2, "walk adjacency"),
        ("diamond", ("steps", 1, 1, 1), 0, "edge identity"),
        ("diamond", ("steps", 1, 1), [1, 5], "missing residual arc"),
        ("diamond", ("steps",), [], "replay"),
        ("diamond", ("paths", 0, 0), 2, "path weight"),
        ("diamond", ("paths", 1, 1), [1, 5], "decomposition"),
        ("diamond", ("paths", 0, 1), [1], "path terminals"),
        ("diamond", ("paths", 0, 1), [1, -2, 3], "edge identity"),
        ("layered_blocking", ("steps", 0), [1, [1, 5, 11, 12]], "shortest path"),
        ("layered_blocking", ("steps", 1), None, "walk pair"),
        # 6 -> 5 is saturated but 5 -> 6 carries seven units back into S.
        ("circulation", ("S",), [0, 6, 7], "backward crossing"),
        ("circulation", ("cycles",), [], "decomposition"),
        ("circulation", ("cycles", 0, 0), 0, "positive integer weight"),
        ("circulation", ("initial", 0, 1), [5, 6], "cycle closure"),
        ("circulation", ("initial", 0, 1), [5, 6, 7] * 2, "walk simplicity"),
        ("circulation", ("initial", 0, 0), 4, "replay"),
        ("rational_face", ("fractional", 1, 0), 0, "divergence"),
        ("rational_face", ("fractional", 1, 1), 0, "rational"),
        ("rational_face", ("steps",), [[1, [1, 3, 5]]], "replay"),
    ]
    for name, path, replacement, reason in tests:
        row = deepcopy(examples[name])
        obj = row
        for key in path[:-1]:
            obj = obj[key]
        obj[path[-1]] = replacement
        try:
            verify_row(row)
        except ValueError as exc:
            require(str(exc) == reason, f"{name} {path}: expected {reason}, got {exc}")
        else:
            raise ValueError(f"undetected mutation {name} {path}")
    return len(tests)


def unique_keys(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "repeated key")
    return obj


def verify(path):
    seen, examples, counts = set(), {}, Counter()
    with path.open(encoding="utf-8") as data:
        for line_number, line in enumerate(data, 1):
            try:
                row = json.loads(line, object_pairs_hook=unique_keys)
                verify_row(row)
                exercise_edges(row)
                name = row["name"]
                require(name not in seen, "duplicate graph")
                seen.add(name)
                if name in EXAMPLES:
                    require((row["n"], len(row["edges"]), row["value"]) == EXAMPLES[name],
                            "named case coverage")
                    examples[name] = row
                for key in ("edges", "steps", "paths", "cycles"):
                    counts[key] += len(row[key])
                counts["cuts"] += 1 << (row["n"] - 2)
                counts["reversals"] += sum(i < 0 for _, p in row["steps"] for i in p)
            except ValueError as exc:
                raise ValueError(f"flow record {line_number}: {exc}") from exc
    expected = EXAMPLES.keys() | {f"unit-{i}" for i in range(4096)} | {
        f"ternary-{i}" for i in range(729)}
    require(seen == expected, "network coverage")
    tests = mutate(examples)
    print(f"flow PASS networks={len(seen)} edges={counts['edges']} cuts={counts['cuts']} "
          f"steps={counts['steps']} reversals={counts['reversals']} "
          f"paths={counts['paths']} cycles={counts['cycles']} "
          f"mutations={counts['edges'] + tests} binary32=2")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) == 2 else
           Path(__file__).resolve().parent / "data" / "flow.jsonl")
