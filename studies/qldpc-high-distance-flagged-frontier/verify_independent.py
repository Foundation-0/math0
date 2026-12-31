#!/usr/bin/env python3
"""Independent exhaustive CSS and circuit verifier for the staged submissions.

No challenge or constructor imports. Integers are GF(2) vectors, bit j denotes
coordinate j. Physical fault signatures come from a backwards Pauli sweep,
with the pinned Stim DEM used as an additional check and to index witnesses.
"""

import argparse
import copy
import json
import os
import sys
from collections import Counter
from itertools import combinations
from math import comb, dist, isclose, isfinite
from pathlib import Path

import networkx as nx
import stim

HOME = Path(__file__).resolve().parent
EXPECTED = {
    "79-16-7": (7, 2, 3, 13),
    "53-7-7": (7, 2, 3, 13),
    "47-5-5": (5, 2, 2, 7),
    "55-7-5": (5, 2, 2, 7),
    "62-9-5": (5, 2, 2, 7),
    "44-2-8": (6, 1, 2, 10),
    "34-2-7-b": (6, 1, 2, 10),
    "94-6-7": (5, 2, 2, 7),
    "111-6-8": (5, 2, 2, 7),
    "79-15-6": (6, 2, 2, 9),
    "55-9-6": (6, 2, 2, 9),
    "89-18-6": (6, 2, 2, 10),
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def bits(row, n):
    require(all(type(i) is int and 0 <= i < n for i in row), "index")
    require(len(set(row)) == len(row), "repeated index")
    return sum(1 << i for i in row)


def reduce_by(v, pivots):
    while v:
        top = v.bit_length() - 1
        if top not in pivots:
            break
        v ^= pivots[top]
    return v


def basis(rows):
    pivots = {}
    for v in rows:
        remainder = reduce_by(v, pivots)
        if remainder:
            pivots[remainder.bit_length() - 1] = remainder
    return pivots


def matrix(doc):
    n = doc["n"]
    x, z = [[bits(row, n) for row in doc["checks"][s]] for s in "XZ"]
    require(all(x + z), "empty check")
    require(
        all((a & b).bit_count() % 2 == 0 for a in x for b in z), "CSS orthogonality"
    )
    ranks = [len(basis(m)) for m in [x, z]]
    require(n - sum(ranks) == doc["k"], "rank")
    return x, z


def exact(n, own, opp, target, witness):
    """Split supports of weight < d across two syndrome tables, streaming the larger half."""
    pivots = basis(own)
    cols = [sum(((row >> j) & 1) << i for i, row in enumerate(opp)) for j in range(n)]
    if len(witness) < target:
        v = bits(witness, n)
        require(
            not (
                all((v & row).bit_count() % 2 == 0 for row in opp)
                and reduce_by(v, pivots)
            ),
            "lighter logical",
        )
    small = (target - 1) // 2
    table = {0: 0}
    tested = 1
    for weight in range(1, target - small):
        for group in combinations(range(n), weight):
            sy = 0
            for j in group:
                sy ^= cols[j]
            tested += 1
            if sy in table:
                v = sum(1 << j for j in group)
                require(not reduce_by(v ^ table[sy], pivots), "lighter logical")
            elif weight <= small:
                table[sy] = sum(1 << j for j in group)
    v = bits(witness, n)
    require(
        len(witness) == target
        and all((v & row).bit_count() % 2 == 0 for row in opp)
        and reduce_by(v, pivots),
        "bad logical witness",
    )
    return {
        "half_supports": tested,
        "stored_syndromes": len(table),
        "covered_supports": sum(comb(n, t) for t in range(1, target)),
    }


def graph_layer(layer):
    graph = nx.Graph()
    graph.add_edges_from((r, -q - 1) for r, q in layer)
    ok, embedding = nx.check_planarity(graph)
    require(ok, "nonplanar layer")
    embedding.check_structure()
    return graph


def cover(layers, rows):
    target = Counter((r, q) for r, row in enumerate(rows) for q in row)
    require(
        all(layers)
        and Counter(tuple(pair) for layer in layers for pair in layer) == target,
        "edge multiset",
    )


def layout(doc, route):
    pts = [tuple(p) for p in doc["locality"]["coordinates"]]
    layers = doc["locality"]["layers"]
    require(
        len(pts) == doc["n"]
        and all(len(p) == 2 and all(map(isfinite, p)) for p in pts),
        "coordinates",
    )
    require(max(Counter(pts).values()) <= layers, "overlap")
    require(
        min(dist(a, b) for a, b in combinations(set(pts), 2)) >= 1 - 1e-12, "spacing"
    )
    rows = doc["checks"]["X"] + doc["checks"]["Z"]
    diameter = max(dist(pts[i], pts[j]) for r in rows for i, j in combinations(r, 2))
    require(
        isclose(
            diameter,
            doc["locality"]["interaction_radius"],
            abs_tol=1e-12,
            rel_tol=1e-14,
        )
        and diameter <= (4 if layers == 1 else 7) + 1e-12,
        "diameter",
    )
    for layer in route["edges"]:
        graph_layer(layer)
    cover(route["edges"], rows)
    if route["flags"]:
        # Each private flag is a leaf on plane 0.
        graph_layer(
            route["edges"][0]
            + [
                [j, doc["n"] + j * route["flags"] + h]
                for j in range(len(rows))
                for h in range(route["flags"])
            ]
        )
    if len(route["edges"]) == 1:
        drawing(doc, route["edges"][0])
    else:
        # The full simple bipartite Tanner graph exceeds the planar Euler bound.
        require(
            sum(map(len, rows)) > 2 * (doc["n"] + len(rows)) - 4, "planar lower bound"
        )
    return diameter


def drawing(doc, layer):
    # Treat the decimal coordinates as rationals for the segment test.
    pts = [tuple(p) for p in doc["locality"]["coordinates"]]
    from fractions import Fraction

    points = [
        tuple(Fraction(str(t)) for t in p)
        for p in pts + doc["circuit"]["ancilla_coordinates"]
    ]

    def orient(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    edges = [(doc["n"] + i, j) for i, j in layer]
    require(len(set(points)) == len(points), "coincident vertex")
    for i, j in edges:
        a, b = points[i], points[j]
        for k, c in enumerate(points):
            if k not in (i, j) and not orient(a, b, c):
                require(
                    sum((v - u) * (v - w) for u, v, w in zip(a, c, b)) > 0,
                    "vertex on segment",
                )
    for (i, j), (u, v) in combinations(edges, 2):
        if i != u and j != v:
            a, b, c, d = (points[t] for t in (i, j, u, v))
            require(
                not (
                    orient(a, b, c) * orient(a, b, d) < 0
                    and orient(c, d, a) * orient(c, d, b) < 0
                ),
                "crossing",
            )


def schedule(doc, slots):
    x, z = (doc["checks"][s] for s in "XZ")
    cover([layer for layer in slots if layer], x + z)
    times = {}
    for t, layer in enumerate(slots):
        for side in zip(*layer):
            require(len(set(side)) == len(side), "slot conflict")
        for pair in layer:
            times[tuple(pair)] = t
    # Unwanted X-ancilla to Z-ancilla transfer in the binary CNOT map.
    for i, a in enumerate(x):
        for j, b in enumerate(z, len(x)):
            overlap = set(a).intersection(b)
            require(
                sum(times[i, q] < times[j, q] for q in overlap) % 2 == 0,
                "ancilla transfer",
            )
    return times


def check_skeleton(doc, route, circuit, side):
    """Match every preparation, measurement and CNOT, including flags, in both memories."""
    n = doc["n"]
    x = len(doc["checks"]["X"])
    r = x + len(doc["checks"]["Z"])
    flags = route["flags"]
    anc = list(range(n, n + r))
    suffix = "X" if side == "X" else ""
    data = list(range(n))
    expected = [[("R" + suffix, data)]]
    order = []
    for _ in range(doc["circuit"]["rounds"]):
        start = [("RX", anc[:x]), ("R", anc[x:])]
        end = [("MX", anc[:x]), ("M", anc[x:])]
        flag_count = r * flags
        flag_id = lambda j, h: n + r + j * flags + h
        gates = []
        flags_used = Counter()
        for layer, flag_layer in zip(
            route["schedule"], route["flag_schedule"], strict=True
        ):
            ops = layer + [[j, flag_id(j, h)] for j, h in flag_layer]
            require(
                ops and len(set(j for j, q in ops)) == len(ops), "ancilla collision"
            )
            flags_used.update(tuple(p) for p in flag_layer)
            gates.append([(n + j, q) if j < x else (q, n + j) for j, q in ops])
        require(
            flags_used == Counter({(j, h): 2 for j in range(r) for h in range(flags)}),
            "flag use",
        )
        xf = list(range(n + r, n + r + x * flags))
        zf = list(range(n + r + x * flags, n + r + flag_count))
        start[1][1].extend(xf)
        start.append(("RX", zf))
        end[1][1].extend(xf)
        end.append(("MX", zf))

        expected.append(start)
        expected.extend(
            [[("CX", [i for pair in layer for i in pair])] for layer in gates]
        )
        expected.append(end)
        order.extend(anc)
        if flags:
            order.extend(xf + zf)
    expected.append([("M" + suffix, data)])
    order.extend(data)
    got = [[]]
    for inst in circuit:
        if inst.name == "TICK":
            got.append([])
        elif inst.name not in ("DETECTOR", "OBSERVABLE_INCLUDE"):
            got[-1].append(
                (
                    inst.name,
                    [t.value for t in inst.targets_copy()],
                    inst.gate_args_copy(),
                )
            )
    require(len(got) == len(expected), "tick count")
    for instructions, plan in zip(got, expected):
        want = []
        active = set()
        for name, qs in plan:
            require(len(set(qs)) == len(qs) and active.isdisjoint(qs), "wire collision")
            active.update(qs)
            want.append((name, qs, [0.001] if name.startswith("M") else []))
            if name in ("R", "RX", "CX"):
                want.append(
                    (
                        {"R": "X_ERROR", "RX": "Z_ERROR", "CX": "DEPOLARIZE2"}[name],
                        qs,
                        [0.001],
                    )
                )
        idle = sorted(set(data) - active)
        if idle:
            want.append(("DEPOLARIZE1", idle, [0.001]))
        require(instructions == want, "physical schedule or noise recipe")
    return order


def measurements(c, order, doc, side, flags):
    """Translate measurement references into independent binary output masks."""
    n, k = doc["n"], doc["k"]
    x, z = matrix(doc)
    own, other = (x, z) if side == "X" else (z, x)
    m = len(x + z)
    offset = 0 if side == "X" else len(x)
    used = 0
    detector = []
    logical = {}
    for gate in c:
        if gate.name in ("M", "MX"):
            used += len(gate.targets_copy())
        elif gate.name in ("DETECTOR", "OBSERVABLE_INCLUDE"):
            refs = gate.targets_copy()
            require(
                all(
                    t.is_measurement_record_target and -used <= t.value < 0
                    for t in refs
                ),
                "measurement reference",
            )
            indices = tuple(sorted(used + t.value for t in refs))
            require(len(indices) == len(set(indices)), "repeated record")
            if gate.name == "DETECTOR":
                detector.append(indices)
            else:
                j = int(gate.gate_args_copy()[0])
                require(
                    j not in logical and all(i >= len(order) - n for i in indices),
                    "observable support",
                )
                logical[j] = indices
    require(
        used == len(order) and set(logical) == set(range(k)), "measurement coverage"
    )
    obs = [bits([order[i] for i in logical[j]], n) for j in range(k)]
    require(
        len(basis(own + obs)) == len(basis(own)) + k
        and all((a & b).bit_count() % 2 == 0 for a in obs for b in other),
        "observable basis",
    )
    # Anchor checks, differences, closure, and independent flag readouts.
    reps = doc["circuit"]["rounds"]
    stride = m * (1 + flags)
    wanted = {}
    for j in range(len(own)):
        site = offset + j
        wanted[(site,)] = 1 << site
        data = [used - n + q for q in doc["checks"][side][j]]
        wanted[tuple([(reps - 1) * stride + site] + sorted(data))] = 1 << site
    for rep in range(reps):
        for j in range(m):
            t = rep * stride + j
            if rep:
                wanted[(t - stride, t)] = (
                    1 << j if offset <= j < offset + len(own) else 0
                )
            if flags:
                for h in range(flags):
                    u = m + j * flags + h
                    wanted[(rep * stride + u,)] = 1 << u
    require(Counter(detector) == Counter(wanted.keys()), "detector set")
    sensitivities = [0] * len(order)
    for j, row in enumerate(detector + [logical[i] for i in range(k)]):
        for i in row:
            sensitivities[i] ^= 1 << j
    return sensitivities, [wanted[row] for row in detector]


def faults(c, masks):
    """Propagate each physical Pauli fault to its detector and observable signature."""
    x, z = [0] * c.num_qubits, [0] * c.num_qubits
    signatures = {}
    counter = len(masks)
    count = 0
    for index in reversed(range(len(c))):
        gate = c[index]
        name = gate.name
        qs = [a.value for a in gate.targets_copy()]
        if name in ("M", "MX"):
            for q in reversed(qs):
                counter -= 1
                value = masks[counter]
                signatures.setdefault(value, (index, q, 1))
                count += 1
                x[q], z[q] = (value, 0) if name == "M" else (0, value)
        elif name in ("RX", "R"):
            for q in qs:
                x[q] = z[q] = 0
        elif name == "CX":
            for u, v in zip(qs[::2], qs[1::2]):
                x[u] ^= x[v]
                z[v] ^= z[u]
        elif name in ("X_ERROR", "Z_ERROR"):
            for q in qs:
                count += 1
                signatures.setdefault((x if name == "X_ERROR" else z)[q], (index, q, 1))
        elif name in ("DEPOLARIZE1", "DEPOLARIZE2"):
            width = int(name[-1])
            for start in range(0, len(qs), width):
                values = [0]
                for q in qs[start : start + width]:
                    for delta in (x[q], z[q]):
                        values += [v ^ delta for v in values]
                for choice, value in enumerate(values[1:], 1):
                    signatures.setdefault(value, (index, qs[start], choice))
                    count += 1
        else:
            require(
                name in ("DETECTOR", "OBSERVABLE_INCLUDE", "TICK"), "unexpected gate"
            )
    require(counter == 0, "unresolved measurement")
    signatures.pop(0, None)
    return count, signatures


def model_columns(c):
    cols = []
    dem = c.detector_error_model(decompose_errors=False, flatten_loops=True)
    for operation in dem:
        if operation.type != "error":
            continue
        value = 0
        for target in operation.targets_copy():
            if target.is_relative_detector_id():
                value ^= 1 << target.val
            elif target.is_logical_observable_id():
                value ^= 1 << (c.num_detectors + target.val)
            else:
                raise ValueError("composite target")
        cols.append(value)
    return cols


def memory(c, doc, route, side):
    order = check_skeleton(doc, route, c, side)
    masks, projection = measurements(c, order, doc, side, route["flags"])
    events, possible = faults(c, masks)
    columns = model_columns(c)
    require(set(columns) == set(possible), "physical fault / DEM disagreement")
    m = c.num_detectors
    window = (1 << m) - 1
    claim = doc["circuit"]["d_circ"][side]
    d = doc["distance"]["d"]
    witness = claim["witness"]
    bits(witness, len(columns))
    require(witness == sorted(witness), "circuit witness order")
    require(d == claim["value"] == len(witness), "hook loss or wrong fault count")
    total = 0
    explicit = []
    for j in witness:
        total ^= columns[j]
        explicit.append(possible[columns[j]])
    require(total and total & window == 0, "circuit upper bound")
    require(len({pair[:2] for pair in explicit}) == d, "incompatible physical faults")

    # XOR each protected check through time and compress each flag to one bit.
    # This linear image preserves any undetected logical, including its action.
    rows = doc["checks"]["X"] + doc["checks"]["Z"]
    r = len(rows)
    g = route["flags"]
    size = r * (1 + g)

    def project(value):
        syn = value & window
        out = (value >> m) << size
        while syn:
            j = syn.bit_length() - 1
            out ^= projection[j]
            syn ^= 1 << j
        return out

    unique = set(map(project, possible))
    singles = [project(t) for t in masks[-doc["n"] :]]
    data = set(singles) | {0}
    require(data <= unique | {0}, "missing final readout errors")
    expected_checks = doc["checks"][side]
    offset = 0 if side == "X" else len(doc["checks"]["X"])
    for q, col in enumerate(singles):
        sy = sum((q in row) << (j + offset) for j, row in enumerate(expected_checks))
        require(col & ((1 << size) - 1) == sy, "projected data syndrome")
    flag_mask = ((1 << (r * g)) - 1) << r
    grouped = [set() for _ in rows]
    for u in unique:
        f = (u & flag_mask) >> r
        if not f:
            require(u in data, "undetected single hook")
        else:
            j = (f.bit_length() - 1) // g
            require(f >> (j * g) << (j * g) == f, "multi-check flag")
            grouped[j].add(u)
    # Enumerate the local spans of flagged error signatures with exact minimum costs.
    # Every zero-flag element is either covered by data errors at no higher cost,
    # or retained at its actual cost for the final bounded search.
    specials = set()
    total_states = 0
    for ii, (row, generators) in enumerate(zip(rows, grouped)):
        cost = {0: 0}
        for u in generators:
            for a, w in list(cost.items()):
                if cost.get(u ^ a, w + 2) > w + 1:
                    cost[u ^ a] = w + 1
        total_states += len(cost)
        local = {0: 0}
        for q in row:
            for a, w in list(local.items()):
                e = a ^ singles[q]
                local[e] = min(local.get(e, w + 1), w + 1)
        for u, w in cost.items():
            if u & flag_mask or u in data or local.get(u, 1000) <= w:
                continue
            require(
                w == 2 and local.get(u) == 3 and d <= 6,
                f"unresolved local hook {side} {ii} {row} {w=} {u=} {local.get(u)=} {generators=}",
            )
            specials.add(u)
    # The code calculation rules out the data-only case. With d<=6 at most
    # two cost-two residuals fit. Check all completions by single-qubit faults.
    tests = 0
    synmask = (1 << r) - 1
    for count in range(1, min((d - 1) // 2, len(specials)) + 1):
        budget = d - 1 - 2 * count
        completions = {}
        for t in range(budget + 1):
            for block in combinations(singles, t):
                u = 0
                for j in block:
                    u ^= j
                completions.setdefault(u & synmask, set()).add(u >> size)
        for group in combinations(specials, count):
            u = 0
            for j in group:
                u ^= j
            tests += 1
            require(
                not (completions.get(u & synmask, set()) - {u >> size}),
                "residual hook logical",
            )
    audit = {
        "local_span_states": total_states,
        "cost_two_triples": len(specials),
        "exception_sets": tests,
        "distinct_data_signatures": len(data) - 1,
    }

    return {
        "d_circ": d,
        "physical_paulis": events,
        "mechanisms": len(columns),
        "distinct_signatures_checked": len(unique),
        "projection": audit,
        "witness": witness,
        "physical_witness": explicit,
    }


def rejected(operation, reason):
    try:
        operation()
    except ValueError as problem:
        require(str(problem) == reason, "wrong rejection " + str(problem))
        return reason
    raise ValueError("missed corruption " + reason)


def corruptions(doc, route, x, z):
    bad = copy.deepcopy(doc)
    bad["checks"]["X"][0].pop()
    checks = {"flip_X_bit": rejected(lambda: matrix(bad), "CSS orthogonality")}
    slots = route["schedule"]
    for i, j in combinations(range(len(slots)), 2):
        test = list(slots)
        test[i], test[j] = test[j], test[i]
        try:
            schedule(doc, test)
        except ValueError as error:
            require(str(error) == "ancilla transfer", "swap must preserve matching")
            checks["swap_slots"] = [i, j, str(error)]
            break
    require("swap_slots" in checks, "no order-sensitive pair")
    d = doc["distance"]["d"]
    checks["inflate_d"] = rejected(
        lambda: exact(doc["n"], x, z, d + 1, doc["distance"]["X"]["witness"]),
        "lighter logical",
    )
    # Start with a genuine layer and add just one missing incidence. If
    # every one-edge extension stays abstractly planar, test a real crossing
    # on the fixed drawing and a one-edge corruption of an extended layer.
    rows = doc["checks"]["X"] + doc["checks"]["Z"]
    for i, layer in enumerate(route["edges"]):
        graph = graph_layer(layer)
        for r, q in (
            (r, q)
            for r in range(len(rows))
            for q in range(doc["n"])
            if q not in rows[r]
        ):
            graph.add_edge(r, -1 - q)
            ok = nx.check_planarity(graph)[0]
            graph.remove_edge(r, -1 - q)
            if not ok:
                checks["nonplanar_addition"] = [
                    i,
                    r,
                    q,
                    rejected(
                        lambda trial=layer + [[r, q]]: graph_layer(trial),
                        "nonplanar layer",
                    ),
                ]
                return checks
    layer = route["edges"][0]
    missing = [
        [r, q] for r, row in enumerate(rows) for q in range(doc["n"]) if q not in row
    ]
    for edge in missing:
        try:
            drawing(doc, layer + [edge])
        except ValueError as error:
            if str(error) == "crossing":
                checks["crossing_edge"] = [edge, str(error)]
                checks["extra_wire"] = rejected(
                    lambda added=edge: cover([layer + [added]], rows), "edge multiset"
                )
                break
    require("crossing_edge" in checks, "no new crossing")
    for preload, edge in combinations(missing, 2):
        fixture = layer + [preload]
        graph_layer(fixture)
        try:
            graph_layer(fixture + [edge])
        except ValueError as error:
            require(str(error) == "nonplanar layer", "wrong planarity response")
            checks["nonplanar_fixture"] = {
                "initial_extra": preload,
                "added": edge,
                "error": str(error),
            }
            return checks
    raise ValueError("no nonplanar extension")


def check(root, slug, negative=True):
    code = json.loads((root / "codes" / (slug + ".json")).read_text())
    cert = json.loads((root / "certs" / (slug + ".json")).read_text())
    route = json.loads((HOME / "routing" / (slug + ".json")).read_text())
    n, k, d = map(int, slug.split("-")[:3])
    require(
        (code["n"], code["k"], code["distance"]["d"], code["code_type"])
        == (n, k, d, "CSS"),
        "parameters",
    )
    require(
        cert["d_exact"]
        and cert["d"] == d
        and cert["verification"]["level"] == "proof_log",
        "certificate",
    )
    require(
        code["circuit"]["stim_version"] == stim.__version__ == "1.16.0", "Stim version"
    )
    require(code["circuit"]["rounds"] == d, "syndrome cycles")
    x, z = matrix(code)
    row_weights = [v.bit_count() for v in x + z]
    columns = [[sum((v >> j) & 1 for v in h) for j in range(n)] for h in (x, z)]
    require(
        route["row_weights"] == row_weights and route["column_weights"] == columns,
        "row/column weights",
    )
    hardware = (
        max(row_weights),
        code["locality"]["layers"],
        len(route["edges"]),
        len(route["schedule"]),
    )
    require(hardware == EXPECTED[slug], "resources")
    diameter = layout(code, route)
    schedule(code, route["schedule"])
    result = {
        "slug": slug,
        "rank": [len(basis(m)) for m in (x, z)],
        "row_weights": row_weights,
        "columns": columns,
        "max_total_column": max(map(sum, zip(*columns))),
        "hardware": hardware,
        "diameter": diameter,
        "layer_edges": list(map(len, route["edges"])),
        "cycles": d,
    }
    for s, a, b in [("X", x, z), ("Z", z, x)]:
        block = code["distance"][s]
        require(
            block["value"] == d
            and cert["sides"][s]["exact"]
            and cert["sides"][s]["value"] == d,
            "side claim",
        )
        count = exact(n, a, b, d, block["witness"])
        c = stim.Circuit.from_file(
            root / "circuits" / slug / ("memory_" + s.lower() + ".stim")
        )
        result[s] = {
            "distance": d,
            "enumeration": count,
            "witness": block["witness"],
            "memory": memory(c, code, route, s),
        }
    if negative:
        result["rejected"] = corruptions(code, route, x, z)
        damaged = copy.deepcopy(route)
        for slot in damaged["flag_schedule"]:
            if slot:
                slot.pop()
                break
        result["rejected"]["remove_flag_coupling"] = rejected(
            lambda: check_skeleton(code, damaged, c, "Z"), "flag use"
        )
        inflated = copy.deepcopy(code)
        inflated["circuit"]["d_circ"]["Z"]["value"] += 1
        result["rejected"]["inflate_circuit"] = rejected(
            lambda: memory(c, inflated, route, "Z"), "hook loss or wrong fault count"
        )
    return result


if __name__ == "__main__":
    require(
        os.environ.get("CUDA_VISIBLE_DEVICES") == "",
        "set CUDA_VISIBLE_DEVICES to empty",
    )
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", action="store_true")
    parser.add_argument("slugs", nargs="*")
    options = parser.parse_args()
    names = options.slugs or list(EXPECTED)
    print(
        json.dumps(
            {
                "python": sys.version.split()[0],
                "isolated": sys.flags.isolated,
                "optimized": sys.flags.optimize,
                "no_bytecode": sys.dont_write_bytecode,
                "stim": stim.__version__,
                "networkx": nx.__version__,
                "warning_options": sys.warnoptions,
            }
        )
    )
    for name in names:
        root = HOME / ".runs" / name if options.runs else HOME
        print(json.dumps(check(root, name), sort_keys=True), flush=True)
    print("PASS", len(names), "codes and", 2 * len(names), "memory experiments")
