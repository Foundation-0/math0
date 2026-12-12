"""Create the named certificates and check their mathematical content."""

from collections import Counter

import chains
from examples import examples
from morse import Complex, euler, inequalities, require
import rounding


# Expected f-vector, rational Betti numbers, critical counts before any flips.
MODELS = {
    "circle": ([3, 3], [1, 1], [1, 1]),
    "sphere": ([4, 6, 4], [1, 0, 1], [1, 0, 1]),
    "torus": ([9, 27, 18], [1, 2, 1], [1, 2, 1]),
    "projective": ([6, 15, 10], [1, 0, 0], [1, 1, 1]),
    "klein": ([9, 27, 18], [1, 1, 0], [1, 2, 1]),
    "dunce": ([13, 39, 27], [1, 0, 0], [1, 1, 1]),
    "ball": ([4, 5, 2], [1, 0, 0], [3, 3, 1]),
}
FLIPS = [((0, 1, 2), (2, 3)), ((1, 3), (0,)), ((0, 2), (2,))]
# Two paths with opposite signs, two with equal signs, three with unit sum.
OBSTRUCTIONS = {"circle": (2, 0), "projective": (2, -2), "dunce": (3, 1)}


def describe(k, delta, counts, mod_two):
    original = k.homology(k.d, mod_two)
    reduced = k.homology(delta, mod_two)
    require(original["betti"] == reduced["betti"], "homology changed")
    slack = inequalities(counts, original["betti"])
    require(slack == reduced["ranks"][1:] + [0], "Morse boundary rank")
    return dict(original, reduced_ranks=reduced["ranks"], slack=slack)


def field(k, pairs):
    mate = k.partners(pairs)
    order, cycle = k.classify(mate)
    require(not cycle, "closed V-path")
    critical = [i for i in k.ids if mate[i] == -1]
    c = k.counts(critical)
    delta, p, i, h = chains.contract(k, pairs)
    return {
        "cells": [list(s) for s in k.cells], "f": k.f, "euler": euler(k.f),
        "pairs": [list(pair) for pair in pairs], "order": order,
        "critical": critical, "counts": c,
        "paths": [[path, sign] for path, sign in k.paths(mate)],
        "boundary": chains.triples(k.d), "reduced": chains.triples(delta),
        "projection": chains.triples(p), "inclusion": chains.triples(i),
        "homotopy": chains.triples(h),
        "rational": describe(k, delta, c, False),
        "mod_two": describe(k, delta, c, True),
    }


def check_paths(k, mate, critical, order, paths, delta):
    """Count all paths by propagation and check every listed path separately."""
    totals = Counter()
    for beta in critical:
        flow = Counter({beta: 1})
        for b in order:
            if not flow[b]:
                continue
            for a in k.d[b]:
                if mate[a] == -1:
                    totals[beta, a] += flow[b]
                elif k.degree[mate[a]] == k.degree[b] and mate[a] != b:
                    flow[mate[a]] += flow[b]
    entries = {j: {} for j in critical}
    seen = set()
    for path, sign in paths:
        require(len(path) >= 2 and len(path) % 2 == 0 and tuple(path) not in seen,
                "invalid or duplicate path")
        seen.add(tuple(path))
        beta, alpha = path[0], path[-1]
        require(totals[beta, alpha] > 0, "wrong path endpoints")
        totals[beta, alpha] -= 1
        weight = 1
        for j, (x, y) in enumerate(zip(path, path[1:])):
            if j % 2 == 0:
                require(y in k.d[x] and mate[x] != y, "invalid downward arc")
                weight *= k.d[x][y]
            else:
                require(mate[x] == y and x in k.d[y], "invalid upward arc")
                weight *= -k.d[y][x]
        require(sign == weight, "path orientation")
        chains.add(entries[beta], {alpha: sign})
    require(not any(totals.values()), "missing paths")
    require(entries == delta, "signed path sum")


def check_field(k, record):
    require(record["cells"] == [list(s) for s in k.cells] and record["f"] == k.f
            and record["euler"] == euler(k.f), "wrong complex")
    pairs = [tuple(pair) for pair in record["pairs"]]
    mate = k.partners(pairs)
    order = record["order"]
    require(sorted(order) == list(k.ids), "not a permutation")
    position = {x: i for i, x in enumerate(order)}
    for a, b in k.covers:
        require((position[a] < position[b]) == (mate[a] == b), "Hasse order")
    critical = [i for i in k.ids if mate[i] == -1]
    counts = k.counts(critical)
    require(critical == record["critical"] and counts == record["counts"], "critical cells")
    delta = chains.verify_maps(k, record, critical)
    check_paths(k, mate, critical, order, record["paths"], delta)
    for key, mod_two in (("rational", False), ("mod_two", True)):
        require(record[key] == describe(k, delta, counts, mod_two), "homology data")
    return pairs


def check_cycle(k, pairs, cycle):
    mate = k.partners(pairs)
    require(len(cycle) >= 5 and cycle[0] == cycle[-1]
            and len(set(cycle)) == len(cycle) - 1, "not a simple cycle")
    for x, y in zip(cycle, cycle[1:]):
        require(x in k.ids and y in k.ids and
                ((x in k.d[y] and mate[x] == y) or (y in k.d[x] and mate[x] != y)),
                "undirected cycle step")


def competing_paths(k, record):
    # These fields have exactly one critical top cell and one just below it.
    top = record["critical"][-1]
    return [(path, sign) for path, sign in record["paths"] if path[0] == top]


def blocked(k, pairs, record):
    trials = []
    for path, _ in competing_paths(k, record):
        changed = k.reverse(pairs, path)
        _, cycle = k.classify(k.partners(changed))
        trials.append(dict(path=path, pairs=[list(pair) for pair in changed], cycle=cycle))
    return trials


def check_blocked(k, pairs, record, trials, expected):
    paths = competing_paths(k, record)
    require((len(paths), sum(s for _, s in paths)) == expected, "wrong path multiplicity")
    require([path for path, _ in paths] == [t["path"] for t in trials], "reversal coverage")
    for trial in trials:
        path = trial["path"]
        # The symmetric difference is precisely the undirected path.
        flipped = set(pairs)
        for x, y in zip(path, path[1:]):
            flipped.symmetric_difference_update({(min(x, y), max(x, y))})
        require(trial["pairs"] == [list(pair) for pair in sorted(flipped)], "wrong flip")
        check_cycle(k, flipped, trial["cycle"])


def square():
    k = Complex([(0, 1), (1, 2), (2, 3), (0, 3)])
    pairs = k.pairs([((i,), sorted((i, (i+1) % 4))) for i in range(4)])
    return k, pairs


def generate():
    data = {}
    models = examples()
    for name, (facets, matching) in models.items():
        k = Complex(facets)
        pairs = k.pairs(matching)
        record = data[name] = field(k, pairs)
        if name in OBSTRUCTIONS:
            data[name + "_reversals"] = blocked(k, pairs, record)
    k = Complex(models["ball"][0])
    pairs = k.pairs(models["ball"][1])
    data["cancellations"] = []
    for beta, alpha in FLIPS:
        pairs, path = k.cancel(pairs, k.index[beta], k.index[alpha])
        data["cancellations"].append(dict(path=path, after=field(k, pairs)))

    k, pairs = square()
    mate = k.partners(pairs)
    data["cyclic"] = dict(cells=[list(s) for s in k.cells], pairs=[list(p) for p in pairs],
                          cycle=k.classify(mate)[1], betti=k.homology(k.d)["betti"],
                          counts=k.counts(i for i in k.ids if mate[i] == -1))
    data["binary32"] = rounding.witness()
    return data


def check_cancellations(k, before, changes):
    require(len(changes) == len(FLIPS), "missing cancellation")
    for (beta, alpha), step in zip(FLIPS, changes):
        b, a = k.index[beta], k.index[alpha]
        candidates = [p for p, _ in before["paths"] if (p[0], p[-1]) == (b, a)]
        require(candidates == [step["path"]], "cancellation is not unique")
        after = step["after"]
        pairs = check_field(k, after)
        difference = {tuple(pair) for pair in before["pairs"]} ^ set(pairs)
        path = step["path"]
        require(difference == {(min(x, y), max(x, y)) for x, y in zip(path, path[1:])},
                "changed other pairs")
        expected = set(before["critical"]) - {a, b}
        require(set(after["critical"]) == expected, "wrong cells removed")
        before = after
    require(before["counts"] == [1, 0, 0], "incomplete disc reduction")


def check_cyclic(record):
    k, pairs = square()
    require(record["cells"] == [list(s) for s in k.cells]
            and record["pairs"] == [list(p) for p in pairs], "square data")
    check_cycle(k, pairs, record["cycle"])
    mate = k.partners(pairs)
    counts = k.counts(i for i in k.ids if mate[i] == -1)
    require(k.homology(k.d)["betti"] == record["betti"] == [1, 1]
            and counts == record["counts"] == [0, 0], "missing cyclic obstruction")


def check_types(value):
    """Booleans would otherwise compare equal to the integers 0 and 1."""
    if type(value) is dict:
        for key, child in value.items():
            require(type(key) is str, "non-string key")
            check_types(child)
    elif type(value) is list:
        for child in value:
            check_types(child)
    else:
        require(type(value) in (int, str), "invalid certificate scalar")


def verify(data):
    check_types(data)
    models = examples()
    require(set(models) == MODELS.keys(), "unexpected spaces")
    for name, (facets, matching) in models.items():
        k = Complex(facets)
        record = data[name]
        pairs = check_field(k, record)
        require(pairs == k.pairs(matching), "different field")
        require((k.f, record["rational"]["betti"], record["counts"]) == MODELS[name],
                "unexpected triangulation or invariants")
        if name in OBSTRUCTIONS:
            check_blocked(k, pairs, record, data[name + "_reversals"], OBSTRUCTIONS[name])
        if name == "projective":
            require(record["mod_two"]["betti"] == [1, 1, 1]
                    and [v for _, _, v in record["reduced"]] == [-2], "missing torsion")
        if name == "ball":
            check_cancellations(k, record, data["cancellations"])
    check_cyclic(data["cyclic"])
    rounding.verify(data["binary32"])
