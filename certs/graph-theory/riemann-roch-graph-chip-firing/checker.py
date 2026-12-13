"""Check certificates from edge occurrences, independently of the search."""

from itertools import product
from math import comb

import rounding


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact_fields(obj):
    """Reject booleans and nulls even where equality could hide a substitution."""
    if type(obj) is dict:
        for value in obj.values():
            exact_fields(value)
    elif type(obj) is list:
        for value in obj:
            exact_fields(value)
    else:
        require(type(obj) in (int, str), "invalid certificate scalar")


def vector(graph, values):
    require(type(values) is list and len(values) == graph.n and
            all(type(x) is int for x in values), "expected an integer vector")


def graph_data(graph, row):
    require((row["name"], row["n"], row["edges"]) ==
            (graph.name, graph.n, list(map(list, graph.edges))), "changed graph")
    matrix = [[0]*graph.n for _ in graph.vertices]
    for u, v in graph.edges:
        matrix[u][u] += 1
        matrix[v][v] += 1
        matrix[u][v] -= 1
        matrix[v][u] -= 1
    require(matrix == row["laplacian"] and all(sum(r) == 0 for r in matrix),
            "incorrect Laplacian")
    g = len(graph.edges) + 1 - graph.n
    require(row["genus"] == g, "incorrect genus")
    require(row["canonical"] == [matrix[i][i] - 2 for i in graph.vertices]
            and sum(row["canonical"]) == 2*g-2, "canonical divisor")


def fire(graph, d, f):
    vector(graph, d)
    vector(graph, f)
    result = d.copy()
    for u, v in graph.edges:
        transfer = f[u] - f[v]
        result[u] -= transfer
        result[v] += transfer
    require(sum(result) == sum(d), "degree changed")
    return result


def waves(graph, q, d):
    """Rescan the complete edge list at each simultaneous round."""
    require(type(q) is int and q in graph.vertices, "root")
    require(all(d[i] >= 0 for i in graph.vertices if i != q), "debt off root")
    times = [-1] * graph.n
    times[q] = 0
    for step in range(1, graph.n):
        incident = [0] * graph.n
        for u, v in graph.edges:
            incident[u] += times[v] >= 0
            incident[v] += times[u] >= 0
        changed = False
        for v in graph.vertices:
            if times[v] < 0 and incident[v] > d[v]:
                times[v] = step
                changed = True
        if not changed:
            break
    return times


def reduction(graph, q, d, record):
    result = fire(graph, d, record["script"])
    require(record["script"][q] == 0, "ungrounded script")
    require(result == record["reduced"], "wrong representative")
    expected = waves(graph, q, result)
    require(record["waves"] == expected and -1 not in expected, "incomplete or incorrect burn")
    return result[q] >= 0


def cut_classes(graph):
    """Intersect bit sets of payable cuts to test the definition directly.

    Each bit represents a non-empty subset of vertices other than 0.
    payable[v][x] contains sets where v is outside or can pay with x chips.
    """
    payable = [[0] * d for d in graph.degree]
    for bit, subset in enumerate(range(2, 1 << graph.n, 2)):
        cost = [0] * graph.n
        for u, v in graph.edges:
            a, b = (subset >> u) & 1, (subset >> v) & 1
            if a != b:
                cost[u] += a
                cost[v] += b
        for v in range(1, graph.n):
            for chips in range(cost[v], graph.degree[v]):
                payable[v][chips] |= 1 << bit
    all_sets = (1 << ((1 << (graph.n - 1)) - 1)) - 1
    for tail in product(*(range(d) for d in graph.degree[1:])):
        legal = all_sets
        for i, chips in enumerate(tail, 1):
            legal &= payable[i][chips]
        if not legal:
            yield tail


def determinant(graph):
    """Fraction-free elimination of the grounded matrix."""
    a = [row[1:] for row in graph.L[1:]]
    previous = 1
    for k, row in enumerate(a):
        pivot = row[k]
        require(pivot > 0, "non-positive grounded minor")
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                value, rem = divmod(pivot*a[i][j] - a[i][k]*row[j], previous)
                require(rem == 0, "inexact division")
                a[i][j] = value
        previous = pivot
    return previous


def class_row(graph, row):
    d = row["divisor"]
    vector(graph, d)
    t = waves(graph, 0, d)
    require(-1 not in t and t == row["waves"], "class burn")
    require(sum(d) == graph.g and d[0] >= 0, "degree threshold")
    if d[0] == 0:
        # At degree g-1, equality in every burning inequality is forced.
        losing = [-1, *d[1:]]
        order = sorted(graph.vertices, key=t.__getitem__)
        require(orientation(graph, order) == losing, "failure of sharpness")
        return 1
    return 0


def classes(graph, rows):
    losing = sum(class_row(graph, row) for row in rows)
    tails = [tuple(row["divisor"][1:]) for row in rows]
    require(tails == list(cut_classes(graph)), "cut enumeration mismatch")
    require(len(tails) == determinant(graph), "wrong number of classes")
    require(losing > 0, "missing degree g-1 obstruction")
    return losing


def orientation(graph, order):
    require(sorted(order) == list(graph.vertices), "invalid order")
    d = []
    earlier = set()
    for v in order:
        count = sum((u == v and w in earlier) or (w == v and u in earlier)
                    for u, w in graph.edges)
        d.append((v, count-1))
        earlier.add(v)
    return [x for _, x in sorted(d)]


def obstruction(graph, row):
    d = row["divisor"]
    require(orientation(graph, row["order"]) == d and sum(d) == graph.g-1,
            "orientation divisor")
    require(not reduction(graph, row["order"][0], d, row), "orientation wins")


def remove(graph, d, chips, degree):
    require(len(chips) == degree and sorted(chips) == chips and
            all(type(v) is int and v in graph.vertices for v in chips), "invalid removal")
    residual = d.copy()
    for v in chips:
        residual[v] -= 1
    return residual


def win(graph, q, d, r, chips, f):
    residual = remove(graph, d, chips, r)
    require(min(fire(graph, residual, f)) >= 0, "losing script")
    require(f[q] == 0, "unnormalised winner")


def rank(graph, q, row):
    """Use stars and bars for coverage, without searching for a winning script."""
    d, r = row["divisor"], row["rank"]
    vector(graph, d)
    require(type(r) is int and -1 <= r <= max(-1, sum(d)), "rank out of range")
    require(reduction(graph, q, d, row["reduction"]) == (r >= 0), "root and rank disagree")
    expected = comb(graph.n + r - 1, r) if r >= 0 else 0
    require(len(row["wins"]) == expected, "incomplete lower bound")
    previous = None
    for chips, f in row["wins"]:
        require(previous is None or previous < chips, "repeated or unordered removal")
        win(graph, q, d, r, chips, f)
        previous = chips
    blocker = row["blocker"]
    residue = remove(graph, d, blocker["chips"], r+1)
    require(not reduction(graph, q, residue, blocker), "false blocker")
    if sum(d) >= graph.g:
        require(r >= 0, "threshold violation")
    return r


def pair(graph, row):
    q = row["q"]
    require(type(q) is int and q in graph.vertices, "root")
    a, b = row["left"], row["right"]
    require([x + y for x, y in zip(a["divisor"], b["divisor"])] == graph.K, "dual divisor")
    r, s = rank(graph, q, a), rank(graph, q, b)
    degree = sum(a["divisor"])
    require(r-s == degree + 1 - graph.g, "Riemann–Roch")
    if min(r, s) >= 0:
        require(2*r <= degree and 2*s <= sum(b["divisor"]), "Clifford")
        return 1
    return 0


def cycle(graph, row):
    states = row["states"]
    require(len(states) == 3 and states[0] == states[-1] != states[1], "missing period two")
    for d, next_d in zip(states, states[1:]):
        debtors = [v for v in graph.vertices if d[v] < 0]
        require(len(debtors) == 1, "ambiguous debtor")
        f = [0] * graph.n
        f[debtors[0]] = -1
        require(fire(graph, d, f) == next_d, "greedy step")
    q = row["q"]
    require(sum(states[0]) == 0 and states[0][q] < 0 and
            waves(graph, q, states[0]) == row["waves"] and -1 not in row["waves"],
            "greedy obstruction")


def precision(graph, row):
    record = row["elimination"]
    rounding.verify(record)
    require(reduction(graph, record["q"], record["divisor"], row), "exact recovery")
    require(row["reduced"] == record["target"] and row["script"] == record["script"],
            "Dhar and elimination disagree")
    require(fire(graph, record["divisor"], record["rounded_script"]) == record["residual"],
            "binary32 residual")
