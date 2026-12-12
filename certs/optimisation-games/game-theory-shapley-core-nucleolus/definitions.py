"""Independent catalog and payoff checks. Player numbers start at 1."""

import json
from fractions import Fraction as Q
from itertools import combinations


def _catalog():
    # Upper triangle in sevenths, starting with the edges from source 0.
    triangle = ((19, 22, 2, 5, 8, 11), (9, 13, 17, 21, 2), (7, 12, 17, 22),
                (13, 19, 2), (4, 11), (3,))
    cases = {}
    for n in (3, 4, 5, 6):
        for family in ("majority", "apex", "convex", "signed", "nonmonotone", "unit-demand"):
            cases[f"{family}-{n}"] = n, family, {}
        for t in range(1, 2 ** n):
            cases[f"unanimity-{n}-{t}"] = n, "unanimity", {"target": t}
        for k in range(1, 1 + n // 2):
            cases[f"glove-{n}-{k}"] = n, "glove", {"left": k}
        cases[f"weighted-{n}"] = n, "weighted", {
            "weights": [n - i for i in range(n)], "quota": n * (n + 1) // 4 + 1,
        }
        cases[f"airport-{n}"] = n, "airport", {"thirds": [3, 5, 5, 8, 13, 17][:n]}
        cases[f"tree-{n}"] = n, "tree", {
            "sevenths": [[i, j, triangle[i][j - i - 1]]
                         for i, j in combinations(range(n + 1), 2)]
        }
    for n, estate in ((3, 100), (3, 200), (3, 300), (4, 160)):
        claims = [100, 200, 300] if n == 3 else [40, 70, 100, 120]
        cases[f"bankruptcy-{n}-{estate}"] = n, "bankruptcy", {"claims": claims, "estate": estate}
    return cases


_CASES = _catalog()


def names():
    return set(_CASES)


def _kruskal(group, edges):
    components = {i: {i} for i in group | {0}}
    cost = 0
    for w, i, j in sorted((w, i, j) for i, j, w in edges):
        if i in components and j in components and components[i] != components[j]:
            cost += w
            merged = components[i] | components[j]
            for node in merged:
                components[node] = merged
    if components[0] != group | {0}:
        raise ValueError("disconnected tree instance")
    return Q(-cost, 7)


def _worth(family, p, players, group):
    outside = players - group
    size = len(group)
    if family == "unanimity":
        return all(2 ** (i - 1) & p["target"] == 0 for i in outside)
    if family == "majority":
        return size > len(outside)
    if family == "weighted":
        return sum(w if i in group else -w for i, w in enumerate(p["weights"], 1)) > 0
    if family == "apex":
        return outside <= {1} or (1 in group and size >= 2)
    if family == "glove":
        left = sum(i <= p["left"] for i in group)
        return min(left, size - left)
    if family == "airport":
        used = {unit for i in group for unit in range(p["thirds"][i - 1])}
        return Q(-len(used), 3)
    if family == "tree":
        return _kruskal(group, p["sevenths"])
    if family == "convex":
        base = sum(i if i % 2 else -i for i in group)
        pairs = sum(i * (j + 1) for i in group for j in group if i < j)
        bonus = sum(2 * k - 5 for k in range(3, size + 1))
        return Q(35 * base + 21 * pairs + 15 * bonus, 105)
    if family == "signed":
        return sum(1 for _ in combinations(group, 2)) - Q({1, 2, 3} <= group, 3)
    if family == "nonmonotone":
        return len(group - {2}) - int({1, 2} <= group)
    if family == "unit-demand":
        return bool(group)
    if family == "bankruptcy":
        losses = sum(p["claims"]) - p["estate"]
        return max(sum(p["claims"][i - 1] for i in group) - losses, 0)
    raise ValueError("unknown game family")


def check(row, v):
    if type(row) is not dict or type(row.get("name")) is not str or row["name"] not in _CASES:
        raise ValueError("unknown game name")
    n, family, params = _CASES[row["name"]]
    # JSON comparison distinguishes booleans and integer parameters.
    if (row.get("family") != family or len(v) != 2 ** n
            or json.dumps(row.get("params"), sort_keys=True) != json.dumps(params, sort_keys=True)):
        raise ValueError("game metadata mismatch")
    players = set(range(1, n + 1))
    for s, value in enumerate(v):
        group = {i for i in players if s & (1 << (i - 1))}
        if value != _worth(family, params, players, group):
            raise ValueError(f"wrong {family} worth at mask {s}")
