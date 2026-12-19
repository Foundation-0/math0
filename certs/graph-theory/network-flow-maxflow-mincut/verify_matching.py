"""Check matching witnesses directly, without an augmenting-path solver."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


# Left order, right order, edge count, matching number.
NAMED = {
    "empty-8": (8, 8, 0, 0),
    "complete-6": (6, 6, 36, 6),
    "cycle-8": (8, 8, 16, 8),
    "chain-12": (12, 12, 23, 12),
    "hall-core": (6, 6, 16, 4),
    "two-deficits": (9, 9, 25, 6),
    "wide": (4, 9, 9, 4),
    "tall": (9, 4, 9, 4),
    "double-star": (13, 13, 25, 2),
    "offset-60": (60, 60, 60, 60),
    "block-60": (60, 60, 80, 41),
    "dense-32": (32, 32, 992, 32),
}
GENERAL = {"C3": 3, "C5": 5, "C7": 7, "Petersen": 10}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def distinct_object(entries):
    obj = dict(entries)
    require(len(obj) == len(entries), "duplicate JSON key")
    return obj


def vertices(seq, order):
    require(type(seq) is list and all(type(v) is int and 0 <= v < order for v in seq),
            "invalid vertex list")
    require(len(seq) == len(set(seq)), "repeated vertex")
    return set(seq)


def pairs(seq, a, b):
    require(type(seq) is list, "expected edge list")
    for e in seq:
        require(type(e) is list and len(e) == 2 and all(type(i) is int for i in e)
                and 0 <= e[0] < a and 0 <= e[1] < b, "invalid edge")
    result = set(map(tuple, seq))
    require(len(result) == len(seq), "repeated edge")
    return result


def bipartite(row):
    require(set(row) == {"kind", "name", "nl", "nr", "edges", "matching",
                         "cover_left", "cover_right", "hall", "neighbors", "deficit"},
            "bipartite schema")
    a, b = row["nl"], row["nr"]
    require(all(type(n) is int and 1 <= n <= 60 for n in (a, b)), "invalid orders")
    graph = pairs(row["edges"], a, b)
    matching = pairs(row["matching"], a, b)
    m = len(matching)
    require(matching <= graph, "absent matched edge")
    for side in (0, 1):
        require(len({e[side] for e in matching}) == m, "matched endpoint reused")
    left = vertices(row["cover_left"], a)
    right = vertices(row["cover_right"], b)
    require(all(u in left or v in right for u, v in graph), "uncovered edge")
    require(len(left) + len(right) == m, "matching-cover gap")

    # Every matching leaves at least |S|-|N(S)| left vertices free.
    # Equality for the submitted S proves that its deficit is maximal.
    s = vertices(row["hall"], a)
    neighbors = vertices(row["neighbors"], b)
    require(neighbors == {v for u, v in graph if u in s}, "wrong neighborhood")
    d = row["deficit"]
    require(type(d) is int and d == len(s) - len(neighbors) == a - m, "wrong deficit")
    if a <= 13:
        maximum = max(mask.bit_count() - len({v for u, v in graph if mask >> u & 1})
                      for mask in range(1 << a))
        require(maximum == d, "subset enumeration disagrees")

    if max(a, b) <= 3:
        mask = sum(1 << (u * b + v) for u, v in graph)
        require(row["name"] == f"{a}x{b}-{mask}", "incorrect graph index")
    else:
        require(NAMED.get(row["name"]) == (a, b, len(graph), m), "unexpected case")


def rational(q):
    require(type(q) is list and len(q) == 2 and all(type(x) is int for x in q)
            and q[1] > 0, "invalid rational")
    return Fraction(*q)


def incidence_minor(row, graph):
    cycle = row["odd_cycle"]
    vertices(cycle, row["n"])
    n = len(cycle)
    require(n >= 3 and n % 2 == 1, "cycle parity")
    columns = [tuple(sorted((v, cycle[(i + 1) % n]))) for i, v in enumerate(cycle)]
    require(set(columns) <= graph, "missing cycle edge")
    # Order edges by their starting vertex. Each column has two unit entries.
    matrix = [[Fraction(int(v in edge)) for edge in columns] for v in cycle]
    det = Fraction(1)
    for i in range(n):
        pivot = matrix[i][i]
        require(pivot != 0, "singular cycle minor")
        det *= pivot
        for j in range(i + 1, n):
            factor = matrix[j][i] / pivot
            for k in range(i, n):
                matrix[j][k] -= factor * matrix[i][k]
    require(type(row["minor_det"]) is int and abs(det) == 2 and det == row["minor_det"],
            "wrong incidence determinant")


def general(row):
    require(set(row) == {"kind", "name", "n", "edges", "matching", "cover",
                         "fractional_matching", "fractional_cover", "optimum",
                         "odd_cycle", "minor_det"}, "general schema")
    n = row["n"]
    require(type(n) is int and GENERAL.get(row["name"]) == n, "wrong graph order")
    graph = pairs(row["edges"], n, n)
    if n == 10:
        expected = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
                    (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
                    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)}
    else:
        expected = {(v, v + 1) for v in range(n - 1)} | {(0, n - 1)}
    require(graph == expected, "wrong obstruction graph")
    incidence_minor(row, graph)

    matching = pairs(row["matching"], n, n)
    require(matching <= graph, "absent matched edge")
    require(len({v for e in matching for v in e}) == 2 * len(matching), "reused vertex")
    require(len(matching) == n // 2, "matching misses counting bound")
    cover = vertices(row["cover"], n)
    require(all(cover.intersection(e) for e in graph), "uncovered edge")
    # Every smaller cover could be enlarged to size |K|-1.
    for candidate in combinations(range(n), len(cover) - 1):
        require(any(u not in candidate and v not in candidate for u, v in graph),
                "smaller cover exists")

    xs, ys = row["fractional_matching"], row["fractional_cover"]
    require(type(xs) is list and len(xs) == len(graph)
            and type(ys) is list and len(ys) == n, "LP dimensions")
    weights = list(map(rational, xs))
    prices = list(map(rational, ys))
    require(min(weights + prices) >= 0, "negative LP variable")
    loads = [Fraction(0)] * n
    for (u, v), weight in zip(row["edges"], weights):
        loads[u] += weight
        loads[v] += weight
        require(prices[u] + prices[v] >= 1, "infeasible fractional cover")
    require(max(loads) <= 1, "infeasible fractional matching")
    optimum = rational(row["optimum"])
    require(sum(weights) == sum(prices) == optimum == Fraction(n, 2), "LP gap")
    require(len(matching) <= optimum < len(cover), "missing integral gap")
    require((len(matching) < optimum) == (n % 2 == 1), "wrong fractional gap")


def verify(row):
    require(type(row) is dict and type(row.get("name")) is str, "missing name")
    if row.get("kind") == "bipartite":
        bipartite(row)
    else:
        require(row.get("kind") == "general", "unknown graph class")
        general(row)


def corruptions(rows):
    for row in rows.values():
        if row["kind"] == "bipartite":
            yield row, {"deficit": row["deficit"] + 1}, "wrong deficit"
        else:
            yield row, {"minor_det": 1}, "wrong incidence determinant"
            yield row, {"optimum": [row["n"] + 1, 2]}, "LP gap"
            packed = [[1, 1]] + row["fractional_matching"][1:]
            priced = [[0, 1]] + row["fractional_cover"][1:]
            yield row, {"fractional_matching": packed}, "infeasible fractional matching"
            yield row, {"fractional_cover": priced}, "infeasible fractional cover"

    full = rows["complete-6"]
    yield full, {"edges": full["edges"] + [[0, 0]]}, "repeated edge"
    yield full, {"edges": [[-1, 0]]}, "invalid edge"
    yield full, {"edges": [[0, 6]]}, "invalid edge"
    tail = [[i, i] for i in range(2, 6)]
    yield full, {"matching": [[0, 0], [0, 1]] + tail}, "matched endpoint reused"
    yield full, {"matching": [[0, 0], [1, 0]] + tail}, "matched endpoint reused"
    yield full, {"matching": full["matching"][1:]}, "matching-cover gap"
    yield full, {"cover_left": [0, 0, 2, 3, 4, 5]}, "repeated vertex"
    yield full, {"cover_left": [0, 1, 2, 3, 4], "cover_right": [0]}, "uncovered edge"
    yield full, {"cover_right": [1]}, "matching-cover gap"
    yield full, {"deficit": False}, "wrong deficit"
    yield full, {"nl": 6.0}, "invalid orders"
    yield full, {"cover_left": [False, 1, 2, 3, 4, 5]}, "invalid vertex list"
    yield rows["offset-60"], {"matching": [[i, i] for i in range(60)]}, "absent matched edge"
    core = rows["hall-core"]
    yield core, {"hall": [0, 1, 2]}, "wrong deficit"
    yield core, {"hall": [0, 1, 2], "deficit": 1}, "wrong deficit"
    yield core, {"neighbors": [0, 2]}, "wrong neighborhood"
    yield core, {"hall": [0, 0, 2, 3]}, "repeated vertex"
    yield core, {"cover_right": [0, 2]}, "uncovered edge"
    block = rows["block-60"]
    yield block, {"hall": [u for u in block["hall"] if u != 59]}, "wrong deficit"

    odd = rows["C5"]
    yield odd, {"cover": [0, 1, 2, 3]}, "smaller cover exists"
    yield odd, {"cover": [0, 1, 2]}, "uncovered edge"
    yield odd, {"matching": [[0, 1], [1, 2]]}, "reused vertex"
    yield odd, {"matching": [[0, 1]]}, "matching misses counting bound"
    yield odd, {"matching": [[0, 1], [2, 4]]}, "absent matched edge"
    yield odd, {"odd_cycle": [0, 1, 2, 3]}, "cycle parity"
    yield odd, {"odd_cycle": [0, 2, 1, 3, 4]}, "missing cycle edge"
    yield odd, {"fractional_matching": [[-1, 2]] * 5}, "negative LP variable"
    yield odd, {"fractional_cover": [[1, 2]] * 4}, "LP dimensions"
    yield odd, {"optimum": [5, 0]}, "invalid rational"
    yield odd, {"optimum": [5.0, 2]}, "invalid rational"
    yield rows["Petersen"], {"cover": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]}, "smaller cover exists"


def main(path):
    rows = {}
    balanced = perfect = 0
    with path.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line, object_pairs_hook=distinct_object)
            verify(row)
            require(row["name"] not in rows, "repeated case")
            rows[row["name"]] = row
            if row["kind"] == "bipartite" and row["nl"] == row["nr"]:
                balanced += 1
                perfect += int(row["deficit"] == 0)

    expected = {f"{a}x{b}-{i}" for a in range(1, 4) for b in range(1, 4)
                for i in range(2 ** (a * b))}
    require(rows.keys() == expected | NAMED.keys() | GENERAL.keys(), "missing case")
    killed = 0
    for row, edits, reason in corruptions(rows):
        try:
            verify(row | edits)
        except ValueError as error:
            if str(error) != reason:
                raise
            killed += 1
        else:
            raise ValueError(f"accepted mutation in {row['name']} {list(edits)}")
    print(f"Matching: bipartite={len(rows) - len(GENERAL)} exhaustive={len(expected)} "
          f"balanced={balanced} perfect={perfect} Hall_violators={balanced - perfect} "
          f"general={len(GENERAL)} mutations={killed} PASS")


if __name__ == "__main__":
    main(Path(__file__).resolve().parent / "data" / "matching.jsonl")
