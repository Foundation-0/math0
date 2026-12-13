"""Check finite orders and lattices directly from definitions, without the producer."""

import json
from collections import Counter
from copy import deepcopy
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path


class Rejected(ValueError):
    """An invalid certificate, distinct from a checker bug."""


def need(ok, reason):
    if not ok:
        raise Rejected(reason)


def indices(xs, n, reason):
    need(type(xs) is list and all(type(i) is int and 0 <= i < n for i in xs), reason)


def members(mask, n):
    need(type(mask) is int and 0 <= mask < 1 << n, "mask range")
    return {i for i in range(n) if mask >> i & 1}


def subset(x, y):
    return x & ~y == 0


def pointwise(x, y):
    return all(a <= b for a, b in zip(x, y))


def paths(successors):
    """Small specified digraphs, with their reflexive transitive closures."""
    up = [{i, *row} for i, row in enumerate(successors)]
    for middle in range(len(up)):
        for row in up:
            if middle in row:
                row.update(up[middle])
    return up


def models():
    """Determine the underlying sets and orders independently of stored witnesses."""
    result = {}

    def add(name, labels, le, is_lattice=True):
        points = list(labels)
        up = [{i for i, y in enumerate(points) if le(x, y)} for x in points]
        result[name] = (points, up, is_lattice)

    for n in range(2, 7):
        add(f"B{n}", range(1 << n), subset)
    for d in (12, 24, 30, 36, 60):
        add(f"D{d}", (x for x in range(1, d + 1) if d % x == 0),
            lambda x, y: y % x == 0)

    for shape in ((1, 1), (1, 7), (6, 1), (2, 2), (2, 5), (3, 4), (4, 4),
                  (5, 7), (2, 2, 3), (2, 3, 4), (3, 3, 3)):
        name = ("Grid" if len(shape) == 2 else "Product") + "x".join(map(str, shape))
        add(name, map(list, product(*map(range, shape))), pointwise)

    def young(name, low, high):
        shapes = (list(reversed(x)) for x in
                  combinations_with_replacement(range(high[0] + 1), len(low)))
        add(name, sorted(x for x in shapes if pointwise(low, x) and pointwise(x, high)),
            pointwise)

    for m, n in ((2, 3), (3, 3), (3, 4)):
        young(f"Young{m}x{n}", [0] * m, [n] * m)
    young("YoungSkew1", [2, 1, 0], [4, 3, 2])
    young("YoungSkew2", [1, 1, 0, 0], [3, 3, 2, 1])

    for n, size in ((2, 4), (3, 18)):
        # Close just the projections under pointwise conjunction and disjunction.
        terms = {sum((i >> j & 1) << i for i in range(1 << n)) for j in range(n)}
        while True:
            more = {v for x, y in combinations(terms, 2) for v in (x & y, x | y)}
            if more <= terms:
                break
            terms.update(more)
        need(len(terms) == size, "free lattice size")
        add(f"FD{n}", sorted(terms), subset)

    def refines(x, y):
        return all(x[i] != x[j] or y[i] == y[j] for i, j in combinations(range(4), 2))

    partitions = [[0]]
    for _ in range(3):
        partitions = [p + [x] for p in partitions for x in range(max(p) + 2)]
    add("Pi4", partitions, refines)
    # Generate all spans over the binary field by adjoining one vector at a time.
    spaces = {1}
    for vector in range(1, 8):
        spaces.update({s | sum(1 << (v ^ vector) for v in members(s, 8)) for s in spaces})
    need((len(partitions), len(spaces)) == (15, 16), "obstruction sizes")
    add("F2^3", sorted(spaces), subset)

    for name in ("M3", "N5"):
        add(name, list("0abc1"), lambda x, y: x == y or x == "0" or y == "1"
            or (name == "N5" and x == "a" and y == "c"))
    for n in (3, 4, 5, 6, 8, 12):
        add(f"Crown{n}", range(2 * n),
            lambda i, j: i == j or i < n <= j and (j - i) % n in (0, 1), False)
        add(f"Standard{n}", range(2 * n),
            lambda i, j: i == j or i < n <= j and j != n + i, False)
    for n in (4, 5, 6, 7, 9, 12, 17, 32, 63):
        add(f"Fence{n}", range(n),
            lambda i, j: i == j or i % 2 == 0 and abs(i - j) == 1, False)
    for a, b in ((2, 5), (3, 4), (4, 4), (5, 3), (8, 8)):
        add(f"Layers{a}x{b}", range(a * b), lambda i, j: i == j or i // a < j // a, False)

    graphs = {
        "SeriesParallel1": [[1], [5, 6], [3], [4], [5, 6], [], [7], []],
        "SeriesParallel2": [[2], [2], [3, 4], [], [], [6, 7], [9], [8], [9], []],
        "Irregular1": [[3, 4], [4, 5], [3, 6], [7], [7, 8], [8], [9], [9, 10],
                       [10], [], []],
        "Irregular2": [[2], [3, 4], [4, 5], [6], [6, 7], [9], [8], [10, 11], [11],
                       [12], [12], [], []],
    }
    for name, graph in graphs.items():
        result[name] = (list(range(len(graph))), paths(graph), False)
    return result


def relation(row, n):
    need(type(row["up"]) is list and len(row["up"]) == n, "relation length")
    up = [members(mask, n) for mask in row["up"]]
    down = [{j for j in range(n) if i in up[j]} for i in range(n)]
    for i in range(n):
        need(i in up[i], "reflexivity")
        need(up[i] & down[i] == {i}, "antisymmetry")
        need(all(up[j] <= up[i] for j in up[i]), "transitivity")

    need(type(row["covers"]) is list and len(row["covers"]) == n, "cover length")
    covers = [members(mask, n) for mask in row["covers"]]
    for i, outgoing in enumerate(covers):
        expected = {j for j in up[i] - {i} if up[i] & down[j] == {i, j}}
        need(outgoing == expected, "cover reduction")
        # Traverse the supplied diagram, without consulting the full relation.
        reached, todo = {i}, [i]
        while todo:
            for j in covers[todo.pop()] - reached:
                reached.add(j)
                todo.append(j)
        need(reached == up[i], "cover closure")
    return up, down, covers


def duality(row, up, down):
    n = len(up)

    def check(block, chain):
        indices(block, n, "witness index")
        need(block and len(set(block)) == len(block), "empty or repeated witness")
        for x, y in combinations(block, 2):
            if chain:
                need(y in up[x], "chain order")
            else:
                need(y not in up[x] and x not in up[y], "antichain comparability")

    for key, single, partition, is_chain in (
            ("width", "antichain", "chains", False), ("height", "chain", "levels", True)):
        witness, blocks = row[single], row[partition]
        check(witness, is_chain)
        need(type(blocks) is list, "partition type")
        for block in blocks:
            check(block, not is_chain)
        need(sorted(x for block in blocks for x in block) == list(range(n)), "partition")
        need(type(row[key]) is int and row[key] == len(witness) == len(blocks), key + " gap")

    # The longest chain ending at x extends a longest chain at a strict predecessor.
    rank = {x: i for i, level in enumerate(row["levels"]) for x in level}
    for x in range(n):
        need(rank[x] == 1 + max((rank[p] for p in down[x] - {x}), default=-1), "rank")
    w, h = row["width"], row["height"]
    need(w * h >= n, "size bound")
    name = row["name"]
    if name.startswith("Grid"):
        a, b = map(int, name[4:].split("x"))
        need((w, h, w * h - n) == (min(a, b), a + b - 1, min(a, b) * (min(a, b) - 1)),
             "grid dimensions")
    if name.startswith("Layers"):
        need((w, h) == tuple(map(int, name[6:].split("x"))) and w * h == n, "layers")
    if name.startswith("B"):
        k = int(name[1:])
        need(w == comb(k, k // 2) and h == k + 1, "Boolean dimensions")


def check_embedding(embedding, name, meet, join):
    need(type(embedding) is dict and set(embedding) == {"type", "points"}, "embedding")
    kind, points = embedding["type"], embedding["points"]
    need(kind in ("M3", "N5") and (name not in ("M3", "N5") or kind == name),
         "embedding type")
    indices(points, len(meet), "embedding index")
    need(len(points) == len(set(points)) == 5, "embedding cardinality")
    zero, a, b, c, one = points
    # Evaluate both ambient operations, including on incomparable middle elements.
    for x, y in product(points, repeat=2):
        if x == y or x == zero or y == one:
            bounds = x, y
        elif y == zero or x == one:
            bounds = y, x
        elif kind == "N5" and {x, y} == {a, c}:
            bounds = a, c
        else:
            bounds = zero, one
        need((meet[x][y], join[x][y]) == bounds, "sublattice")
    if kind == "M3":
        need((meet[a][join[b][c]], join[meet[a][b]][meet[a][c]]) == (a, zero),
             "diamond witness")
    else:
        need((join[a][meet[b][c]], meet[join[a][b]][c]) == (a, c), "pentagon witness")


def check_lattice(name, lat, up, down, covers, totals):
    keys = "meet join irr ideals phi distributive modular embedding".split()
    need(type(lat) is dict and set(lat) == set(keys), "lattice schema")
    points = range(len(up))
    n = len(points)
    meet, join = lat["meet"], lat["join"]
    for table in (meet, join):
        need(type(table) is list and len(table) == n, "operation rows")
        for line in table:
            indices(line, n, "operation index")
            need(len(line) == n, "operation columns")
    for x, y in product(points, repeat=2):
        lower, upper = down[x] & down[y], up[x] & up[y]
        m, j = meet[x][y], join[x][y]
        need(m in lower and lower <= down[m], "greatest lower bound")
        need(j in upper and upper <= up[j], "least upper bound")

    irr = [x for x in points if sum(x in row for row in covers) == 1]
    indices(lat["irr"], n, "irreducible index")
    need(irr == lat["irr"], "join irreducibles")
    r = len(irr)
    # Try every subset, independently of both the stored ideal list and Phi.
    ideals = []
    for value in range(1 << r):
        chosen = {irr[k] for k in members(value, r)}
        if all(down[x].intersection(irr) <= chosen for x in chosen):
            ideals.append(value)
    indices(lat["ideals"], 1 << r, "ideal mask")
    need(ideals == lat["ideals"], "ideal enumeration")
    phi = lat["phi"]
    indices(phi, 1 << r, "image mask")
    need(len(phi) == n, "image size")
    for x in points:
        need({irr[k] for k in members(phi[x], r)} == down[x].intersection(irr), "image")
    need(len(set(phi)) == n and set(phi) <= set(ideals), "ideal injection")

    join_fail = 0
    for x, y in product(points, repeat=2):
        need((y in up[x]) == subset(phi[x], phi[y]), "order reflection")
        need(phi[meet[x][y]] == phi[x] & phi[y], "intersection")
        join_fail += phi[join[x][y]] != phi[x] | phi[y]

    dist_fail = mod_fail = 0
    for x, y, z in product(points, repeat=3):
        dist_fail += meet[x][join[y][z]] != join[meet[x][y]][meet[x][z]]
        mod_fail += z in up[x] and join[x][meet[y][z]] != meet[join[x][y]][z]

    expected_dist = name not in ("M3", "N5", "Pi4", "F2^3")
    expected_mod = name not in ("N5", "Pi4")
    need(lat["distributive"] is expected_dist and (dist_fail == 0) == expected_dist,
         "distributivity")
    need(lat["modular"] is expected_mod and (mod_fail == 0) == expected_mod, "modularity")
    need((join_fail == 0) == (len(ideals) == n) == expected_dist, "representation")
    if expected_dist:
        need(lat["embedding"] is None, "unexpected obstruction")
        totals.update(distributive=1, pairs=n**2, triples=n**3)
    else:
        check_embedding(lat["embedding"], name, meet, join)
        # Independently pin the signatures reported in the obstruction table.
        expected = {"M3": (3, 8, 6, 0, 6), "N5": (3, 6, 2, 1, 2),
                    "Pi4": (6, 64, 522, 12, 114), "F2^3": (7, 128, 588, 0, 140)}
        need((r, len(ideals), dist_fail, mod_fail, join_fail) == expected[name],
             "obstruction signature")
        totals.update(obstructions=1, obstruction_triples=n**3,
                      obstruction_dist_fail=dist_fail, obstruction_mod_fail=mod_fail,
                      obstruction_join_fail=join_fail)
    totals.update(ideals=len(ideals), ideal_candidates=1 << r, lattice_pairs=n**2)


def verify(row, spec, totals):
    keys = "name labels up covers width height antichain chains chain levels lattice".split()
    need(type(row) is dict and set(row) == set(keys), "schema")
    name = row["name"]
    need(type(name) is str and name in spec, "unknown order")
    labels, expected, is_lattice = spec[name]
    # A JSON boolean or floating-point value must never stand in for an integer.
    need(json.dumps(row["labels"]) == json.dumps(labels), "labels")
    n = len(labels)
    up, down, covers = relation(row, n)
    need(up == expected, "named order")
    duality(row, up, down)
    if is_lattice:
        check_lattice(name, row["lattice"], up, down, covers, totals)
    else:
        need(row["lattice"] is None, "unexpected lattice")
    totals.update(orders=1, points=n, covers=sum(map(len, covers)),
                  comparisons=sum(map(len, up)), tight=(row["width"] * row["height"] == n))


def check_mutations(rows, spec):
    # In-memory faults bypass the byte hashes. Each must trip its intended predicate.
    cases = [
        ("B2", "name", "B0", "unknown order"),
        ("B2", "labels.0", False, "labels"),
        ("B2", "up.0", 16, "mask range"),
        ("B2", "up.0", 14, "reflexivity"),
        ("B2", "up.1", 11, "antisymmetry"),
        ("B2", "up.0", 7, "transitivity"),
        ("B2", "covers.0", 2, "cover reduction"),
        ("B2", "covers.0", 14, "cover reduction"),
        ("B2", "antichain", [1, 1], "empty or repeated witness"),
        ("B2", "antichain", [0, 3], "antichain comparability"),
        ("B2", "chains", [[0, 1, 3], [1]], "partition"),
        ("B2", "chains", [[0, 1, 2], [3]], "chain order"),
        ("B2", "width", 1, "width gap"),
        ("B2", "chain", [0, 1, 2], "chain order"),
        ("B2", "chain", [0, 4], "witness index"),
        ("B2", "levels", [[0], [1, 3], [2]], "antichain comparability"),
        ("B2", "levels", [[0], [1], [3]], "partition"),
        ("B2", "height", 4, "height gap"),
        ("B2", "levels", [[3], [1, 2], [0]], "rank"),
        ("B2", "lattice", None, "lattice schema"),
        ("B2", "lattice.join.1.2", 2, "least upper bound"),
        ("B2", "lattice.meet.2.3", 0, "greatest lower bound"),
        ("B2", "lattice.meet.0.0", -1, "operation index"),
        ("B2", "lattice.irr", [0, 1], "join irreducibles"),
        ("B2", "lattice.ideals", [0, 1, 2], "ideal enumeration"),
        ("D12", "lattice.ideals.1", 4, "ideal enumeration"),
        ("B2", "lattice.phi.2", 1, "image"),
        ("B2", "lattice.phi.2", 4, "image mask"),
        ("M3", "lattice.distributive", True, "distributivity"),
        ("M3", "lattice.modular", False, "modularity"),
        ("N5", "lattice.modular", True, "modularity"),
        ("N5", "lattice.embedding.type", "M3", "embedding type"),
        ("N5", "lattice.embedding.points", [0, 3, 2, 1, 4], "sublattice"),
        ("Pi4", "lattice.embedding", None, "embedding"),
        ("F2^3", "lattice.embedding.points", [0, 1, 2, 3, 15], "sublattice"),
        ("B6", "up.63", 0, "reflexivity"),
        ("Layers8x8", "width", 7, "width gap"),
    ]
    for name, path, replacement, reason in cases:
        target = row = deepcopy(rows[name])
        *parents, key = path.split(".")
        for part in parents:
            target = target[int(part) if part.isdigit() else part]
        target[int(key) if key.isdigit() else key] = replacement
        try:
            verify(row, spec, Counter())
        except Rejected as exc:
            need(str(exc) == reason, f"wrong rejection for {name} {path} ({exc})")
        else:
            raise Rejected(f"accepted mutation in {name} {path}")
    return len(cases)


def main():
    spec, rows, totals = models(), {}, Counter()
    source = Path(__file__).with_name("data") / "orders.jsonl"
    for number, line in enumerate(source.read_bytes().splitlines(keepends=True), 1):
        row = json.loads(line)
        canonical = json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
        need(line == (canonical + "\n").encode(), f"noncanonical line {number}")
        try:
            verify(row, spec, totals)
            need(row["name"] not in rows, "duplicate case")
        except Rejected as exc:
            raise Rejected(f"line {number} ({exc})") from exc
        rows[row["name"]] = row
    need(rows.keys() == spec.keys(), "case coverage")
    totals["rejected_mutations"] = check_mutations(rows, spec)
    print("orders PASS", " ".join(f"{k}={v}" for k, v in sorted(totals.items())))
    print("axiom_errors=0 cover_differences=0 width_gap=0 height_gap=0 "
          "distributive_lattice_errors=0")


if __name__ == "__main__":
    main()
