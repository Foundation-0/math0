"""Independent certificate checker and text export for the native differential tests."""

import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TORI = {"K5": 4, "K3,3": 6, "K7": 3}
SOLIDS = {"tetrahedron": (3, 3), "cube": (3, 4), "octahedron": (4, 3),
          "dodecahedron": (3, 5), "icosahedron": (5, 3)}


class Invalid(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Invalid(reason)


def keys(record, fields):
    need(record.keys() == set(fields.split()), f"expected fields {fields}")


def read():
    names = ["colors", "crossings", "fritsch", "maps", "obstructions"]
    files = [f"data/{name}.jsonl" for name in names]
    need(set((ROOT / "data").iterdir()) == {ROOT / f for f in files}, "dataset inventory")
    data, manifest = {}, []
    for name, path in zip(names, files):
        raw = (ROOT / path).read_bytes()
        manifest.append(f"{sha256(raw).hexdigest()}  {path}\n")
        rows = []
        for line in raw.decode("ascii").splitlines(keepends=True):
            row = json.loads(line)
            canonical = json.dumps(row, sort_keys=True, separators=(",", ":"), allow_nan=False)
            need(line == canonical + "\n", "noncanonical or duplicate JSON field")
            validate_types(row)
            rows.append(row)
        data[name] = rows
    need("".join(manifest).encode() == (ROOT / "SHA256SUMS").read_bytes(), "manifest")
    return data


def validate_types(x, field=None):
    # Prevent a JSON boolean or float from masquerading as an integer.
    if field == "dense":
        need(type(x) is bool, "density flag")
    elif isinstance(x, dict):
        for key, value in x.items():
            validate_types(value, key)
    elif isinstance(x, list):
        for value in x:
            validate_types(value)
    elif field in ("name", "target"):
        need(type(x) is str, "graph name")
    elif x is None:
        need(field in ("two", "dual_two", "swap"), "unexpected null")
    else:
        need(type(x) is int, "integer required")


def indexed(rows, names):
    table = {r["name"]: r for r in rows}
    need(len(rows) == len(table) and table.keys() == set(names), "graph inventory")
    return table


def definitions():
    """Reference adjacency predicates on unordered vertex pairs u < v."""
    sizes = {"tetrahedron": 4, "cube": 8, "octahedron": 6, "icosahedron": 12,
             "dodecahedron": 20, "Fritsch": 9, "K5": 5, "K3,3": 6, "K7": 7,
             "Petersen": 10, "Q4": 16, "M8": 8, "split-K5": 7, "K6": 6,
             "K4,4": 8, "K10": 10}
    sizes.update({f"stack{n}": n for n in range(6, 14)})
    sizes.update({f"bipyramid{r}": r + 2 for r in range(5, 13)})
    sizes.update({f"K2,{r}": r + 2 for r in (3, 5, 8)})
    sizes.update({"grid3x4": 12, "grid4x4": 16, "grid5x7": 35, "grid8x8": 64})

    def adjacent(name, n, u, v):
        diff = v - u
        if name in ("cube", "Q4"):
            return (u ^ v).bit_count() == 1
        if name in ("dodecahedron", "Petersen"):
            r = n // 2
            if u < r <= v:
                return diff == r
            step = 1 if v < r else 2
            return diff in (step, r - step)
        if name == "icosahedron":
            if v >= 10:
                return u // 5 == v - 10
            if u < 5 <= v:
                return diff % 5 in (0, 1)
            return diff in (1, 4)
        if name == "Fritsch":
            if v >= 6:
                return u < 6 and (u - v) % 3 in (0, 1)
            return u // 3 == v // 3 or diff == 3
        if name == "octahedron" or name.startswith("bipyramid"):
            return u < n - 2 and (v >= n - 2 or diff in (1, n - 3))
        if name.startswith("stack"):
            return diff <= 3
        if name.startswith("grid"):
            w = int(name.split("x")[1])
            return diff == w or (diff == 1 and v % w != 0)
        if name == "M8":
            return diff in (1, 4, 7)
        if name == "split-K5":
            return (v < 5 and (u, v) != (0, 1)) or (u, v) in ((0, 5), (5, 6), (1, 6))
        if "," in name:
            return u < int(name[1]) <= v
        need(name in ("tetrahedron", "K5", "K6", "K7", "K10"), "unknown graph")
        return True

    graphs = {}
    for name, size in sizes.items():
        adj = [set() for _ in range(size)]
        for u, v in combinations(range(size), 2):
            if adjacent(name, size, u, v):
                adj[u].add(v)
                adj[v].add(u)
        graphs[name] = adj
    return graphs


def edges(adj):
    return [(u, v) for u, row in enumerate(adj) for v in sorted(row) if u < v]


def flood(adj, start, allowed):
    need(start in allowed, "component seed")
    group = {start}
    while True:
        larger = group | (set().union(*(adj[u] for u in group)) & allowed)
        if group == larger:
            return group
        group = larger


def bipartite(adj):
    parity = {}
    for v in range(len(adj)):
        if v in parity:
            continue
        queue = [v]
        parity[v] = 0
        for u in queue:
            for w in adj[u]:
                if w not in parity:
                    parity[w] = 1 - parity[u]
                    queue.append(w)
                elif parity[w] == parity[u]:
                    return False
    return True


def proper(adj, colors, k, partial=False):
    need(all(u not in row for u, row in enumerate(adj)), "loop in coloring graph")
    need(len(colors) == len(adj) and all((0 if partial else 1) <= c <= k for c in colors),
         "color range")
    need(all(not colors[u] or colors[u] != colors[v] for u, v in edges(adj)), "monochromatic edge")


def check_two(adj, two):
    need((two is not None) == bipartite(adj), "bipartiteness mismatch")
    if two is not None:
        proper(adj, two, 2)


def orbits(perm, d):
    need(len(perm) == d and sorted(perm) == list(range(d)), "permutation domain")
    owner, cycles = [-1] * d, []
    for i in range(d):
        if owner[i] >= 0:
            continue
        row, x = [], i
        while owner[x] < 0:
            owner[x] = len(cycles)
            row.append(x)
            x = perm[x]
        need(x == i, "orbit closure")
        cycles.append(row)
    return cycles, owner


def check_map(m):
    keys(m, "sigma alpha phi V E F chi g euler_genus")
    s, a, p = m["sigma"], m["alpha"], m["phi"]
    d = len(s)
    need(d > 0 and d % 2 == 0, "dart count")
    stars, vertex = orbits(s, d)
    pairs, _ = orbits(a, d)
    faces, _ = orbits(p, d)
    need(all(len(c) == 2 for c in pairs), "edge involution")
    need(all(p[i] == s[a[i]] for i in range(d)), "face composition")
    orders = [[vertex[a[i]] for i in star] for star in stars]
    adj = list(map(set, orders))
    v, e, f = len(stars), len(pairs), len(faces)
    need(len(flood(adj, 0, set(range(v)))) == v, "disconnected rotation system")
    chi = v - e + f
    need([m["V"], m["E"], m["F"], m["chi"]] == [v, e, f, chi], "orbit counts")
    need(m["g"] >= 0 and 2 * m["g"] == m["euler_genus"] == 2 - chi, "genus")
    return orders, adj, faces


def dual_relation(m, other):
    # Evaluate inverse identities without constructing an inverse permutation.
    s, a, p = m["sigma"], m["alpha"], m["phi"]
    for i in range(len(s)):
        need(other["sigma"][p[i]] == other["phi"][s[i]] == i, "dual vertex/face inverse")
        need(other["alpha"][p[i]] == p[a[i]], "dual edge incidence")
    need((m["V"], m["E"], m["F"]) == (other["F"], other["E"], other["V"]), "dual counts")


def check_embedding(record, expected):
    name, m = record["name"], record["primal"]
    torus = name in TORI
    keys(record, "name primal two" if torus else "name primal two dual dual_two")
    order, adj, faces = check_map(m)
    need(adj == expected and m["E"] == len(edges(adj)), "wrong labeled simple graph")
    need(m["g"] == int(torus), "surface")
    check_two(adj, record["two"])
    v, e, f = m["V"], m["E"], m["F"]
    if torus:
        need(all(len(face) == TORI[name] for face in faces), "toroidal face lengths")
        need(e > (2 * v - 4 if record["two"] else 3 * v - 6), "genus lower bound")
        return [(order, adj)]
    if name in SOLIDS:
        degree, size = SOLIDS[name]
        need(all(len(row) == degree for row in order) and
             all(len(face) == size for face in faces), "regular polyhedron")
    need(e <= 3 * v - 6 and (not record["two"] or e <= 2 * v - 4), "planar edge bound")
    triangular = name not in {"cube", "dodecahedron"} and not name.startswith(("grid", "K2,"))
    need(triangular == (e == 3 * v - 6) == (2 * e == 3 * f) ==
         all(len(face) == 3 for face in faces), "triangulation")
    dual = record["dual"]
    reverse, dual_adj, _ = check_map(dual)
    dual_relation(m, dual)
    dual_relation(dual, m)
    check_two(dual_adj, record["dual_two"])
    need(all(len(row) % 2 == 0 for row in order) == (record["dual_two"] is not None),
         "Eulerian primal iff bipartite dual")
    need(all(len(row) % 2 == 0 for row in reverse) == (record["two"] is not None),
         "Eulerian dual iff bipartite primal")
    return [(order, adj), (reverse, dual_adj)]


def component(adj, colors, x, y):
    pair = {colors[x], colors[y]}
    return flood(adj, x, {v for v, c in enumerate(colors) if c in pair})


def apply_move(adj, colors, move, k, queries):
    keys(move, "seed pair component")
    seed, pair = move["seed"], move["pair"]
    need(0 <= seed < len(adj) and len(pair) == len(set(pair)) == 2 and
         all(1 <= c <= k for c in pair) and colors[seed] == pair[0], "Kempe pair")
    eligible = {v for v, c in enumerate(colors) if c in pair}
    group = flood(adj, seed, eligible)
    need(sorted(group) == move["component"], "inexact Kempe component")
    queries.append((adj, eligible, seed))
    result = [pair[1 - pair.index(c)] if v in group else c for v, c in enumerate(colors)]
    proper(adj, result, k, partial=True)
    return result


def check_coloring(cert, order, adj, queries):
    keys(cert, "four steps five")
    proper(adj, cert["four"], 4)
    n = len(adj)
    need(len(cert["steps"]) == n, "insertion count")
    colors, live, edge_count, branches = [0] * n, set(), 0, []
    for step in cert["steps"]:
        keys(step, "vertex swap color")
        v, swap, color = step["vertex"], step["swap"], step["color"]
        need(0 <= v < n and v not in live and 1 <= color <= 5, "invalid insertion")
        # Parallel dual edges constrain the same color pair only once.
        rim = list(dict.fromkeys(w for w in order[v] if w in live))
        edge_count += len(rim)
        live.add(v)
        size = len(live)
        need(len(rim) <= 5 and (size < 3 or 2 * edge_count <= 6 * size - 12 < 6 * size),
             "degree or density during deletion")
        blocked = len({colors[w] for w in rim}) == 5
        need(blocked == (swap is not None), "five-color swap condition")
        if blocked:
            i = int(rim[2] in component(adj, colors, rim[0], rim[2]))
            x, y = rim[i], rim[i + 2]
            need(swap["seed"] == x and swap["pair"] == [colors[x], colors[y]] and
                 y not in swap["component"] and color == colors[x], "alternating rim pair")
            colors = apply_move(adj, colors, swap, 5, queries)
            branches.append(i)
        need(all(colors[w] != color for w in rim), "color still blocked")
        colors[v] = color
    proper(adj, colors, 5)
    need(cert["five"] == colors, "five-color replay")
    return branches


def path_valid(adj, path):
    return (len(path) >= 2 and len(set(path)) == len(path) and
            all(0 <= x < len(adj) for x in path) and
            all(y in adj[x] for x, y in zip(path, path[1:])))


def check_fritsch(cert, order, adj, queries):
    keys(cert, "initial uncolored greedy palette blockers naive simultaneous conflict "
               "recomputed repair final")
    need(cert["uncolored"] == 0 and len(adj[0]) == 5, "Fritsch hole")
    need(sorted(cert["greedy"]) == list(range(1, 9)) and
         sorted(cert["palette"]) == [1, 2, 3, 4], "greedy order")
    c = [0] * 9
    for v in cert["greedy"]:
        choices = [k for k in cert["palette"] if all(c[w] != k for w in adj[v])]
        need(choices and sum(bool(c[w]) for w in adj[v]) <= 5, "greedy step")
        c[v] = choices[0]
    need(c == cert["initial"], "unreachable partial coloring")
    proper(adj, c, 4, partial=True)
    rim = order[0]
    i = rim.index(6)
    a, b, d, e, f = rim[i:] + rim[:i]
    need([c[x] for x in (a, b, d, e, f)] == [1, 2, 1, 3, 4], "cyclic pattern")
    need(len(cert["blockers"]) == 2, "blocking paths")
    for path, end in zip(cert["blockers"], (e, f)):
        need(path_valid(adj, path) and path[0] == b and path[-1] == end and
             {c[v] for v in path} == {c[b], c[end]}, "bichromatic blocker")
    # A single interchange cannot free a color on this rim.
    for seed in rim:
        for target in {1, 2, 3, 4} - {c[seed]}:
            pair = {target, c[seed]}
            part = flood(adj, seed, {v for v in range(9) if c[v] in pair})
            need(len({sum(pair) - c[v] if v in part else c[v] for v in rim}) == 4,
                 "unblocked single interchange")
    first, fresh = cert["naive"], cert["recomputed"]
    need(len(first) == len(fresh) == 2, "two orders")
    after = []
    for move, seed, end in zip(first, (a, d), (e, f)):
        need(move["seed"] == seed and move["pair"] == [1, c[end]] and
             end not in adj[seed] and end not in move["component"], "separated neighbor pair")
        after.append(apply_move(adj, c, move, 4, queries))
    need(set(first[0]["component"]).isdisjoint(first[1]["component"]), "overlapping swaps")
    simultaneous = [x if x != old else y for x, old, y in zip(after[0], c, after[1])]
    conflicts = [[x, y] for x, y in edges(adj) if simultaneous[x] == simultaneous[y]]
    need(simultaneous == cert["simultaneous"] and conflicts == [cert["conflict"]] == [[4, 5]],
         "missing simultaneous conflict")
    for j, end in enumerate((f, e)):
        move, stale = fresh[j], first[1 - j]
        need(move["seed"] == stale["seed"] and move["pair"] == stale["pair"] and
             end in move["component"], "chain separation survived")
        changed = apply_move(adj, after[j], move, 4, queries)
        need(len({changed[x] for x in rim}) == 4, "recomputed pair freed a color")
    need(len(cert["repair"]) == 2, "repair length")
    for move in cert["repair"]:
        c = apply_move(adj, c, move, 4, queries)
    proper(adj, cert["final"], 4)
    need(c[1:] == cert["final"][1:], "repair replay")


def target(name):
    need(name in {"K5", "K3,3"}, "minor target")
    n = 5 if name == "K5" else 6
    return n, [(u, v) for u, v in combinations(range(n), 2) if n == 5 or u < 3 <= v]


def check_subdivision(sub, adj, expected):
    keys(sub, "target branches paths")
    need(sub["target"] == expected, "wrong subdivision")
    n, required = target(expected)
    branches = sub["branches"]
    used = set(branches)
    need(len(branches) == len(used) == n and len(sub["paths"]) == len(required),
         "branch vertices or path count")
    for path, (u, v) in zip(sub["paths"], required):
        need(path_valid(adj, path) and path[0] == branches[u] and path[-1] == branches[v],
             "subdivision path")
        need(used.isdisjoint(path[1:-1]), "shared or branch interior")
        used.update(path[1:-1])


def check_minor(model, adj, expected, pairs):
    keys(model, "target bags")
    need(model["target"] == expected, "wrong minor")
    n, required = target(expected)
    need(len(model["bags"]) == n, "minor order")
    contracted = {}
    for i, bag in enumerate(model["bags"]):
        need(bag and (not pairs or len(bag) == 2), "minor bag size")
        for v in bag:
            need(0 <= v < len(adj) and v not in contracted, "overlapping bags")
            contracted[v] = i
        need(flood(adj, bag[0], set(bag)) == set(bag), "disconnected bag")
    # Discard unassigned vertices and loops, merge parallel edges, allow edge deletion.
    quotient = {tuple(sorted((contracted[u], contracted[v]))) for u, v in edges(adj)
                if u in contracted and v in contracted and contracted[u] != contracted[v]}
    need(quotient.issuperset(required), "absent quotient edge")


def check_obstruction(cert, adj):
    name = cert["name"]
    special = name == "Petersen"
    keys(cert, "name V E edges two planar_limit excess subdivision minors" +
         (" excluded_K5" if special else ""))
    n, m = len(adj), len(edges(adj))
    need(cert["edges"] == [list(e) for e in edges(adj)] and
         [n, m] == [cert["V"], cert["E"]], "obstruction graph")
    check_two(adj, cert["two"])
    bound = 2 * n - 4 if bipartite(adj) else 3 * n - 6
    need(cert["planar_limit"] == bound and cert["excess"] == m - bound and
         (m > bound) == (name in ("K5", "K3,3", "Q4")), "density obstruction")
    top = "K5" if name in ("K5", "split-K5") else "K3,3"
    check_subdivision(cert["subdivision"], adj, top)
    need(len(cert["minors"]) == 1 + int(special), "minor count")
    check_minor(cert["minors"][0], adj, top, False)
    if special:
        check_minor(cert["minors"][1], adj, "K5", True)
        degrees = [len(row) for row in adj]
        rejected = sum(any(degrees[u] < 4 for u in group)
                       for group in combinations(range(n), 5))
        need(max(degrees) == 3 and rejected == comb(n, 5) == 252 and
             cert["excluded_K5"] == {"degrees": degrees, "rejected": rejected},
             "K5 branch-set exhaustion")


def check_crossing(cert, adj):
    keys(cert, "name V E linear dense dense_sample cubic weights divisor lower")
    n, m = len(adj), len(edges(adj))
    need([cert["V"], cert["E"], cert["linear"]] == [n, m, m - 3 * n + 6], "linear bound")
    bip = bipartite(adj)
    # Independently enumerate vertex masks using row popcounts for induced edge counts.
    rows = [sum(1 << v for v in neighbors) for neighbors in adj]
    values = [0] * (n + 1)
    for bits in range(1 << n):
        k = bits.bit_count()
        if k < 3:
            continue
        twice = sum((bits & row).bit_count() for i, row in enumerate(rows) if bits >> i & 1)
        excess = twice // 2 - (k - 2) * (2 if bip else 3)
        values[k] += max(0, excess) * 3 ** k
    divisor = 81 << (2 * (n - 4))
    lower = cert["lower"]
    need(values == cert["weights"] and divisor == cert["divisor"] and
         (lower - 1) * divisor < sum(values) <= lower * divisor, "weighted crossing bound")
    need(cert["cubic"] == [m ** 3, 64 * n * n] and 64 * n * n * lower >= m ** 3,
         "cubic inequality")
    dense = m >= 4 * n
    need(cert["dense"] is dense and cert["dense_sample"] == ([4 * n, m] if dense else []),
         "crossing lemma hypotheses")
    if dense:
        # For p = a/b, divide p^2 m - 3pn by p^4 and cross-multiply.
        a, b = cert["dense_sample"]
        need(0 < a <= b and (m * a * a - 3 * n * a * b) * b * b * 64 * n * n ==
             m ** 3 * a ** 4, "dense sampling identity")


OBSTRUCTIONS = ("K5", "K3,3", "split-K5", "Petersen", "Q4", "M8")
CROSSINGS = ("K6", "K7", "K4,4", "K10")


def verify(data, graphs):
    plane = graphs.keys() - set(TORI) - set(OBSTRUCTIONS) - set(CROSSINGS)
    atlas = indexed(data["maps"], plane | TORI.keys())
    colors = indexed(data["colors"], plane)
    subdivisions = indexed(data["obstructions"], OBSTRUCTIONS)
    crossing = indexed(data["crossings"], CROSSINGS)
    need(len(data["fritsch"]) == 1, "Fritsch witness count")
    queries, rotations, branches = [], [], Counter()
    for name, r in atlas.items():
        systems = check_embedding(r, graphs[name])
        for side, (order, adj) in zip(("primal", "dual"), systems):
            rotations.append(r[side])
            if name in TORI:
                continue
            keys(colors[name], "name primal dual")
            color = colors[name][side]
            branches.update(check_coloring(color, order, adj, queries))
            # Exercise every nonempty two-color restriction of each four-coloring.
            for a, b in combinations(range(1, 5), 2):
                mask = {v for v, c in enumerate(color["four"]) if c in (a, b)}
                if mask:
                    queries.append((adj, mask, min(mask)))
            if name == "Fritsch" and side == "primal":
                check_fritsch(data["fritsch"][0], order, adj, queries)
    need(branches.keys() == {0, 1}, "both five-color alternatives required")
    for name, cert in subdivisions.items():
        check_obstruction(cert, graphs[name])
    for name, cert in crossing.items():
        check_crossing(cert, graphs[name])
    for adj in graphs.values():
        queries.append((adj, set(range(len(adj))), len(adj) - 1))
    print(f"PASS sphere={len(plane)} duals={len(plane)} tori={len(TORI)} "
          f"triangulations={sum(3*len(graphs[t])-6 == len(edges(graphs[t])) for t in plane)} "
          f"bipartite_planar={sum(bipartite(graphs[t]) for t in plane)}")
    print(f"PASS four_colorings={2*len(plane)} five_traces={2*len(plane)} "
          f"five_swaps={sum(branches.values())} Fritsch=both_orders+repair")
    print(f"PASS subdivisions={len(subdivisions)} minors={sum(len(c['minors']) for c in subdivisions.values())} "
          f"Petersen_exclusions=252 crossing=" +
          " ".join(f"{name}>={crossing[name]['lower']}" for name in CROSSINGS))
    return queries, rotations


def export(path, queries, rotations):
    def bits(group):
        return sum(1 << v for v in group)

    with path.open("w", encoding="ascii", newline="\n") as out:
        print(len(queries), len(rotations), file=out)
        for adj, allowed, seed in queries:
            n, m = len(adj), len(edges(adj))
            bip = bipartite(adj)
            triangles = any(adj[u] & adj[v] for u, v in edges(adj))
            squares = any(len(a & b) > 1 for a, b in combinations(adj, 2))
            ok = n < 3 or m <= (2 * n - 4 if bip else 3 * n - 6)
            reach = flood(adj, seed, allowed)
            print(n, *map(bits, adj), bits(allowed), seed, int(not triangles), int(not squares),
                  int(bip), 2*m, int(ok), bits(reach), file=out)
        for m in rotations:
            print(len(m["sigma"]), *m["sigma"], *m["alpha"], *m["phi"],
                  m["V"], m["E"], m["F"], m["g"], file=out)


def bit_flips(value):
    """Copy the affected path, flipping the low bit of one integer leaf."""
    if type(value) is int:
        yield value ^ 1
    elif isinstance(value, (dict, list)):
        for key in (value if isinstance(value, dict) else range(len(value))):
            for child in bit_flips(value[key]):
                altered = value.copy()
                altered[key] = child
                yield altered


def mutations(data, graphs, rotations):
    """Exercise semantic checks directly, bypassing both hashes and regeneration."""
    rejected = 0

    def reject(fn, *args):
        nonlocal rejected
        try:
            fn(*args)
        except Invalid:
            rejected += 1
            return
        raise Invalid(f"accepted mutation in {fn.__name__}")

    for m in rotations:
        for mutant in bit_flips(m):
            reject(check_map, mutant)
        for field in ("sigma", "alpha", "phi"):
            # Also preserve bijectivity, so failure must go beyond range/uniqueness.
            altered = m[field].copy()
            altered[0], altered[1] = altered[1], altered[0]
            reject(check_map, {**m, field: altered})
    reject(check_map, dict(sigma=[0, 1, 2, 3], alpha=[1, 0, 3, 2], phi=[1, 0, 3, 2],
                           V=4, E=2, F=2, chi=4, g=-1, euler_genus=-2))
    atlas = {r["name"]: r for r in data["maps"]}
    for r in atlas.values():
        reject(check_embedding, {**r, "two": None if r["two"] else [1] * r["primal"]["V"]},
               graphs[r["name"]])
        if "dual" in r:
            other = r["dual"]
            for field in ("sigma", "alpha", "phi"):
                reject(dual_relation, r["primal"], {**other, field: r["primal"][field][::-1]})
            reject(check_embedding, {**r, "dual_two": None if r["dual_two"] else [1]},
                   graphs[r["name"]])
    for row in data["colors"]:
        for side in ("primal", "dual"):
            order, adj, _ = check_map(atlas[row["name"]][side])
            cert = row[side]
            for field in ("steps", "five"):
                for mutant in bit_flips(cert[field]):
                    reject(check_coloring, {**cert, field: mutant}, order, adj, [])
            # An arbitrary bit flip can give a different valid four-coloring.
            for v, neighbors in enumerate(adj):
                clash = cert["four"].copy()
                clash[v] = clash[min(neighbors)]
                reject(check_coloring, {**cert, "four": clash}, order, adj, [])
            reject(check_coloring, {**cert, "steps": cert["steps"][:-1]}, order, adj, [])
            for step in cert["steps"]:
                if step["swap"]:
                    for move in (None, {**step["swap"], "component": []}):
                        bad = deepcopy(cert)
                        bad["steps"][cert["steps"].index(step)]["swap"] = move
                        reject(check_coloring, bad, order, adj, [])
    order, adj, _ = check_map(atlas["Fritsch"]["primal"])
    t = data["fritsch"][0]
    for mutant in bit_flips(t):
        reject(check_fritsch, mutant, order, adj, [])
    for cert in data["obstructions"]:
        adj = graphs[cert["name"]]
        for mutant in bit_flips(cert):
            reject(check_obstruction, mutant, adj)
        reject(check_obstruction, {**cert, "edges": cert["edges"][:-1]}, adj)
        bad = deepcopy(cert)
        bad["subdivision"]["branches"][0] = bad["subdivision"]["branches"][1]
        reject(check_obstruction, bad, adj)
        for path in range(len(cert["subdivision"]["paths"])):
            bad = deepcopy(cert)
            bad["subdivision"]["paths"][path].reverse()
            reject(check_obstruction, bad, adj)
        for i, model in enumerate(cert["minors"]):
            for j in range(len(model["bags"])):
                bad = deepcopy(cert)
                bad["minors"][i]["bags"][j] = []
                reject(check_obstruction, bad, adj)
        if cert["name"] == "K5":
            bad = deepcopy(cert)
            bad["subdivision"]["paths"][0] = [0, 2, 1]  # branch as an interior vertex
            reject(check_obstruction, bad, adj)
        if cert["name"] == "Q4":
            bad = deepcopy(cert)
            bad["subdivision"]["paths"][6] = [6, 7, 3, 2]  # valid path, shared interior 3
            reject(check_obstruction, bad, adj)
        if cert["name"] == "K3,3":
            bad = deepcopy(cert)
            bad["minors"][0]["bags"][0:4:3] = [[3], [0]]
            reject(check_obstruction, bad, adj)
            reject(check_obstruction, {**cert, "two": [1] * 6}, adj)
        if cert["name"] == "Petersen":
            for bags in ([[0, 6], [1, 5]], [[0, 5], [0, 1]]):
                bad = deepcopy(cert)
                bad["minors"][1]["bags"][:2] = bags
                reject(check_obstruction, bad, adj)
            bad = deepcopy(cert)
            bad["excluded_K5"]["rejected"] -= 1
            reject(check_obstruction, bad, adj)
    for cert in data["crossings"]:
        adj = graphs[cert["name"]]
        for mutant in bit_flips(cert):
            reject(check_crossing, mutant, adj)
        reject(check_crossing, {**cert, "dense": not cert["dense"]}, adj)
    reject(validate_types, {"g": True})
    reject(validate_types, {"V": 4.0})
    reject(indexed, data["crossings"][:-1], CROSSINGS)
    reject(indexed, data["crossings"] * 2, CROSSINGS)
    print(f"PASS Python mutations_rejected={rejected}")


def test_reader(binary):
    """Require controlled rejection at the C file boundary, including under sanitizers."""
    graph = "4 10 5 10 5 15 0 1 0 1 8 1 15"
    rotation = "4 0 2 1 3 1 0 3 2 2 0 3 1 3 2 1 0"
    base = f"1 1 {graph} {rotation}"
    fields = base.split()
    cases = ["", "-1", "0 1", "1 4097", base + " 0", base + "x", base + "  " + chr(0)]
    cases.extend(" ".join(fields[:i]) for i in range(1, len(fields)))
    for i, value in [(2, 65), (3, 1 << 64), (3, 11), (4, 4), (7, 14), (8, 4),
                     (9, 0), (10, 1), (11, 0), (12, 7), (13, 0), (14, 7),
                     (15, 1025), (16, 4), (17, 0), (20, 0), (24, 3), (31, 1)]:
        cases.append(" ".join(fields[:i] + [str(value)] + fields[i + 1:]))
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "case"
        for i, text in enumerate([base, *cases]):
            path.write_text(text, encoding="ascii")
            run = subprocess.run([binary.resolve(), path], capture_output=True, timeout=15)
            valid = run.returncode == 0 and not run.stderr
            rejected = (run.returncode == 1 and b"native verification failed" in run.stderr and
                        b"Sanitizer" not in run.stderr and b"runtime error" not in run.stderr)
            need(valid if i == 0 else rejected, f"native stream test {i}: {run.stderr!r}")
    print(f"PASS {binary.name} invalid_streams_rejected={len(cases)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write verified native test vectors")
    parser.add_argument("--test-binary", type=Path, help="also test the native input reader")
    args = parser.parse_args()
    data = read()
    graphs = definitions()
    queries, rotations = verify(data, graphs)
    mutations(data, graphs, rotations)
    if args.export:
        export(args.export, queries, rotations)
    if args.test_binary:
        test_reader(args.test_binary)


if __name__ == "__main__":
    main()
