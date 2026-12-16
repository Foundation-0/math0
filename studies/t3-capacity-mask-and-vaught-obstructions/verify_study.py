"""Offline finite checks. Integer counts and rational pairings only."""

import json
from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path


def check(truth, detail):
    if not truth:
        raise ArithmeticError(detail)


def degree_pattern(k):
    cycle = list(range(k - 3))
    edges = list(zip(cycle, cycle[1:] + [0])) + [(0, k - 3), (1, k - 2), (k - 2, k - 1)]
    return {frozenset(e) for e in edges}


def table(row):
    x, y, z, w = row
    if sum(row) == 1:
        return 1
    if x + y == z + w == x + z == y + w == 1:
        return 2
    return 0


def incidence_options():
    result = {1: set(), 2: set()}
    for row in product(range(2), repeat=4):
        t = table(row)
        check(t == table(row[2:] + row[:2]), "exchange")
        if t:
            result[t].add((sum(row[:2]), sum(row[2:]), 2 - sum(row)))
    return result


def add_choices(points, options):
    return {(a + x, b + y, c + z) for a, b, c in points for x, y, z in options}


def frontier(r, s):
    blocks = incidence_options()
    points = {(0, 0, 0)}
    for j in range(r):
        points = add_choices(points, blocks[1 if j < s else 2])
    return points


def cuts(r, s, a, b, c):
    d = r - s
    return (a - d, b - d, a + b - 2 * d - s, c - s)


def loss(r, s, a, b, c):
    # Total demand minus a maximum matching to correctly coloured slots.
    d = r - s
    return max(0, s - c) + max(0, d - a, d - b, 2 * d + s - a - b)


def triples(n):
    for a in range(n + 1):
        for b in range(n - a + 1):
            yield a, b, n - a - b


def capacity():
    tested = accepted = 0
    for r in range(5, 25):
        degrees = Counter(v for edge in degree_pattern(r + 1) for v in edge)
        check(Counter(degrees.values()) == {1: 2, 2: r - 3, 3: 2}, "degree profile")
        for s in range(1, 4):
            demands = frontier(r, s)
            check(demands == {(r - s + x, r - x, s) for x in range(s + 1)}, "split")
            for n in range(49):
                count = 0
                for a, b, c in triples(n):
                    actual = min(
                        max(x - a, 0) + max(y - b, 0) + max(z - c, 0) for x, y, z in demands
                    )
                    good = min(cuts(r, s, a, b, c)) >= 0
                    check(
                        (actual == 0) == good and actual == loss(r, s, a, b, c), (n, r, s, a, b, c)
                    )
                    count += good
                    tested += 1
                check(bool(count) == (n >= 2 * r), "length")
                t = n - 2 * r
                check(
                    count == ((t + 1) * (s + 1) + t * (t + 1) // 2 if t >= 0 else 0),
                    "simplex count",
                )
                if n in (2 * r, 2 * r + 1):
                    check(count == (s + 1 if n == 2 * r else 2 * s + 3), "parity")
                accepted += count
    large = (31, 32, 33, 127, 128, 129, 1024, 10**6)
    probes = 0
    for k in large:
        r = k - 1
        for s in range(1, 4):
            for x in range(s + 1):
                base = (r - s + x, r - x, s)
                for index, delta in product(range(3), (-1, 0, 1)):
                    v = list(base)
                    v[index] += delta
                    check((min(cuts(r, s, *v)) >= 0) == (delta >= 0), "frontier probe")
                    check(sum(v) // 2 + 1 == k - (delta < 0), "floor")
                    probes += 1
    # Two low masks are compared with a literal reading of every position.
    mask_count = 0
    for n in range(9):
        low = (1 << n) - 1
        for a, b in product(range(1 << n), repeat=2):
            bits = [((a >> i) & 1) + 2 * ((b >> i) & 1) for i in range(n)]
            x, y = (a | (3 << n)) & low, (b | (1 << n)) & low
            check((3 in bits) == bool(x & y), "overlap")
            if 3 not in bits:
                check(
                    (x.bit_count(), y.bit_count(), n - (x | y).bit_count())
                    == (bits.count(1), bits.count(2), bits.count(0)),
                    "low bits",
                )
            mask_count += 1
    # Each of the four constraints alone can fail at n >= 2r.
    for i, v in enumerate(((1, 6, 3), (6, 1, 3), (3, 3, 4), (5, 5, 0))):
        check([j for j, t in enumerate(cuts(5, 3, *v)) if t < 0] == [i], "cut needed")
    return {
        "k": [6, 25],
        "n": [0, 48],
        "s": [1, 2, 3],
        "triples": tested,
        "feasible": accepted,
        "large_k": large,
        "frontier_probes": probes,
        "necessary_cuts": 4,
        "mask_pairs_n0_to_8": mask_count,
    }


def edits(v):
    for i, a in enumerate(v):
        if a:
            for j in range(3):
                if i != j:
                    w = list(v)
                    w[i] -= 1
                    w[j] += 1
                    yield tuple(w)


def dual(n, k, s):
    r = k - 1
    points = list(triples(n))
    demands = frontier(r, s)
    distance = {
        v: 0 for v in points if any(x <= v[0] and y <= v[1] and z <= v[2] for x, y, z in demands)
    }
    goals = len(distance)
    queue = deque(distance)
    parent = {}
    while queue:
        v = queue.popleft()
        for w in edits(v):
            if w not in distance:
                parent[w] = v
                distance[w] = distance[v] + 1
                queue.append(w)
    h = {v: loss(r, s, *v) for v in points}
    check(distance == h, "BFS versus dual")
    mass = {(a, b, c): comb(n, a) * comb(n - a, b) for a, b, c in points}
    check(sum(mass.values()) == 3**n, "word count")
    pending = mass.copy()
    flow = {}
    for v in reversed(distance):
        if v in parent:
            w = parent[v]
            flow[v, w] = pending[v]
            pending[w] += pending[v]

    def valid(f):
        balance = Counter(mass)
        for (u, v), amount in f.items():
            if amount < 0 or v not in edits(u):
                return False
            balance[u] -= amount
            balance[v] += amount
        return all(balance[v] >= 0 and (not h[v] or not balance[v]) for v in points)

    check(valid(flow), "routing")
    check(all(h[u] <= 1 + h[v] for u in points for v in edits(u)), "dual edge")
    cost = sum(mass[v] * h[v] for v in points)
    check(sum(flow.values()) == cost, "duality gap")
    flow[next(iter(flow))] -= 1
    check(not valid(flow), "damaged flow")
    return {
        "n": n,
        "k": k,
        "s": s,
        "states": len(points),
        "goals": goals,
        "cost": cost,
        "mean": str(Fraction(cost, 3**n)),
        "damaged_rejected": True,
    }


def sorted_rows(v):
    a, b, c = v
    return max(a, b), min(a, b), c


def min_frame(family, m):
    # Search actual slot budgets, requiring an exact image even on empty rows.
    def fits(u, v):
        return all(x >= y for x, y in zip(u, v)) and all(
            bool(x) == bool(y) for x, y in zip(u[:2], v[:2])
        )

    needs = sorted({sorted_rows(v) for v in family})
    for length in range(2 * m, 4 * m + 1):
        for u in triples(length):
            if u[0] >= u[1] and all(fits(u, v) for v in needs):
                return u
    raise ArithmeticError("missing mask")


def pad(images, cap):
    result = []
    universe = set().union(*images)
    for j, (part, width) in enumerate(zip(images, cap)):
        block = list(part)
        if len(part) < width:
            block += [min(part or universe)] * (width - len(part))
        check(len(block) == width and (j == 2 or set(block) == set(part)), "image")
        result.extend(block)
    check(set(result) == universe, "range")
    return result


def sparse():
    alphabet = [(u, v) for u, v in product(range(3), repeat=2) if not u or u != v]
    counts = {(p.count(1), p.count(2), p.count(0)) for p in alphabet}
    rows = {}
    assignments = aliases = swaps = 0
    needs = [set() for _ in range(3)]
    check(pad([[], [], []], (0, 0, 0)) == [], "empty")
    for m in range(1, 6):
        for labels in product(alphabet, repeat=m):
            parts = [[i for i, x in enumerate(sum(labels, ())) if x == t] for t in (1, 2, 0)]
            if not parts[0] and parts[1]:
                parts[0], parts[1] = parts[1], parts[0]
                swaps += 1
            j = sum(int(bool(x)) for x in parts[:2])
            needs[j].add(tuple(map(len, parts)))
            for q in sorted({m, 2 ** max(1, (m - 1).bit_length())}):
                cap = (q if j else 0, q if j == 2 else 0, 2 * q - j)
                word = pad(parts, cap)
                aliases += int(not parts[2] and cap[2] > 0)
                check(len(word) == 2 * q + j * (q - 1), "length")
            assignments += 1
        rows[str(m)] = [sum(min_frame(family, m)) for family in needs]
        check(rows[str(m)] == [2 * m, 3 * m - 1, 4 * m - 2], "row bound")
    check(assignments == sum(7**j for j in range(1, 6)) and aliases and swaps, "padding")
    widths = [2 * q + j * (q - 1) for t in range(1, 65) for q in (2**t,) for j in range(3)]
    check(len(set(widths)) == len(widths), "dyadic collisions")
    # Build from the incidence tables and allow arbitrary remaining partner pairs.
    tests = 0
    for r in range(5, 11):
        families = {s: frontier(r, s) for s in (1, 2, 3)}
        upto = {s: set() for s in families}
        for m in range(r, 11):
            for s, family in families.items():
                upto[s].update(family)
                cap = min_frame(upto[s], m)
                check(cap == (m, m - (s + 1) // 2, 2 * (m - r) + s), "position minimum")
                check(sum(cap) == 4 * m - 2 * r + s // 2, "total")
                families[s] = add_choices(family, counts)
                tests += 1
            full = min_frame(set.union(*upto.values()), m)
            check(full == (m, m - 1, 2 * (m - r) + 3), "all positions")
            tests += 1
    return {
        "through_pairs": 5,
        "assignments": assignments,
        "swaps": swaps,
        "aliases": aliases,
        "lengths": rows,
        "dyadic_scales": 64,
        "compulsory_pairs": [5, 10],
        "pair_limit": 10,
        "test_minima": tests,
    }


def connect(adj, x, y):
    adj[x].add(y)
    adj[y].add(x)


def scaffold(k):
    adj = [set() for _ in range(5 * k)]
    for j in range(k):
        for p in (k + 4 * j, k + 4 * j + 2):
            for x, y in combinations((j, p, p + 1), 2):
                connect(adj, x, y)
    return adj


def owners_if_legal(adj):
    triangles = [{(x, y) for x, y in combinations(sorted(nb), 2) if y in adj[x]} for nb in adj]
    owners = {x for x, ts in enumerate(triangles) if len(ts) >= 2}
    for x, ts in enumerate(triangles):
        if not ts or any(len(owners & {x, y, z}) != 1 for y, z in ts):
            return None
        if x in owners and any(not adj[x] & adj[y] for y in adj[x]):
            return None
    return owners


def witness(k, i, split):
    adj = scaffold(k)
    pattern = degree_pattern(k)
    old = sorted(set(range(k)) - {i})
    pairs = {j: (k + 4 * j, k + 4 * j + 1) for j in old}
    domain = set(sum(pairs.values(), ()))
    a, b = set(), set()
    singles = 0
    for j in old:
        x, y = pairs[j]
        if {i, j} in pattern:
            (a if singles < split else b).add(x if singles < split else y)
            singles += 1
        else:
            a.add(x)
            b.add(y)
    for j, h in combinations(old, 2):
        connect(adj, pairs[j][1], pairs[h][0])
        if {j, h} not in pattern:
            connect(adj, pairs[j][0], pairs[h][1])
    check(owners_if_legal(adj) == set(range(k)), "local laws")
    check(not a & b and not adj[i] & (a | b), "foreign")
    check(all(not adj[x] & part for part in (a, b) for x in part), "independence")
    check(all({x, y} <= adj[j] and y in adj[x] for j, (x, y) in pairs.items()), "closed")
    check(
        (len(a), len(b), len(domain - a - b)) == (k - 1 - singles + split, k - 1 - split, singles),
        "tight masks",
    )
    pad((a, b, domain - a - b), (len(a), len(b), singles + 1))

    def correct(j, h):
        rows = (a, b) if j == i else [adj[x] for x in pairs[j]]
        return table([int(x in row) for row in rows for x in pairs[h]]) == (
            1 if {j, h} in pattern else 2
        )

    check(all(correct(j, h) for h in old for j in range(k) if j != h), "cross links")
    j, h = old[:2]
    x, y = pairs[j][1], pairs[h][0]
    adj[x].remove(y)
    adj[y].remove(x)
    check(not correct(j, h), "missing edge")


def colourable(adj, vertices, colors):
    vertices = sorted(vertices, key=lambda i: -len(adj[i]))
    labels = {}

    def search(pos):
        if pos == len(vertices):
            return True
        x = vertices[pos]
        for c in range(colors):
            if all(labels.get(y) != c for y in adj[x]):
                labels[x] = c
                if search(pos + 1):
                    return True
                del labels[x]
        return False

    return search(0)


def cone(adj):
    n = len(adj)
    return [row | {n} for row in adj] + [set(range(n))]


def diameter(adj):
    result = 0
    for x in range(len(adj)):
        distance = {x: 0}
        queue = deque([x])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in distance:
                    distance[v] = distance[u] + 1
                    queue.append(v)
        if len(distance) < len(adj):
            return "disconnected"
        result = max(result, max(distance.values()))
    return str(result)


def geometry():
    sizes = list(range(6, 13)) + [24, 36]
    graphs = 0
    for k in sizes:
        deg = Counter(i for edge in degree_pattern(k) for i in edge)
        for i in range(k):
            for split in range(deg[i] + 1):
                witness(k, i, split)
                graphs += 1
    check(diameter(scaffold(1)) == "2", "one owner")
    hist = Counter()
    links = list(product(range(2, 6), range(6, 10)))
    for mask in range(1 << len(links)):
        adj = scaffold(2)
        for j, (x, y) in enumerate(links):
            if mask >> j & 1:
                connect(adj, x, y)
        if owners_if_legal(adj) != {0, 1}:
            continue
        check(1 not in adj[0] and not adj[0] & adj[1], "shared tip")
        hist[diameter(adj)] += 1
        check(diameter(cone(adj)) == "2", "apex distances")
    check(sum(hist.values()) == 7**4 and hist["3"] and not hist["2"], "two owners")
    # A pentagon, five independent shadows and a vertex joined to all shadows.
    marker = [set() for _ in range(11)]
    for j in range(5):
        h = (j + 1) % 5
        for x, y in ((j, h), (j + 5, h), (j, h + 5), (j + 5, 10)):
            connect(marker, x, y)
    check(all(not marker[x] & marker[y] for x in range(11) for y in marker[x]), "triangle")
    check(
        not colourable(marker, range(11), 3) and colourable(marker, range(11), 4),
        "marker chromatic number",
    )
    base = scaffold(11)
    for j, row in enumerate(marker):
        for h in row:
            connect(base, 11 + 4 * j, 11 + 4 * h)
    check(owners_if_legal(base) == set(range(11)), "marker base")
    enlarged = cone(base)
    high = [x for x, row in enumerate(enlarged) if not colourable(enlarged, row, 3)]
    check(high == [len(base)] and diameter(enlarged) == "2", "unique apex")
    tiny = cone(scaffold(1))
    check(all(colourable(tiny, row, 3) for row in tiny), "weak base")
    return {
        "k": sizes,
        "witnesses": graphs,
        "deletions_rejected": graphs,
        "cross_masks": 2**16,
        "legal_diameters": dict(hist),
        "one_owner": 2,
        "cone": 2,
        "marker_vertices": 11,
        "marker_chromatic_number": 4,
        "marked_apices": len(high),
    }


def components(levels, shear, units):
    vectors = set(product(range(7), repeat=len(levels)))
    groups = {}
    while vectors:
        root = min(vectors)
        queue = deque([root])
        vectors.remove(root)
        size = 0
        while queue:
            v = queue.popleft()
            size += 1
            for j, x in enumerate(v):
                for i, y in enumerate(v):
                    w = list(v)
                    if i == j and units:
                        w[j] = (3 * x) % 7
                    elif i != j and levels[i] == levels[j] and not shear:
                        w[i], w[j] = x, y
                    elif i != j and levels[i] <= levels[j] and shear:
                        w[j] = (x + y) % 7
                    else:
                        continue
                    w = tuple(w)
                    if w in vectors:
                        vectors.remove(w)
                        queue.append(w)
        if shear:
            key = tuple(
                t for t in sorted(set(levels)) if any(x and u <= t for u, x in zip(levels, root))
            )
        elif units:
            key = tuple(
                sum(x != 0 for x, u in zip(root, levels) if u == t) for t in sorted(set(levels))
            )
        else:
            key = tuple(sorted(zip(levels, root)))
        check(key not in groups, "split orbit")
        groups[key] = size
    check(sum(groups.values()) == 7 ** len(levels), "partition mass")
    return sorted(groups.values())


def topology_controls():
    dimensions = {}
    for n in range(9, 13):
        boundary = n - 5 - 1
        dimensions[str(n)] = {
            "complement_cohomology": n - 8,
            "block_boundary": boundary,
            "sphere_codimension": boundary - 2,
            "disc_margin": boundary - 4,
            "dual_handle_index": n - 5 - 3,
            "upper_margin": str(Fraction(n, 2) - 4),
            "seam_track_margin": n - 8,
        }
    check(
        dimensions["10"]["disc_margin"] == 0 and dimensions["11"]["disc_margin"] == 1,
        "transversality threshold",
    )
    kernel = [a for a in range(28) if 7 * a % 28 == 0]
    check(len(kernel) == 7 and {7 * a % 2 for a in range(2)} == {0, 1}, "Moore")
    check(all(len({c * a % 7 for a in range(7)}) == 7 for c in (-6, 6)), "detector")
    check(len({7 * a % 7 for a in range(7)}) == 1, "nonunit")
    # A perfect linking form alone permits ordinary shears and their inverse transposes.
    pairs = 0
    for a, b, c, d in product(range(7), repeat=4):
        value = Fraction(a * c + b * d, 7)
        changed = Fraction(((a + b) % 7) * c + b * ((d - c) % 7), 7)
        check((value - changed).denominator == 1, "dual shear")
        pairs += 1
    # Columns of an invertible map on a two-dimensional coordinate section.
    linear = monomial = flag = both = 0
    for a, b, c, d in product(range(7), repeat=4):
        if (a * d - b * c) % 7:
            linear += 1
            lines = a * c == b * d == 0
            check(lines == (a == d == 0 or b == c == 0), "line test")
            monomial += lines
            flag += c == 0
            both += lines and c == 0
    check((linear, monomial, flag, both) == (2016, 72, 252, 36), "rank two")
    check(sum(bool(v) for v in (1, (-1) % 7)) > 1, "dual shear mixes a line")
    rank_two = {"linear": linear, "monomial": monomial, "flag": flag, "intersection": both}
    orbits = {}
    for levels in ((0, 1), (0, 0, 1), (0, 1, 2), (0, 0, 1, 2)):
        p = components(levels, False, False)
        m = components(levels, False, True)
        f = components(levels, True, True)
        sizes = Counter(levels)
        predicted = 1
        for multiplicity in sizes.values():
            predicted *= multiplicity + 1
        check(
            len(m) == predicted and len(f) == len(sizes) + 1 and len(p) > len(m) > len(f),
            "orbit refinement",
        )
        orbits[str(levels)] = {"permutation_count": len(p), "monomial_sizes": m, "flag_sizes": f}
    return {
        "dimensions": dimensions,
        "kernel": kernel,
        "pairing_tests": pairs,
        "rank_two": rank_two,
        "orbits": orbits,
    }


def main():
    result = {
        "scope": "Finite arithmetic, local graphs and orbit checks only",
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "cuts": capacity(),
        "frames": sparse(),
        "graphs": geometry(),
        "flows": [
            dual(n, k, s) for n, k in ((10, 6), (48, 25), (65, 27), (128, 65)) for s in (1, 2, 3)
        ],
        "algebra": topology_controls(),
        "rejected": [
            "Length alone decides a mask",
            "Two owners can share a tip",
            "A perfect pairing forbids shears",
            "Block permutations suffice",
        ],
    }
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    target = Path(__file__).with_name("CERT.json")
    target.write_bytes(raw)
    digest = sha256(raw).hexdigest()
    print("PASS", digest)


if __name__ == "__main__":
    main()
