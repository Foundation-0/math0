"""Verify the rational certificates from oriented simplices alone."""

import json
from copy import deepcopy
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path


class Invalid(ValueError):
    """A certificate failed a structural or algebraic check."""


def require(condition, why):
    if not condition:
        raise Invalid(why)


def primitive(row):
    divisor = gcd(*row) or 1
    return [x // divisor for x in row]


def rank(rows):
    """Row independence over Q via integer cross products with content removal."""
    pivots = {}
    for row in rows:
        scale = lcm(*(x.denominator for x in row))
        v = primitive([x.numerator * (scale // x.denominator) for x in row])
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = v
                break
            p = pivots[i]
            v = primitive([p[i] * x - v[i] * y for x, y in zip(v, p, strict=True)])
    return len(pivots)


def binary_rank(rows):
    pivots = {}
    for row in rows:
        bits = sum((x % 2) << i for i, x in enumerate(row))
        while bits:
            high = bits.bit_length()
            if high not in pivots:
                pivots[high] = bits
                break
            bits ^= pivots[high]
    return len(pivots)


def minor(matrix, i, j):
    return [r[:j] + r[j+1:] for r in matrix[:i] + matrix[i+1:]]


def determinant(block):
    """Expand the sparse projective-plane minor along its first row."""
    if not block:
        return 1
    return sum((-1)**j * x * determinant(minor(block, 0, j))
               for j, x in enumerate(block[0]) if x)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True) if x and y)


def apply(matrix, v):
    return [dot(row, v) for row in matrix]


def transpose(matrix, width):
    return [[row[i] for row in matrix] for i in range(width)]


# Each surface also specifies its number of boundary circles.
CASES = {
    "disk":         ((7, 12, 6), (1, 0, 0), 1),
    "tetra_disk":   ((4, 6, 3), (1, 0, 0), 1),
    "octahedron":   ((6, 12, 8), (1, 0, 1), 0),
    "icosahedron":  ((12, 30, 20), (1, 0, 1), 0),
    "annulus":      ((10, 20, 10), (1, 1, 0), 2),
    "cycle":        ((7, 7, 0), (1, 1, 0), None),
    "torus":        ((9, 27, 18), (1, 2, 1), 0),
    "two_holes":    ((24, 51, 26), (1, 2, 0), 3),
    "figure_eight": ((7, 8, 0), (1, 2, 0), None),
    "rp2":          ((6, 15, 10), (1, 0, 0), 0),
    "tetra_solid":  ((4, 6, 4), (1, 0, 0), 0),
}
SPHERES = {"octahedron", "icosahedron"}


def fields(obj, keys):
    require(type(obj) is dict and set(obj) == set(keys.split()), "fields")


def sized(values, length):
    require(type(values) is list and len(values) == length, "length")


def rational(s):
    require(type(s) is str, "coefficient type")
    try:
        q = Fraction(s)
    except (ValueError, ZeroDivisionError) as error:
        raise Invalid("coefficient syntax") from error
    require(str(q) == s, "canonical coefficient")
    return q


def vector(values, n):
    sized(values, n)
    return list(map(rational, values))


def graph(edges):
    """Return sorted degrees and component sizes on the incident vertices."""
    adj = {}
    for i, j in edges:
        adj.setdefault(i, set()).add(j)
        adj.setdefault(j, set()).add(i)
    unseen = set(adj)
    sizes = []
    while unseen:
        previous = len(unseen)
        stack = [unseen.pop()]
        while stack:
            new = adj[stack.pop()] & unseen
            stack.extend(new)
            unseen -= new
        sizes.append(previous - len(unseen))
    return sorted(map(len, adj.values())), sorted(sizes)


def check_links(name, n, edges, faces, b2, circles):
    degrees, components = graph(edges)
    require(components == [n], "connected mesh")
    if not faces:
        target = [2] * n if name == "cycle" else [2] * (n - 1) + [4]
        require(degrees == target, "graph degrees")
        return
    if name in SPHERES:
        require(len(set(degrees)) == 1, "regular sphere")
    boundary = []
    for edge, row in zip(edges, b2, strict=True):
        count = sum(map(abs, row))
        require(count in (1, 2), "edge incidence")
        if count == 1:
            boundary.append(edge)
        elif name != "rp2":
            require(sum(row) == 0, "orientation")
    for vertex in range(n):
        link = [set(t) - {vertex} for t in faces if vertex in t]
        deg, sizes = graph(link)
        require(len(sizes) == 1 and max(deg) <= 2, "vertex link")
    deg, sizes = graph(boundary)
    require(len(sizes) == circles and all(d == 2 for d in deg), "boundary circles")


class Mesh:
    def __init__(self, record):
        self.name = record["name"]
        extra = " cells" if self.name == "tetra_solid" else ""
        fields(record, "name vertices edges faces betti stokes stars periods torsion" + extra)
        self.sizes, betti, circles = CASES[self.name]
        n, m, f = self.sizes
        require(type(record["vertices"]) is int and record["vertices"] == n, "vertices")
        edges, faces = record["edges"], record["faces"]
        for cells, size, length in ((edges, 2, m), (faces, 3, f)):
            sized(cells, length)
            for cell in cells:
                sized(cell, size)
                require(all(type(v) is int and 0 <= v < n for v in cell)
                        and len(set(cell)) == size, "simplex")
            require(len(set(map(frozenset, cells))) == length, "duplicate simplex")
        require(edges == sorted(edges) and all(i < j for i, j in edges), "edge order")
        self.edges = edges
        indices = {tuple(e): i for i, e in enumerate(edges)}

        # Boundary by alternating deletion. Coboundary by directed differences
        # and circulation, so transposition checks every Stokes basis pairing.
        self.b1 = [[int(v == j) - int(v == i) for i, j in edges] for v in range(n)]
        self.d0 = []
        for i, j in edges:
            row = [0] * n
            row[i], row[j] = -1, 1
            self.d0.append(row)
        self.b2 = [[0] * f for _ in edges]
        self.d1 = []
        for k, t in enumerate(faces):
            row = [0] * m
            for i in range(3):
                a, b = t[:i] + t[i+1:]
                e = tuple(sorted((a, b)))
                require(e in indices, "missing subface")
                self.b2[indices[e]][k] = (-1)**i * (1 if a < b else -1)
            for a, b in zip(t, t[1:] + t[:1], strict=True):
                row[indices[tuple(sorted((a, b)))]] = 1 if a < b else -1
            self.d1.append(row)
        check_links(self.name, n, edges, faces, self.b2, circles)
        self.check_nilpotency()
        self.d2 = []
        if extra:
            self.check_solid(record["cells"], faces)
        r, s = rank(self.b1), rank(self.b2)
        self.betti = (n-r, m-r-s, f-s-rank(self.d2))
        sized(record["betti"], 3)
        require(all(type(b) is int for b in record["betti"]) and
                self.betti == tuple(record["betti"]) == betti, "Betti numbers")
        require(n - m + f - len(self.d2) == betti[0] - betti[1] + betti[2], "Euler characteristic")
        self.check_stokes(record["stokes"])

    def check_nilpotency(self):
        n, _, f = self.sizes
        require(not any(any(apply(self.b1, c)) for c in transpose(self.b2, f)), "boundary squared")
        require(not any(any(apply(self.d1, c)) for c in transpose(self.d0, n)), "d squared")

    def check_solid(self, cells, faces):
        require(cells == [[0, 1, 2, 3]] and all(type(v) is int for v in cells[0]), "solid")
        for t in faces:
            order = [6 - sum(t)] + t
            inversions = sum(x > y for i, x in enumerate(order) for y in order[i+1:])
            require(inversions % 2 == 0, "outward orientation")
        self.d2 = [[1] * 4]
        require(not any(apply(self.b2, [1] * 4)), "solid boundary squared")
        require(not any(any(apply(self.d2, c)) for c in transpose(self.d1, 6)), "solid d squared")
        require(rank(self.d2) == len(cells), "third Betti number")

    def check_stokes(self, tests):
        sized(tests, 2)
        for k, (b, d) in enumerate(((self.b1, self.d0), (self.b2, self.d1))):
            sample = tests[k]
            fields(sample, "form chain value")
            form = vector(sample["form"], self.sizes[k])
            chain = vector(sample["chain"], self.sizes[k+1])
            require(d == transpose(b, len(chain)), "Stokes basis")
            require(dot(apply(d, form), chain) == rational(sample["value"])
                    == dot(form, apply(b, chain)), "Stokes pairing")

    def loop(self, values):
        chain = vector(values, len(self.edges))
        require(all(x in (-1, 0, 1) for x in chain) and not any(apply(self.b1, chain)),
                "cycle")
        deg, sizes = graph([e for e, x in zip(self.edges, chain, strict=True) if x])
        require(len(sizes) == 1 and all(x == 2 for x in deg), "simple loop")
        return chain

    def check_periods(self, periods):
        count = self.betti[1] if self.name in {"annulus", "torus"} else 0
        sized(periods, count)
        for item in periods:
            fields(item, "loop closed")
        loops = [self.loop(p["loop"]) for p in periods]
        for i, item in enumerate(periods):
            form = vector(item["closed"], len(self.edges))
            require(not any(apply(self.d1, form)), "closed representative")
            require(apply(loops, form) == [int(i == j) for j in range(count)], "period matrix")

    def check_torsion(self, proof):
        if self.name != "rp2":
            require(proof is None, "unexpected torsion")
            return
        fields(proof, "gamma chain parity")
        gamma = self.loop(proof["gamma"])
        vertices = {v for e, x in zip(self.edges, gamma, strict=True) if x for v in e}
        require(vertices == {0, 1, 3}, "projective equator")
        chain = vector(proof["chain"], 10)
        parity = vector(proof["parity"], 15)
        require(all(x.denominator == 1 for x in chain), "integral filling")
        require(apply(self.b2, chain) == [2*x for x in gamma], "double boundary")
        require(all(x in (0, 1) for x in parity)
                and all(x % 2 == 0 for x in apply(self.d1, parity))
                and dot(parity, gamma) % 2 == 1, "parity witness")

        # Deleting the star at 0 identifies integral cycles with chord vectors:
        # every chord has a unique return path along the spanning tree.
        chords = [k for k, e in enumerate(self.edges) if 0 not in e]
        block = [self.b2[k] for k in chords]
        det = determinant(block)
        require(len(block) == 10 and abs(det) == 2, "lattice index")
        require(binary_rank(self.b2) == 9 and binary_rank(self.b1) == 5, "binary ranks")
        # Columns of the signed adjugate fill twice each fundamental cycle.
        for i, k in enumerate(chords):
            a, b = self.edges[k]
            cycle = [0] * 15
            cycle[k] = cycle[self.edges.index([0, a])] = 1
            cycle[self.edges.index([0, b])] = -1
            filling = [(det // 2) * (-1)**(i+j) * determinant(minor(block, i, j))
                       for j in range(10)]
            require(apply(self.b2, filling) == [2*x for x in cycle], "cycle basis filling")


def scale(v, w):
    return [x * y for x, y in zip(v, w, strict=True)]


def reciprocal(v):
    return [Fraction(1, x) for x in v]


def gram(rows, weights):
    columns = [scale(row, weights) for row in rows]
    return [[dot(a, b) for b in columns] for a in rows]


def add(a, b):
    return [[x + y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def laplacians(mesh, w0, w1, w2):
    l0 = gram(mesh.b1, w1)
    weighted = [[w * x for x in r] for w, r in zip(w1, mesh.d0, strict=True)]
    l1 = add(gram(weighted, reciprocal(w0)), gram(mesh.b2, w2))
    l2 = gram(mesh.d1, reciprocal(w1))
    if mesh.d2:
        dual = [[x] for x in reciprocal(w2)]
        l2 = add(l2, gram(dual, [1]))
        require(rank(gram(mesh.d2, reciprocal(w2))) == 1, "third Laplacian")
    return l0, l1, l2


def check_operators(mesh, weights, operators):
    """Compare Gram matrices with the factored operators on every basis vector."""
    _, w1, w2 = weights
    i0, i1, i2 = map(reciprocal, weights)

    def lower(x):
        return apply(mesh.b1, scale(w1, x))

    def upper(x):
        return apply(mesh.b2, scale(w2, x))

    def action(k, x):
        if k == 0:
            return lower(apply(mesh.d0, x))
        if k == 1:
            a = scale(w1, apply(mesh.d0, scale(i0, lower(x))))
            b = upper(apply(mesh.d1, x))
        else:
            a = apply(mesh.d1, scale(i1, apply(mesh.b2, x)))
            if not mesh.d2:
                return a
            b = scale(i2, apply(transpose(mesh.d2, len(x)), apply(mesh.d2, scale(i2, x))))
        return [u + v for u, v in zip(a, b, strict=True)]

    for k, matrix in enumerate(operators):
        n = mesh.sizes[k]
        require(matrix == transpose(matrix, n), "symmetric Laplacian")
        for i, row in enumerate(matrix):
            require(row == action(k, [int(i == j) for j in range(n)]), f"Laplacian action {k}")
        require(n - rank(matrix) == mesh.betti[k], f"Hodge nullity {k}")


def check_harmonic(mesh, w1, l1, h):
    require(not any(apply(mesh.d1, h)), "harmonic curl")
    require(not any(apply(mesh.b1, scale(w1, h))), "harmonic divergence")
    require(not any(apply(l1, h)), "harmonic Laplacian")


def check_flow(mesh, w1, l1, flow):
    fields(flow, "omega alpha beta gradient coexact h energies")
    n, m, f = mesh.sizes
    a, b = vector(flow["alpha"], n), vector(flow["beta"], f)
    omega, g, c, h = (vector(flow[k], m) for k in ("omega", "gradient", "coexact", "h"))
    require(g == apply(mesh.d0, a), "gradient potential")
    require(scale(w1, c) == apply(mesh.b2, b), "curl potential")
    require(omega == [x+y+z for x, y, z in zip(g, c, h, strict=True)], "reconstruction")
    require(not any(apply(mesh.d1, g)), "gradient curl")
    require(not any(apply(mesh.b1, scale(w1, c))), "coexact divergence")
    check_harmonic(mesh, w1, l1, h)
    require(apply(mesh.b1, scale(w1, omega)) == apply(mesh.b1, scale(w1, g))
            and apply(mesh.d1, omega) == apply(mesh.d1, c), "normal equations")
    for x, y in ((g, c), (g, h), (c, h)):
        require(dot(x, scale(w1, y)) == 0, "orthogonality")
    energy = [dot(x, scale(w1, x)) for x in (omega, g, c, h)]
    require(energy == vector(flow["energies"], 4), "energy values")
    require(energy[0] == sum(energy[1:]), "Pythagorean identity")
    return energy


def check_star(mesh, star, unit, periods):
    fields(star, "weights harmonics flows")
    sized(star["weights"], 3)
    weights = [vector(w, n) for w, n in zip(star["weights"], mesh.sizes, strict=True)]
    require(all(x > 0 for w in weights for x in w), "positive star")
    require(all(x == 1 for w in weights for x in w) == unit, "star type")
    w1 = weights[1]
    operators = laplacians(mesh, *weights)
    check_operators(mesh, weights, operators)
    l1 = operators[1]
    sized(star["harmonics"], mesh.betti[1])
    basis = [vector(row, len(w1)) for row in star["harmonics"]]
    for h in basis:
        check_harmonic(mesh, w1, l1, h)
    require(rank(basis) == mesh.betti[1], "harmonic basis")

    flows = star["flows"]
    sized(flows, 2 + len(periods) + int(mesh.name in SPHERES))
    energies = [check_flow(mesh, w1, l1, flow) for flow in flows]
    for _, g, c, _ in energies[:2]:
        require(g > 0 and (c > 0) == bool(mesh.d1), "generic flow")
    if mesh.betti[1]:
        require(any(e[-1] > 0 for e in energies[:2]), "generic harmonic energy")
    for i, p in enumerate(periods, start=2):
        require(flows[i]["omega"] == p["closed"], "period flow")
        require(energies[i][2] == 0 and energies[i][3] > 0, "obstruction energy")
    if mesh.name in SPHERES:
        require(flows[-1]["gradient"] == flows[-1]["omega"] and energies[-1][0] > 0,
                "exact sphere flow")


def verify(record):
    mesh = Mesh(record)
    mesh.check_periods(record["periods"])
    mesh.check_torsion(record["torsion"])
    stars = record["stars"]
    sized(stars, 2)
    for index, star in enumerate(stars):
        check_star(mesh, star, index == 0, record["periods"])
    for x, y in zip(stars[0]["flows"], stars[1]["flows"], strict=True):
        require(x["omega"] == y["omega"], "same input")


def mutations(records):
    """Change certificates in memory and demand the intended rejection reason."""
    count = 0

    def expect_failure(reason, check, *args):
        nonlocal count
        try:
            check(*args)
        except Invalid as error:
            require(str(error) == reason, f"expected {reason}, got {error}")
            count += 1
        else:
            raise Invalid(f"missed corruption for {reason}")

    def reject(name, reason, changes):
        sample = deepcopy(records[name])
        for path, value in changes.items():
            node = sample
            *parents, last = [int(k) if k.isdigit() else k for k in path.split(".")]
            for key in parents:
                node = node[key]
            node[last] = value if value is not None else str(rational(node[last]) + 1)
        expect_failure(reason, verify, sample)

    # Inject arithmetic faults after the simplicial and schema checks.
    mesh = Mesh(records["annulus"])
    for op, reason in ((mesh.b1, "boundary squared"), (mesh.b2, "boundary squared"),
                       (mesh.d0, "d squared"), (mesh.d1, "d squared")):
        op[0][0] += 1
        expect_failure(reason, mesh.check_nilpotency)
        op[0][0] -= 1
    for star in records["annulus"]["stars"]:
        weights = [list(map(Fraction, w)) for w in star["weights"]]
        operators = laplacians(mesh, *weights)
        for k, matrix in enumerate(operators):
            matrix[0][0] += 1
            expect_failure(f"Laplacian action {k}", check_operators, mesh, weights, operators)
            matrix[0][0] -= 1
            matrix[0][1] += 1
            expect_failure("symmetric Laplacian", check_operators, mesh, weights, operators)
            matrix[0][1] -= 1

    reject("disk", "vertices", {"vertices": 6})
    reject("disk", "simplex", {"edges.0": [False, 1]})
    reject("disk", "edge order", {"edges.0": [1, 0]})
    reject("disk", "duplicate simplex", {"faces.0": [0, 2, 3]})
    reject("disk", "missing subface", {"faces.0": [0, 1, 3]})
    reject("icosahedron", "orientation", {"faces.0": [0, 2, 1]})
    reject("tetra_solid", "solid", {"cells.0": [1, 0, 2, 3]})
    reject("tetra_solid", "Betti numbers", {"betti.2": 1})
    reject("tetra_disk", "coefficient type", {"stokes.0.form.0": 0.5})
    reject("tetra_disk", "coefficient syntax", {"stokes.1.chain.0": "1/0"})
    reject("tetra_disk", "canonical coefficient", {"stokes.0.chain.0": "2/2"})
    for k in (0, 1):
        reject("disk", "Stokes pairing", {f"stokes.{k}.value": None})
    for k, value in enumerate(("0", "-1", "0")):
        reject("disk", "positive star", {f"stars.1.weights.{k}.0": value})
    reject("disk", "star type", {"stars.0.weights.0.0": "2"})
    reject("cycle", "harmonic divergence", {"stars.0.harmonics.0.0": None})
    reject("annulus", "harmonic curl", {"stars.0.harmonics.0.0": None})
    first = records["figure_eight"]["stars"][0]["harmonics"][0]
    reject("figure_eight", "harmonic basis", {"stars.0.harmonics.1": first})
    reject("torus", "cycle", {"periods.0.loop.0": "0"})
    reject("annulus", "closed representative", {"periods.0.closed.0": None})
    first = records["torus"]["periods"][0]["closed"]
    reject("torus", "period matrix", {"periods.1.closed": first})
    reject("rp2", "cycle", {"torsion.gamma.0": "0"})
    reject("rp2", "integral filling", {"torsion.chain.0": "1/2"})
    reject("rp2", "double boundary", {"torsion.chain.0": None})
    reject("rp2", "parity witness", {"torsion.parity": ["0"] * 15})

    failures = {
        "alpha": "gradient potential", "gradient": "gradient potential",
        "beta": "curl potential", "coexact": "curl potential",
        "h": "reconstruction", "omega": "reconstruction",
    }
    for i in (0, 1):
        prefix = f"stars.{i}.flows.0."
        for field, reason in failures.items():
            reject("disk", reason, {prefix + field + ".0": None})
        for j in range(4):
            reject("disk", "energy values", {prefix + f"energies.{j}": None})
        # Keep reconstruction intact to reach the harmonic constraints.
        for name, reason in (("cycle", "harmonic divergence"), ("disk", "harmonic curl")):
            reject(name, reason, {prefix + "h.0": None, prefix + "omega.0": None})
    return count


def unique_object(pairs):
    record = dict(pairs)
    require(len(record) == len(pairs), "duplicate key")
    return record


def main():
    path = Path(__file__).resolve().parent / "data" / "complexes.jsonl"
    with path.open(encoding="utf-8") as source:
        records = [json.loads(line, object_pairs_hook=unique_object) for line in source]
    require([r["name"] for r in records] == list(CASES), "case coverage")
    for record in records:
        try:
            verify(record)
        except Invalid as error:
            raise Invalid(f"{record['name']} failed {error}") from error
    count = mutations({r["name"]: r for r in records})
    stars = [s for r in records for s in r["stars"]]
    flows = sum(len(s["flows"]) for s in stars)
    print(f"DEC PASS  meshes={len(records)} stars={len(stars)} flows={flows} "
          f"mutations_rejected={count} residual=0")


if __name__ == "__main__":
    main()
