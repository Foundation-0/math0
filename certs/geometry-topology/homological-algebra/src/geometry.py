"""Oriented simplicial chains, deformation retraction and cup-pairing certificates."""

from itertools import combinations


def _check(condition, reason):
    if not condition:
        raise ValueError(reason)


def _vector(v, n):
    _check(type(v) is list and len(v) == n and all(type(x) is int for x in v),
           "expected an integer vector of the specified length")


def _matrix(a, rows, cols):
    _check(type(a) is list and len(a) == rows, "incorrect matrix height")
    for row in a:
        _vector(row, cols)


def _fields(record, keys):
    _check(type(record) is dict and set(record) == set(keys), "incorrect certificate keys")


def _dot(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def _product(a, b, cols):
    # A zero-row b loses its column count in the list representation.
    columns = list(zip(*b)) if b else [()] * cols
    return [[_dot(row, column) for column in columns] for row in a]


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _sign(vertices):
    return (-1) ** sum(a > b for a, b in combinations(vertices, 2))


def simplicial(facets):
    """Take the nonempty face closure, using increasing vertex order for orientation.

    Return the lists of simplices by degree and row-major matrices [d1, d2, ...].
    """
    faces = set()
    for facet in facets:
        simplex = tuple(sorted(facet))
        _check(simplex and len(set(simplex)) == len(simplex), "invalid simplex")
        for size in range(1, len(simplex) + 1):
            faces.update(combinations(simplex, size))
    _check(faces, "empty complex")
    cells = [[] for _ in range(max(map(len, faces)))]
    for simplex in sorted(faces):
        cells[len(simplex) - 1].append(simplex)
    boundaries = []
    for lower, upper in zip(cells, cells[1:]):
        index = {s: i for i, s in enumerate(lower)}
        matrix = [[0] * len(upper) for _ in lower]
        for j, s in enumerate(upper):
            for k in range(len(s)):
                matrix[index[s[:k] + s[k + 1:]]][j] = (-1) ** k
        boundaries.append(matrix)
    return cells, boundaries


def sphere():
    """Tetrahedral boundary."""
    return list(combinations(range(4), 3))


def torus():
    """A periodic 3 by 3 square mesh split along positive diagonals."""
    def vertex(x, y):
        return (x % 3) + 3 * (y % 3)

    triangles = []
    for y in range(3):
        for x in range(3):
            a, b = vertex(x, y), vertex(x + 1, y)
            c, d = vertex(x + 1, y + 1), vertex(x, y + 1)
            triangles.extend([(a, b, c), (a, c, d)])
    return triangles


def wedge():
    """Attach two unfilled three-edge circles at vertex zero of the sphere."""
    return sphere() + [(0, 4), (4, 5), (0, 5), (0, 6), (6, 7), (0, 7)]


def _validate_complex(complex_):
    _check(type(complex_) in (list, tuple) and len(complex_) == 2, "invalid chain complex")
    ranks, boundary = complex_
    _check(type(ranks) is list and ranks and all(type(n) is int and n >= 0 for n in ranks),
           "invalid chain ranks")
    _check(type(boundary) is list and len(boundary) == len(ranks) - 1,
           "incorrect number of differentials")
    for k, d in enumerate(boundary, 1):
        _matrix(d, ranks[k - 1], ranks[k])
        if k >= 2:
            square = _product(boundary[k - 2], d, ranks[k])
            _check(not any(map(any, square)), "boundary square is nonzero")


def _pad(complex_, length):
    ranks, boundary = complex_
    if len(ranks) == length:
        return ranks, boundary
    extra = length - len(ranks)
    first_zero = [[] for _ in range(ranks[-1])]
    return ranks + [0] * extra, boundary + [first_zero] + [[] for _ in range(extra - 1)]


def verify_chain_map(source, target, maps):
    """Check a degree-zero integral chain map.

    Each complex is (ranks, [d1, d2, ...]). Supply all map matrices up to
    the larger top degree, using zero ranks where one complex ends early.
    """
    _validate_complex(source)
    _validate_complex(target)
    length = max(len(source[0]), len(target[0]))
    n, d = _pad(source, length)
    m, e = _pad(target, length)
    _check(type(maps) is list and len(maps) == length, "incorrect number of maps")
    for k, f in enumerate(maps):
        _matrix(f, m[k], n[k])
        if k:
            _check(_product(e[k - 1], f, n[k]) == _product(maps[k - 1], d[k - 1], n[k]),
                   "chain map does not commute with the boundary")


def verify_homotopy(source, target, f, g, s):
    """Check f - g = d's + sd. Omit the forced zero map above the top."""
    verify_chain_map(source, target, f)
    verify_chain_map(source, target, g)
    n, d = _pad(source, len(f))
    m, e = _pad(target, len(f))
    _check(type(s) is list and len(s) == len(f) - 1, "incorrect homotopy length")
    for k in range(len(f)):
        if k < len(s):
            _matrix(s[k], m[k + 1], n[k])
            ds = _product(e[k], s[k], n[k])
        if k:
            sd = _product(s[k - 1], d[k - 1], n[k])
        for i in range(m[k]):
            for j in range(n[k]):
                lhs = ds[i][j] if k < len(s) else 0
                if k:
                    lhs += sd[i][j]
                _check(lhs == f[k][i][j] - g[k][i][j], "false chain homotopy")


def _fold_data():
    circle = [(0, 1), (1, 2), (0, 2)]
    x, dx = simplicial(circle + [(0, 1, 3)])
    a, da = simplicial(circle)
    return x, a + [[]], ([len(c) for c in x], dx), ([len(c) for c in a], da)


def _induced(source, target, vertex_map):
    matrices = []
    for cells, images in zip(source, target, strict=True):
        matrix = [[0] * len(cells) for _ in images]
        for j, simplex in enumerate(cells):
            image = tuple(vertex_map[v] for v in simplex)
            if len(set(image)) == len(image):
                matrix[images.index(tuple(sorted(image)))][j] = _sign(image)
        matrices.append(matrix)
    return matrices


def _retraction():
    x, a, _, _ = _fold_data()
    inclusion = _induced(a, x, [0, 1, 2])
    projection = _induced(x, a, [0, 1, 2, 0])
    composite = [_product(i, p, len(c)) for i, p, c in zip(inclusion, projection, x)]
    s = [[[0] * len(lower) for _ in upper] for lower, upper in zip(x, x[1:])]
    s[0][x[1].index((0, 3))][x[0].index((3,))] = 1
    s[1][x[2].index((0, 1, 3))][x[1].index((1, 3))] = 1
    return {"inclusion": inclusion, "projection": projection, "composite": composite,
            "identity": [_identity(len(c)) for c in x], "homotopy": s}


def _verify_retraction(cert):
    _fields(cert, ("projection", "inclusion", "identity", "composite", "homotopy"))
    x, a, large, small = _fold_data()
    p, i = cert["projection"], cert["inclusion"]
    verify_chain_map(large, small, p)
    verify_chain_map(small, large, i)
    _check(p == _induced(x, a, [0, 1, 2, 0]) and i == _induced(a, x, [0, 1, 2]),
           "maps do not realize the specified simplicial fold")
    f, g = cert["identity"], cert["composite"]
    verify_homotopy(large, large, f, g, cert["homotopy"])
    for k in range(len(x)):
        _check(_product(p[k], i[k], len(a[k])) == _identity(len(a[k])), "not a retraction")
        _check(f[k] == _identity(len(x[k])) and g[k] == _product(i[k], p[k], len(x[k])),
               "homotopy endpoints do not match the retraction")


def _tree(edges, n):
    seen = {0}
    tree = []
    while len(seen) < n:
        for j, (u, v) in enumerate(edges):
            if (u in seen) != (v in seen):
                seen.update((u, v))
                tree.append(j)
                break
        else:
            raise ValueError("disconnected graph")
    return tree


def _basis(rows):
    """Check a square lattice basis by fraction-free elimination (Bareiss)."""
    n = len(rows)
    _check(n and all(len(row) == n for row in rows), "basis must be square")
    a = [list(row) for row in rows]
    previous = 1
    for k in range(n - 1):
        swap = next((j for j in range(k, n) if a[j][k]), None)
        _check(swap is not None, "singular basis")
        a[swap], a[k] = a[k], a[swap]
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = a[i][j] * pivot - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(value, previous)
                _check(remainder == 0, "inexact elimination")
        previous = pivot
    _check(abs(a[-1][-1]) == 1, "non-unimodular basis")


def cup_product(cells, p, q, a, b, ring="Z"):
    """Evaluate the simplicial Alexander-Whitney product of two cochains.

    Use the cells returned by simplicial and integer vectors in degrees p, q.
    For ring="F2" reduce the coefficients modulo two. The product above the
    top degree is the empty vector.
    """
    _check(ring in ("Z", "F2"), "unsupported coefficient ring")
    _check(all(type(k) is int and 0 <= k < len(cells) for k in (p, q)),
           "invalid cochain degree")
    _vector(a, len(cells[p]))
    _vector(b, len(cells[q]))
    if p + q >= len(cells):
        return []
    front = dict(zip(cells[p], a))
    back = dict(zip(cells[q], b))
    out = []
    for simplex in cells[p + q]:
        u, v = simplex[:p + 1], simplex[p:]
        _check(u in front and v in back, "missing face")
        coefficient = front[u] * back[v]
        out.append(coefficient if ring == "Z" else coefficient % 2)
    return out


def _cup(name):
    facets = torus() if name == "torus" else wedge()
    cells, _ = simplicial(facets)
    vertices, edges, triangles = cells
    if name == "torus":
        # Count signed seam crossings in the two coordinate directions.
        def seam(u, v):
            return int(u - v == 2) - int(v - u == 2)

        cocycles = [[seam(u % 3, v % 3) for u, v in edges],
                    [seam(u // 3, v // 3) for u, v in edges]]
        loops = [(0, 1, 2), (0, 3, 6)]
        orientation = {tuple(sorted(t)): _sign(t) for t in facets}
        z = [orientation[t] for t in triangles]
    else:
        cocycles = [[int(e == marked) for e in edges] for marked in [(4, 5), (6, 7)]]
        loops = [(0, 4, 5), (0, 6, 7)]
        z = [(-1) ** (6 - sum(t)) for t in triangles]
    cycles = [[0] * len(edges) for _ in loops]
    for row, (u, v, w) in zip(cycles, loops):
        row[edges.index((u, v))] = row[edges.index((v, w))] = 1
        row[edges.index((u, w))] = -1
    products = [[cup_product(cells, 1, 1, a, b) for b in cocycles] for a in cocycles]
    cup_z = [[_dot(p, z) for p in row] for row in products]
    return {"tree": _tree(edges, len(vertices)), "cycles": cycles, "cocycles": cocycles,
            "fundamental": z, "products": products, "cup_z": cup_z,
            "cup_f2": [[c % 2 for c in row] for row in cup_z]}


def _verify_cup(name, cert):
    _fields(cert, ("tree", "cycles", "cocycles", "fundamental", "products", "cup_z", "cup_f2"))
    cells, (d1, d2) = simplicial(torus() if name == "torus" else wedge())
    vertices, edges, triangles = cells
    v, e, t = map(len, cells)
    _validate_complex(([v, e, t], [d1, d2]))
    tree, z = cert["tree"], cert["fundamental"]
    cycles, cocycles = cert["cycles"], cert["cocycles"]
    _vector(tree, v - 1)
    _vector(z, t)
    _matrix(cycles, 2, e)
    _matrix(cocycles, 2, e)
    _check(all(0 <= j < e for j in tree), "invalid edge index")
    _check(abs(z[0]) == 1 and not any(_dot(row, z) for row in d2), "invalid fundamental cycle")
    _check(not any(_dot(row, c) for c in cycles for row in d1), "non-cycle")
    # z and all triangles but the first form a basis. Their nonzero
    # boundaries, the two cycles and tree edges must form a basis of C1.
    # Deleting vertex zero identifies the augmentation kernel with Z^(v-1).
    _basis([[row[j] for j in tree] for row in d1[1:]])
    units = _identity(e)
    _basis(cycles + list(zip(*d2))[1:] + [units[j] for j in tree])
    for i, a in enumerate(cocycles):
        _check(not any(_dot(a, column) for column in zip(*d2)), "non-cocycle")
        _check([_dot(a, c) for c in cycles] == _identity(2)[i], "wrong dual basis")

    # The integral splittings remain bases modulo two. Evaluate each
    # Alexander-Whitney cochain on the fundamental class in both rings.
    products = cert["products"]
    _check(type(products) is list and len(products) == 2, "missing cup cochains")
    _matrix(cert["cup_z"], 2, 2)
    _matrix(cert["cup_f2"], 2, 2)
    edge = {s: i for i, s in enumerate(edges)}
    for i, a in enumerate(cocycles):
        _matrix(products[i], 2, t)
        for j, b in enumerate(cocycles):
            integral = parity = 0
            for k, (u, v, w) in enumerate(triangles):
                front, back = a[edge[u, v]], b[edge[v, w]]
                _check(products[i][j][k] == front * back, "wrong cup cochain")
                integral += z[k] * front * back
                parity ^= z[k] & front & back & 1
            _check(cert["cup_z"][i][j] == integral and cert["cup_f2"][i][j] == parity,
                   "incorrect cup pairing")
    expected = [[0, 1], [-1, 0]] if name == "torus" else [[0, 0], [0, 0]]
    _check(cert["cup_z"] == expected, "unexpected cup pairing in this orientation")


def examples():
    """Return JSON-ready chain homotopy and cup-product witnesses."""
    return {"torus": _cup("torus"), "wedge": _cup("wedge"), "retraction": _retraction(),
            "dunce": {"word": [1, 1, -1], "homotopy": [[[0]], [[1]]]}}


def verify(name, cert):
    """Verify a named witness. All certificate entries must be exact integers."""
    if name == "retraction":
        _verify_retraction(cert)
    elif name == "dunce":
        from src.integral import cellular

        _fields(cert, ("word", "homotopy"))
        _vector(cert["word"], 3)
        _check(cert["word"] == [1, 1, -1], "unexpected attaching word")
        space = cellular(1, [cert["word"]])
        identity = [[[1]], [[1]], [[1]]]
        vertex = [[[1]], [[0]], [[0]]]
        verify_homotopy(space, space, identity, vertex, cert["homotopy"])
    elif name in ("torus", "wedge"):
        _verify_cup(name, cert)
    else:
        raise ValueError("unknown geometric example")
