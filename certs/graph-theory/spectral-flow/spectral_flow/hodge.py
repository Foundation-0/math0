"""Oriented simplicial surfaces with the counting inner product on cochains.

Each projector is stored as one primitive integer matrix over a single
positive denominator. All matrix products during verification are integral.
"""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm

from .core import require


def surfaces():
    """Five labelled closed surfaces. All simplices use increasing orientation."""
    def canonical(triples):
        return tuple(sorted(tuple(sorted(t)) for t in triples))

    # Two pentagonal rings joined by a zigzag, with one pole at each end.
    icosa = []
    rp2 = []
    for i in range(5):
        j = (i + 1) % 5
        icosa.extend(((0, 1 + i, 1 + j), (11, 6 + i, 6 + j),
                      (1 + i, 1 + j, 6 + i), (1 + j, 6 + i, 6 + j)))
        # A coned pentagon caps the boundary of a five-triangle Möbius strip.
        rp2.extend(((5, i, j), (i, (i + 2) % 5, (i + 4) % 5)))
    torus = (((i + a) % 7, (i + b) % 7, (i + c) % 7)
             for i in range(7) for a, b, c in ((0, 1, 3), (0, 2, 3)))
    return {
        "tetra": tuple(combinations(range(4), 3)),
        "octa": canonical(product((0, 1), (2, 3), (4, 5))),
        "icosa": canonical(icosa),
        "torus": canonical(torus),
        "rp2": canonical(rp2),
    }


def _connected(adj):
    seen = set()
    work = [next(iter(adj))]
    while work:
        v = work.pop()
        if v not in seen:
            seen.add(v)
            work.extend(adj[v] - seen)
    return len(seen) == len(adj)


def _boundary(lower, upper):
    rows = [[0] * len(upper) for _ in lower]
    index = {cell: i for i, cell in enumerate(lower)}
    for j, cell in enumerate(upper):
        for i in range(len(cell)):
            rows[index[cell[:i] + cell[i + 1:]]][j] = (-1) ** i
    return rows


def _complex(faces):
    require(0 < len(faces) <= 20, "face capacity")
    require(tuple(faces) == tuple(sorted(set(faces))), "face order")
    require(all(len(t) == 3 and 0 <= t[0] < t[1] < t[2] < 12 for t in faces),
            "invalid oriented triangle")
    n = 1 + max(t[2] for t in faces)
    graph = {v: set() for v in range(n)}
    links = [{} for _ in range(n)]
    for x, y, z in faces:
        for a, b, c in ((x, y, z), (y, z, x), (z, x, y)):
            graph[a].update((b, c))
            links[a].setdefault(b, set()).add(c)
            links[a].setdefault(c, set()).add(b)
    require(_connected(graph), "disconnected surface")
    for link in links:
        require(all(len(neighbors) == 2 for neighbors in link.values())
                and _connected(link), "vertex link must be a circle")
    edges = sorted((i, j) for i in graph for j in graph[i] if i < j)
    vertices = [(i,) for i in range(n)]
    d1, d2 = _boundary(vertices, edges), _boundary(edges, faces)
    # One all-zero row/column represents the maps out of the degree range.
    boundaries = [[[0] * n], d1, d2, [[0] for _ in faces]]
    require(not any(map(any, _product(d1, d2))), "boundary squared")
    defects = tuple(1 - Fraction(len(graph[i]), 6) for i in graph)
    return (n, len(edges), len(faces)), boundaries, defects


def _transpose(matrix):
    return list(zip(*matrix))


def _product(left, right):
    cols = _transpose(right)
    return [[sum(a * b for a, b in zip(row, col)) for col in cols] for row in left]


def _scale(matrix, scalar):
    return [[scalar * x for x in row] for row in matrix]


def _sum(*matrices):
    return [[sum(xs) for xs in zip(*rows)] for rows in zip(*matrices)]


def _identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def _eliminate(matrix, binary=False):
    """Reduced rows and pivot columns over Q or F2."""
    cast = (lambda x: x % 2) if binary else Fraction
    a = [list(map(cast, row)) for row in matrix]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        pivot = next((r for r in range(i, len(a)) if a[r][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        if not binary:
            a[i] = [v / a[i][j] for v in a[i]]
        for r, row in enumerate(a):
            if r != i and row[j]:
                if binary:
                    a[r] = [x ^ y for x, y in zip(row, a[i])]
                else:
                    a[r] = [x - row[j] * y for x, y in zip(row, a[i])]
        pivots.append(j)
    return a, pivots


def _ranks(boundaries, binary=False):
    return tuple(len(_eliminate(d, binary)[1]) for d in boundaries)


def _betti(dims, ranks):
    return tuple(size - ranks[k] - ranks[k + 1] for k, size in enumerate(dims))


def _image(generators):
    """Rows span the desired image. Solve (B B^t) X = B for a row basis B."""
    pivots = _eliminate(_transpose(generators))[1]
    if not pivots:
        return _scale(_identity(len(generators[0])), 0)
    basis = [list(generators[i]) for i in pivots]
    gram = _product(basis, _transpose(basis))
    reduced, cols = _eliminate([g + b for g, b in zip(gram, basis)])
    require(cols == list(range(len(basis))), "singular Gram matrix")
    return _product(_transpose(basis), [row[len(cols):] for row in reduced])


def _laplacian(down, up):
    return _sum(_product(_transpose(down), down), _product(up, _transpose(up)))


def _flatten(matrix):
    return [x for row in matrix for x in row]


def _torsion(d2):
    # Every edge occurs twice. Half the boundary of the all-ones chain
    # gives an integral cycle, and a binary cocycle separates it from im d2.
    b = [1] * len(d2[0])
    z = [sum(row) // 2 for row in d2]
    system = [list(row) + [0] for row in _transpose(d2)] + [z + [1]]
    reduced, pivots = _eliminate(system, binary=True)
    require(len(z) not in pivots, "no separating cocycle")
    a = [0] * len(z)
    for j, row in zip(pivots, reduced):
        a[j] = row[-1]
    return z, b, a


def generate(faces):
    """Emit face counts, Euler characteristic, Betti numbers and witnesses."""
    dims, boundaries, defects = _complex(faces)
    betti = _betti(dims, _ranks(boundaries))
    mod2 = _betti(dims, _ranks(boundaries, True))
    rows = [(*dims, dims[0] - dims[1] + dims[2]), betti, mod2, defects]
    for k, n in enumerate(dims):
        down, up = boundaries[k:k + 2]
        rows.append(_flatten(_laplacian(down, up)))
        exact = _image(down)
        coexact = _image(_transpose(up))
        harmonic = _sum(_identity(n), _scale(exact, -1), _scale(coexact, -1))
        for projector in (exact, coexact, harmonic):
            entries = _flatten(projector)
            den = lcm(*(x.denominator for x in entries))
            rows.append([den] + [x.numerator * (den // x.denominator) for x in entries])
    if betti != mod2:
        rows.extend(_torsion(boundaries[2]))
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def _read_matrix(r, n):
    return [[r.integer() for _ in range(n)] for _ in range(n)]


def _verify_degree(r, down, up, ranks):
    n = len(up)
    lap = _read_matrix(r, n)
    require(lap == _laplacian(down, up), "Hodge Laplacian")
    previous = []
    resolution = _scale(_identity(n), 0)
    common = 1
    for i, rank in enumerate(ranks):
        den, p = r.integer(), _read_matrix(r, n)
        flat = _flatten(p)
        require(0 < den <= 10**9 and max(map(abs, flat)) <= den
                and gcd(den, *flat) == 1, "projector encoding")
        require(all(p[j][k] == p[k][j] for j in range(n) for k in range(j)),
                "projector symmetry")
        require(_product(p, p) == _scale(p, den), "projector idempotence")
        require(sum(p[j][j] for j in range(n)) == rank * den, "projector trace")
        for other in previous:
            require(not any(map(any, _product(other, p))), "projector orthogonality")
        # Fixing all generators and matching their rank proves image equality.
        if i == 0:
            require(_product(down, p) == _scale(down, den), "exact image")
        elif i == 1:
            require(_product(p, up) == _scale(up, den), "coexact image")
        else:
            require(not any(map(any, _product(lap, p))), "harmonic kernel")
        previous.append(p)
        resolution = _sum(_scale(resolution, den), _scale(p, common))
        common *= den
    require(resolution == _scale(_identity(n), common), "resolution of identity")


def _verify_torsion(r, d1, d2):
    z = [r.integer() for _ in d2]
    b = [r.integer() for _ in d2[0]]
    a = [r.integer() for _ in d2]
    require(all(abs(x) <= 1 for x in z + b) and all(x in (0, 1) for x in a),
            "torsion encoding")
    require(not any(_product([z], _transpose(d1))[0]), "integral cycle")
    require(_product([b], _transpose(d2))[0] == [2 * x for x in z], "double boundary")
    require(all(x % 2 == 0 for x in _product([a], d2)[0]), "binary cocycle")
    require(sum(x * y for x, y in zip(a, z)) % 2 == 1, "binary pairing")


def verify(faces, r):
    """Verify a certificate by image, trace and kernel identities."""
    dims, boundaries, defects = _complex(faces)
    chi = dims[0] - dims[1] + dims[2]
    require(tuple(r.integer() for _ in range(4)) == (*dims, chi), "Euler data")
    ranks = _ranks(boundaries)
    betti = _betti(dims, ranks)
    mod2 = _betti(dims, _ranks(boundaries, True))
    for expected in (betti, mod2):
        require(tuple(r.integer() for _ in range(3)) == expected, "Betti data")
        require(expected[0] - expected[1] + expected[2] == chi, "Euler-Poincare")
    require(tuple(r.rational() for _ in defects) == defects, "angle defects")
    require(sum(defects) == chi, "Gauss-Bonnet")
    for k in range(3):
        _verify_degree(r, boundaries[k], boundaries[k + 1],
                       (ranks[k], ranks[k + 1], betti[k]))
    if betti != mod2:
        _verify_torsion(r, boundaries[1], boundaries[2])
    return betti + mod2
