"""Exact cochain operations and generation of the simplicial certificates."""

import argparse
import json
from fractions import Fraction as Q
from itertools import chain


def transpose(rows, ncols):
    # Preserve the shape when the domain consists of zero simplices.
    return [list(col) for col in zip(*rows, strict=True)] if rows else [[] for _ in range(ncols)]


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True) if x and y), Q(0))


def apply(matrix, vector):
    return [dot(row, vector) for row in matrix]


def scale(diagonal, vector):
    return [x * y for x, y in zip(diagonal, vector, strict=True)]


def gram(rows, diagonal):
    return [apply(rows, scale(diagonal, row)) for row in rows]


def eliminate(rows, width, rhs):
    """Gauss-Jordan over Q. Return one solution and a basis of the kernel."""
    aug = [[Q(x) for x in row] + [Q(b)] for row, b in zip(rows, rhs, strict=True)]
    pivots = []
    for col in range(width):
        k = len(pivots)
        i = next((i for i in range(k, len(aug)) if aug[i][col]), None)
        if i is None:
            continue
        aug[k], aug[i] = aug[i], aug[k]
        pivot = aug[k][col]
        aug[k] = [x / pivot for x in aug[k]]
        for j, row in enumerate(aug):
            if j != k and row[col]:
                factor = row[col]
                aug[j] = [x - factor * y if y else x for x, y in zip(row, aug[k], strict=True)]
        pivots.append(col)

    if any(row[-1] for row in aug[len(pivots):]):
        raise ValueError("inconsistent linear system")
    particular = [Q(0)] * width
    for i, p in enumerate(pivots):
        particular[p] = aug[i][-1]
    basis = []
    for j in range(width):
        if j not in pivots:
            vector = [Q(0)] * width
            vector[j] = Q(1)
            for i, p in enumerate(pivots):
                vector[p] = -aug[i][j]
            basis.append(vector)
    return particular, basis


def kernel(rows, width):
    return eliminate(rows, width, [0] * len(rows))[1]


def rational_vector(seq, size):
    xs = list(seq)
    if len(xs) != size or not all(isinstance(x, (Q, int)) for x in xs):
        raise ValueError(f"expected {size} rational entries")
    return list(map(Q, xs))


def around(vertices):
    return zip(vertices, vertices[1:] + vertices[:1], strict=True)


def edge(a, b):
    return (a, b) if a < b else (b, a)


class Complex:
    """Finite oriented triangles and optional graph edges, vertices numbered from 0.

    All edges, including extra edges, are oriented low to high. Flows and weights
    follow the lexicographic order in .edges. The order of each triangle matters.
    """

    def __init__(self, vertices, faces, extra_edges=()):
        self.vertices = vertices
        self.faces = [tuple(f) for f in faces]
        extra = [tuple(e) for e in extra_edges]
        if type(vertices) is not int or vertices < 1:
            raise ValueError("expected a positive vertex count")
        for size, simplices in ((2, extra), (3, self.faces)):
            seen = set()
            for simplex in simplices:
                if len(simplex) != size or len(set(simplex)) != size or any(
                    type(i) is not int or i not in range(vertices) for i in simplex
                ):
                    raise ValueError("invalid simplex")
                key = tuple(sorted(simplex))
                if key in seen:
                    raise ValueError("repeated simplex")
                seen.add(key)
        pairs = chain(extra, *(around(f) for f in self.faces))
        self.edges = sorted({edge(i, j) for i, j in pairs})
        self.index = {e: i for i, e in enumerate(self.edges)}
        self.d0 = [[int(v == b) - int(v == a) for v in range(vertices)] for a, b in self.edges]
        self.d1 = [self.circuit(f) for f in self.faces]
        self.b1 = transpose(self.d0, vertices)
        self.b2 = transpose(self.d1, len(self.edges))

    def circuit(self, path):
        """Close a vertex walk and return its integral edge chain."""
        out = [0] * len(self.edges)
        for i, j in around(path):
            out[self.index[edge(i, j)]] += 1 if i < j else -1
        return out

    def decompose(self, omega, weights=None):
        """Project a rational edge cochain. Free potential coordinates are zero."""
        m = len(self.edges)
        flow = rational_vector(omega, m)
        w = rational_vector(weights if weights is not None else [1] * m, m)
        if any(x <= 0 for x in w):
            raise ValueError("edge weights must be positive")
        inv = [1 / x for x in w]
        alpha, _ = eliminate(gram(self.b1, w), self.vertices, apply(self.b1, scale(w, flow)))
        beta, _ = eliminate(gram(self.d1, inv), len(self.faces), apply(self.d1, flow))
        g = apply(self.d0, alpha)
        c = scale(inv, apply(self.b2, beta))
        h = [x - y - z for x, y, z in zip(flow, g, c, strict=True)]
        energies = [dot(scale(w, v), v) for v in (flow, g, c, h)]
        return dict(omega=flow, alpha=alpha, beta=beta, gradient=g, coexact=c, h=h, energies=energies)

    def harmonics(self, weights):
        w = rational_vector(weights, len(self.edges))
        if any(x <= 0 for x in w):
            raise ValueError("edge weights must be positive")
        return kernel(self.d1 + [scale(w, row) for row in self.b1], len(w))


def band(lower, upper):
    """Triangulate a strip between cyclic rows with matching vertex counts."""
    for (a, b), (c, d) in zip(around(lower), around(upper), strict=True):
        yield (a, b, d)
        yield (a, d, c)


def sphere(n):
    top = list(range(1, n + 1))
    bottom = top if n == 4 else list(range(n + 1, 2 * n + 1))
    pole = bottom[-1] + 1
    faces = [(0, a, b) for a, b in around(top)]
    if top != bottom:
        faces.extend((a, c, b) for a, b, c in band(top, bottom))
    faces.extend((pole, b, a) for a, b in around(bottom))
    return Complex(pole + 1, faces)


def examples():
    yield "disk", Complex(7, [(0, a, b) for a, b in around(list(range(1, 7)))])
    tetra = [(1, 2, 3), (0, 3, 2), (0, 1, 3), (0, 2, 1)]
    yield "tetra_disk", Complex(4, tetra[1:])
    yield "octahedron", sphere(4)
    yield "icosahedron", sphere(5)
    yield "annulus", Complex(10, band(list(range(5)), list(range(5, 10))))
    yield "cycle", Complex(7, [], around(list(range(7))))
    rows = [[3 * y + x for x in range(3)] for y in range(3)]
    yield "torus", Complex(9, chain.from_iterable(band(a, b) for a, b in around(rows)))
    faces = []
    for y in range(3):
        for x in range(5):
            if y == 1 and x in (1, 3):
                continue
            a = 6 * y + x
            faces.extend([(a, a + 1, a + 7), (a, a + 7, a + 6)])
    yield "two_holes", Complex(24, faces)
    yield "figure_eight", Complex(7, [], chain(around([0, 1, 2, 3]), around([0, 4, 5, 6])))
    yield "rp2", Complex(6, [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
                             (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3)])
    yield "tetra_solid", Complex(4, tetra)


def periods(name, mesh):
    # The signed coordinate increments on the universal cover have unit
    # circulation after division by the period. A diagonal can change both.
    directions = []
    if name == "annulus":
        directions = [(5, 1)]
    if name == "torus":
        directions = [(3, 1), (3, 3)]
    result = []
    for n, stride in directions:
        loop = mesh.circuit([i * stride for i in range(n)])
        closed = []
        for a, b in mesh.edges:
            residue = (b // stride - a // stride) % n
            displacement = residue - n if residue > n // 2 else residue
            closed.append(Q(displacement, n))
        result.append(dict(loop=loop, closed=closed))
    return result


def torsion(mesh):
    gamma = mesh.circuit([0, 1, 3])
    filling, _ = eliminate(mesh.b2, len(mesh.faces), [2 * x for x in gamma])
    # With the star of 0 as tree, assign 1 exactly to the pentagon diagonals.
    parity = [int(a != 0 and b - a in (2, 3)) for a, b in mesh.edges]
    return dict(gamma=gamma, chain=filling, parity=parity)


def sample(n, salt):
    """A deterministic stream of small signed fractions."""
    state = 37 * n + salt
    values = []
    for _ in range(n):
        state = (48271 * state) % 2147483647
        values.append(Q(state % 67 - 33, 2 + (state // 67) % 11))
    return values


def strings(vector):
    return list(map(str, vector))


def stars_for(dims):
    yield [[Q(1)] * n for n in dims]
    yield [[Q(3 + (i * 7 + k) % 11, 2 + (i + k) % 5) for i in range(n)]
           for k, n in enumerate(dims)]


def basis_records(name, mesh):
    """Store only potentials. The verifier reconstructs all projector entries."""
    m = len(mesh.edges)
    for index, (_, w, _) in enumerate(stars_for((mesh.vertices, m, len(mesh.faces)))):
        columns = []
        for j in range(m):
            solution = mesh.decompose([int(i == j) for i in range(m)], w)
            columns.append([strings(solution["alpha"]), strings(solution["beta"])])
        yield dict(name=name, star=index, columns=columns)


def record(name, mesh):
    dims = mesh.vertices, len(mesh.edges), len(mesh.faces)
    v, e, f = dims
    r0 = v - len(kernel(mesh.d0, v))
    r1 = e - len(kernel(mesh.d1, e))
    solid = name == "tetra_solid"
    betti = [v - r0, e - r0 - r1, f - r1 - int(solid)]
    stokes = []
    for k, d in enumerate((mesh.d0, mesh.d1)):
        form = sample(dims[k], 5 + k)
        c = sample(dims[k + 1], 11 + k)
        stokes.append(dict(form=strings(form), chain=strings(c), value=str(dot(apply(d, form), c))))

    pairs = periods(name, mesh)
    inputs = [sample(e, s) for s in (23, 41)] + [p["closed"] for p in pairs]
    if name in ("octahedron", "icosahedron"):
        inputs.append(apply(mesh.d0, sample(v, 61)))
    stars = []
    for weights in stars_for(dims):
        basis = mesh.harmonics(weights[1])
        flows = [mesh.decompose(x, weights[1]) for x in inputs]
        stars.append(dict(weights=list(map(strings, weights)), harmonics=list(map(strings, basis)),
                          flows=[{k: strings(vec) for k, vec in flow.items()} for flow in flows]))
    result = dict(name=name, vertices=v, edges=mesh.edges, faces=mesh.faces, betti=betti,
                  stokes=stokes, stars=stars, torsion=None,
                  periods=[{k: strings(vec) for k, vec in pair.items()} for pair in pairs])
    if name == "rp2":
        result["torsion"] = {k: strings(vec) for k, vec in torsion(mesh).items()}
    if solid:
        result["cells"] = [[0, 1, 2, 3]]
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis", action="store_true", help="emit basis potentials")
    args = parser.parse_args()
    for label, mesh_ in examples():
        records = basis_records(label, mesh_) if args.basis else [record(label, mesh_)]
        for obj in records:
            print(json.dumps(obj, sort_keys=True, separators=(",", ":")))
