"""Exact Gram certificates and induced-type projections for extremal inequalities."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product


def _ldl(a):
    """Return the diagonal of a checked, unpivoted rational LDL^T factorization."""
    n = len(a)
    if any(a[i][j] != a[j][i] for i in range(n) for j in range(i)):
        raise ValueError("asymmetric Gram matrix")
    lower = [[Q(i == j) for j in range(n)] for i in range(n)]
    diag = []
    for j in range(n):
        residual = [a[i][j] - sum(lower[i][k] * diag[k] * lower[j][k]
                                  for k in range(j)) for i in range(j, n)]
        pivot = residual[0]
        if pivot < 0:
            raise ValueError("negative Gram pivot")
        diag.append(pivot)
        for i in range(j + 1, n):
            if pivot:
                lower[i][j] = residual[i - j] / pivot
            elif residual[i - j]:
                raise ValueError("nonzero off-diagonal at zero pivot")
    for i, j in product(range(n), repeat=2):
        entry = sum(lower[i][k] * diag[k] * lower[j][k] for k in range(n))
        if a[i][j] != entry:
            raise ValueError("LDL reconstruction")
    return diag


def _pairs(values):
    return tuple(x for q in values for x in (q.numerator, q.denominator))


def _matrices(cert):
    # Denominator followed by the rows of the symmetric integer numerator.
    specs = [
        (2, ((1, -1), (-1, 1))),
        (1, ((0, 0, 0, 0), (0, 1, -1, 0), (0, -1, 1, 0), (0, 0, 0, 0))),
        (6, ((4, -2), (-2, 1))),
        (4, ((0, 0, 0, 0), (0, 1, 1, -2), (0, 1, 1, -2), (0, -2, -2, 4))),
    ]
    matrices = []
    for ident, (denom, rows) in enumerate(specs, 1):
        _, n, d, *entries = cert.row("gram", ident, len(rows), denom,
                                    *(x for row in rows for x in row))
        a = [[Q(entries[i * n + j], d) for j in range(n)] for i in range(n)]
        diagonal = _ldl(a)
        cert.row("ldl", ident, *_pairs(diagonal))
        matrices.append(a)

    for ident, entries in enumerate(((1, 1, 0, 1), (0, 1, 1, 0), (1, 2, 2, 1)), 1):
        _, *values = cert.row("psd-control", ident, *entries)
        try:
            _ldl([[Q(x) for x in values[:2]], [Q(x) for x in values[2:]]])
        except ValueError:
            continue
        raise ValueError("invalid Gram control accepted")
    return matrices


def _types(n):
    """Partition all labelled masks by the action of vertex permutations."""
    edges = tuple(combinations(range(n), 2))
    orders = tuple(permutations(range(n)))
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        adj = [[0] * n for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            adj[x][y] = adj[y][x] = (mask >> i) & 1
        orbit = {sum(adj[p[u]][p[v]] << k for k, (u, v) in enumerate(edges))
                 for p in orders}
        if mask != min(orbit) or seen.intersection(orbit):
            raise ValueError("induced type orbit")
        seen.update(orbit)
        yield mask, len(orbit), adj, orders


def _coordinates(a, orders):
    # Marginal of the first three vertices of a uniform ordering.
    counts = [0] * 4
    edges = 0
    for x, y, z, *_ in orders:
        counts[a[x][y] + a[x][z] + a[y][z]] += 1
        edges += a[x][y]
    density = [Q(c, len(orders)) for c in counts]
    e = Q(edges, len(orders))
    if sum(density) != 1 or 3 * e != sum(i * d for i, d in enumerate(density)):
        raise ValueError("edge projection")
    return density, e


def _triples(cert, gram):
    types = 0
    for mask, orbit, a, orders in _types(3):
        types += 1
        d, e = _coordinates(a, orders)
        square = sum(gram[a[x][y]][a[x][z]] for x, y, z in orders) / len(orders)
        slack = d[1] / 3
        residual = Q(1, 2) - e + d[3] - square - slack
        if residual or slack < 0:
            raise ValueError("Mantel coefficient")
        cert.row("flag3", mask, orbit, *_pairs((*d, e, square, slack, residual)))
    if types != 4:
        raise ValueError("three-vertex type count")


def _quadruples(cert, goodman, vertex, edge):
    slacks = {0: 0, 1: 4, 3: 5, 7: 0, 11: 3, 12: 8,
              13: 5, 15: 4, 30: 0, 31: 0, 63: 0}
    found = set()
    for mask, orbit, a, orders in _types(4):
        found.add(mask)
        d, e = _coordinates(a, orders)
        k4 = int(mask == 63)
        matching = 0
        degree = Q(0)
        anchored = Q(0)
        difference = [Q(0), Q(0)]
        for x, y, z, w in orders:
            xy = a[x][y]
            matching += xy * a[z][w]
            degree += vertex[xy][a[x][z]]
            i = 2 * a[x][z] + a[y][z]
            j = 2 * a[x][w] + a[y][w]
            anchored += xy * edge[i][j]
            difference[xy] += goodman[i][j]
        independent = Q(matching, len(orders))
        degree /= len(orders)
        anchored /= len(orders)
        g0, g1 = (s / len(orders) for s in difference)
        g_slack = d[1] / 3
        g_res = d[3] + e - 2 * independent - g0 - g1 - g_slack
        t_slack = Q(slacks[mask], 24)
        t_res = Q(2, 3) - e + Q(3, 2) * k4 - degree - anchored - t_slack
        if g_res or t_res or min(g_slack, t_slack) < 0:
            raise ValueError("four-vertex coefficient")
        cert.row("flag4", mask, orbit, k4, *_pairs(
            (*d, e, independent, g0, g1, g_slack, g_res, degree, anchored, t_slack, t_res)))
    if found != set(slacks):
        raise ValueError("four-vertex type coverage")


def _multipartite(cert):
    # Ordered draws with replacement give homomorphism densities at finite n.
    for n in range(6, 16):
        for r in range(2, 6):
            colors = [i % r for i in range(n)]
            deg = [n - colors.count(i) for i in colors]
            edges = sum(deg)
            wedges = sum(d * d for d in deg)
            triangles = single = 0
            for x, y, z in product(colors, repeat=3):
                size = (x != y) + (y != z) + (x != z)
                triangles += size == 3
                single += size == 1
            variance = n * wedges - edges**2
            e, t = Q(edges, n**2), Q(triangles, n**3)
            gap = t - e * (2 * e - 1)
            if single or variance < 0 or gap != Q(2 * variance, n**4):
                raise ValueError("multipartite Goodman identity")
            if (gap == 0) != (n % r == 0) or (gap == 0 and e != Q(r - 1, r)):
                raise ValueError("multipartite equality")
            cert.row("goodman", n, r, edges, wedges, triangles, single, variance,
                     *_pairs((e, t, gap)))


def verify(cert):
    mantel, goodman, vertex, edge = _matrices(cert)
    _triples(cert, mantel)
    _quadruples(cert, goodman, vertex, edge)
    _multipartite(cert)
