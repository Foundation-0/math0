"""Exact reversible walks, bottleneck cuts, spectral witnesses and commute times."""

from fractions import Fraction as Q
from itertools import combinations
from math import lcm, prod

if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from markovcert.codec import read_q, require, same


def _check_law(values, n):
    require(len(values) == n and n > 0, "wrong law dimension")
    require(all(type(x) in (int, Q) and x >= 0 for x in values), "invalid probability")
    require(sum(values) == 1, "probabilities must sum to one")


def check_chain(P, pi, *, reversible=True):
    """Check row laws, stationarity and, by default, detailed balance."""
    n = len(P)
    _check_law(pi, n)
    for row in P:
        _check_law(row, n)
    for j in range(n):
        require(sum(pi[i] * P[i][j] for i in range(n)) == pi[j], "stationarity")
        if reversible:
            for i in range(j):
                require(pi[i] * P[i][j] == pi[j] * P[j][i], "detailed balance")


def conductance(P, pi):
    """Return (Phi, mask) with ties broken by the least mask. Exponential in n."""
    check_chain(P, pi)
    n = len(P)
    require(n >= 2 and min(pi) > 0, "need two or more positive masses")
    # Clear denominators once. Only comparisons and sums inside the scan.
    flow = [[pi[i] * p for p in row] for i, row in enumerate(P)]
    scale = lcm(*(x.denominator for row in flow for x in row))
    mass = [int(scale * p) for p in pi]
    arcs = [(1 << i, 1 << j, int(scale * x)) for i, row in enumerate(flow)
            for j, x in enumerate(row) if i != j and x]
    best, volume, witness = 2, 1, 0
    for mask in range(1, 1 << n):
        size = sum(x for i, x in enumerate(mass) if mask & (1 << i))
        if size * 2 <= scale:
            cut = sum(w for a, b, w in arcs if mask & a and not mask & b)
            if cut * volume < size * best:
                best, volume, witness = cut, size, mask
    return Q(best, volume), witness


def solve(A, b):
    """Gauss-Jordan elimination with exact pivoting and a residual check."""
    n = len(b)
    require(len(A) == n and all(len(row) == n for row in A), "non-square system")
    require(all(type(x) in (int, Q) for row in (*A, b) for x in row), "inexact input")
    M = [list(map(Q, row)) + [Q(y)] for row, y in zip(A, b)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if M[i][k]), None)
        require(pivot is not None, "singular system")
        M[k], M[pivot] = M[pivot], M[k]
        M[k] = [x / M[k][k] for x in M[k]]
        for i, row in enumerate(M):
            if i != k and row[k]:
                M[i] = [x - row[k] * y for x, y in zip(row, M[k])]
    solution = [row[-1] for row in M]
    for row, y in zip(A, b):
        require(sum(x * z for x, z in zip(row, solution)) == y, "nonzero residual")
    return solution


def hitting(P, target):
    """Solve h = 1 + P h off the target with h[target] = 0."""
    n = len(P)
    require(type(target) is int and 0 <= target < n, "unknown target")
    for row in P:
        _check_law(row, n)
    A = [[int(i == j) - (x if i != target else 0) for j, x in enumerate(row)]
         for i, row in enumerate(P)]
    return solve(A, [int(i != target) for i in range(n)])


def voltage(n, edges, u, v):
    """Solve the unit-current Laplacian system grounded at v on a simple graph."""
    require(type(n) is int and type(u) is int and type(v) is int and
            0 <= u < n and 0 <= v < n and u != v, "invalid terminals")
    lap = [[0] * n for _ in range(n)]
    for i, j in edges:
        require(type(i) is int and type(j) is int and
                0 <= i < n and 0 <= j < n and i != j and not lap[i][j], "invalid edge")
        lap[i][i] += 1
        lap[j][j] += 1
        lap[i][j] = lap[j][i] = -1
    lap[v] = [int(j == v) for j in range(n)]
    return solve(lap, [int(i == u) for i in range(n)])


# On functions modulo constants, pin the last coordinate to zero. The gap
# is the minimum of the Dirichlet form divided by the variance there.
_WIDTH = Q(1, 1 << 24)


def _shift(P, pi, t):
    return [[p * ((i == j) - P[i][j] - t * ((i == j) - q))
             for j, q in enumerate(pi[:-1])] for i, p in enumerate(pi[:-1])]


def _factor(M):
    """Return packed unit LDL^T if PSD and a nonpositive direction if not PD.

    The first nonpositive Schur pivot gives a Rayleigh vector by solving
    L^T x = e_k through that pivot. A zero pivot in a PSD Schur complement
    forces its whole row and column to vanish.
    """
    n = len(M)
    packed = [[] for _ in range(n)]
    ray = None
    for k, row in enumerate(M):
        d = row[k]
        packed[k].append(d)
        if d <= 0 and ray is None:
            ray = [Q(i == k) for i in range(n)]
            for j in reversed(range(k)):
                ray[j] = -sum(packed[i][j] * ray[i] for i in range(j + 1, k + 1))
        if d < 0 or (d == 0 and any(row[k + 1:])):
            return None, ray
        for i in range(k + 1, n):
            c = row[i] / d if d else Q(0)
            packed[i].append(c)
            for j in range(i, n):
                M[i][j] -= c * row[j]
    return packed, ray


def _spectral(P, pi):
    # Bisect on positive definiteness, then try a small rational root.
    lo, hi = Q(0), Q(2)
    while hi - lo > _WIDTH:
        t = (lo + hi) / 2
        _, ray = _factor(_shift(P, pi, t))
        if ray is None:
            lo = t
        else:
            hi = t
    candidate = hi.limit_denominator(1024)
    factor, ray = _factor(_shift(P, pi, candidate))
    if factor is not None and ray is not None:
        lo = candidate
    else:
        factor, _ = _factor(_shift(P, pi, lo))
        _, ray = _factor(_shift(P, pi, hi))
    x = ray + [Q(0)]
    mean = sum(p * z for p, z in zip(pi, x))
    variance = sum(p * (z - mean)**2 for p, z in zip(pi, x))
    energy = sum(p * a * (a - b) * w for p, a, row in zip(pi, x, P)
                 for w, b in zip(row, x))
    return {"gap_lo": str(lo), "gap_hi": str(energy / variance),
            "ldl": [list(map(str, row)) for row in factor], "ray": list(map(str, x))}


def _graphs():
    """Named unit-resistance graphs and reproducible terminal pairs."""
    yield "path", 5, [(i, i + 1) for i in range(4)], 0, 4
    yield "cycle", 6, [(i, i + 1) for i in range(5)] + [(0, 5)], 0, 3
    cliques = [(i, j) for i, j in combinations(range(8), 2) if i // 4 == j // 4]
    yield "barbell", 8, cliques + [(3, 4)], 0, 7
    cube = [(i, j) for i, j in combinations(range(8), 2) if (i ^ j) in (1, 2, 4)]
    yield "hypercube", 8, cube, 0, 7
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    pet += [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
    yield "petersen", 10, pet, 0, 2
    residues = {i * i % 13 for i in range(1, 13)}
    paley = [(i, j) for i, j in combinations(range(13), 2) if j - i in residues]
    yield "paley13", 13, paley, 0, 2


_GRAPHS = {name: (n, sorted([min(i, j), max(i, j)] for i, j in edges), u, v)
           for name, n, edges, u, v in _graphs()}


# For irrational gaps we supply q and the remaining linear factors of
# an annihilating polynomial of I-P. The verifier proves the identity.
_RELATIONS = {
    "path": ([2, -4, 1], [0, 1, 2]),
    "barbell": ([12, -19, 2], [0, Q(4, 3), Q(13, 12)]),
    "paley13": ([12, -26, 13], [0]),
}


def _graph(name):
    n, edges, u, v = _GRAPHS[name]
    adj = [[0] * n for _ in range(n)]
    for i, j in edges:
        adj[i][j] = adj[j][i] = 1
    P = [[Q(x, sum(row)) for x in row] for row in adj]
    pi = [Q(sum(row), 2 * len(edges)) for row in adj]
    phi, mask = conductance(P, pi)
    hu, hv = hitting(P, u), hitting(P, v)
    volts = voltage(n, edges, u, v)
    resistance = volts[u] - volts[v]
    commute = hu[v] + hv[u]
    require(commute == 2 * len(edges) * resistance, "commute time identity")
    spectral = _spectral(P, pi)
    lo = Q(spectral["gap_lo"])
    poly = _RELATIONS[name][0][:] if name in _RELATIONS else [lo.denominator, -lo.numerator]
    return {"kind": "graph", "gap_poly": poly, "id": name, "edges": [e[:] for e in edges],
            "P": [list(map(str, row)) for row in P], "pi": list(map(str, pi)),
            "cut": mask, "phi": str(phi), **spectral,
            "u": u, "v": v, "hit_u": list(map(str, hu)), "hit_v": list(map(str, hv)),
            "voltage": list(map(str, volts)), "resistance": str(resistance),
            "commute": str(commute), "residual": "0"}


def _obstructions():
    yield {"kind": "obstruction", "id": "bad-row",
           "P": [["1/2", "3/4"], ["1/2", "1/2"]], "row": 0, "row_sum": "5/4"}
    yield {"kind": "obstruction", "id": "kolmogorov", "pi": ["1/3"] * 3,
           "P": [["0", "3/4", "1/4"], ["1/4", "0", "3/4"], ["3/4", "1/4", "0"]],
           "cycle": [0, 1, 2], "forward": "27/64", "reverse": "1/64"}
    yield {"kind": "obstruction", "id": "period-two", "pi": ["1/4"] * 4,
           "P": [["0", "1/2", "0", "1/2"], ["1/2", "0", "1/2", "0"],
                 ["0", "1/2", "0", "1/2"], ["1/2", "0", "1/2", "0"]],
           "eigenvector": ["1", "-1", "1", "-1"], "eigenvalue": "-1"}
    yield {"kind": "obstruction", "id": "reducible", "pi": ["1/3"] * 3,
           "P": [["1", "0", "0"], ["0", "1/2", "1/2"], ["0", "1/2", "1/2"]],
           "closed": [0]}


IDS = tuple(_GRAPHS) + tuple(item["id"] for item in _obstructions())


def records():
    """Generate all named graph and obstruction certificates."""
    return [_graph(name) for name in _GRAPHS] + list(_obstructions())


def _vector(xs, n):
    require(type(xs) is list and len(xs) == n, "wrong vector shape")
    return [read_q(x) for x in xs]


def _matrix(rows, n):
    require(type(rows) is list and len(rows) == n, "wrong matrix shape")
    return [_vector(row, n) for row in rows]


def _check_cut(r, edges, degree):
    # Independent of the directed-flow scan. Compare every undirected cut
    # against the alleged minimum by integer cross multiplication.
    mask, phi = r["cut"], read_q(r["phi"])
    n = len(degree)
    require(type(mask) is int and 0 < mask < 1 << n, "invalid cut")
    pairs = [(1 << i) | (1 << j) for i, j in edges]
    for subset in range(1, 1 << n):
        volume = sum(d for i, d in enumerate(degree) if (subset >> i) & 1)
        if volume > len(edges):
            require(mask != subset, "oversized cut")
            continue
        crossing = sum(0 < (subset & pair) < pair for pair in pairs)
        slack = crossing * phi.denominator - volume * phi.numerator
        require(slack >= 0 and (slack > 0 or subset >= mask), "cut minimality or tie")
        if mask == subset:
            require(slack == 0, "claimed cut does not attain Phi")
    return phi


def _check_polynomial(r, adj, degree, lo, hi):
    """Identify the gap as an exact algebraic number in the proved interval."""
    poly = r["gap_poly"]
    if lo == hi:
        require(same(poly, [lo.denominator, -lo.numerator]), "wrong rational root")
        return
    expected, others = _RELATIONS[r["id"]]
    require(same(poly, expected), "wrong quadratic")
    a, b, c = poly
    require((a * lo + b) * lo + c > 0 > (a * hi + b) * hi + c,
            "quadratic does not isolate a root")
    require(all(t < lo or hi < t for t in others), "ambiguous gap")

    def apply(x):
        return [x[i] - sum(x[j] for j in row) / degree[i] for i, row in enumerate(adj)]

    # Apply q(T) times all (T - tI) to every basis vector, with T = I - P.
    # Every eigenvalue must therefore be a root of this product.
    for col in range(len(adj)):
        e = [Q(i == col) for i in range(len(adj))]
        y = apply(e)
        x = [a * z + b * v + c * w for z, v, w in zip(apply(y), y, e)]
        for t in others:
            x = [z - t * v for z, v in zip(apply(x), x)]
        require(not any(x), "polynomial residual")


def _check_spectrum(r, edges, adj, degree, phi):
    n, vol = len(degree), 2 * len(edges)
    lo, hi = read_q(r["gap_lo"]), read_q(r["gap_hi"])
    require(phi**2 / 2 <= lo <= hi <= 2 * phi, "Cheeger inequalities")
    require(hi - lo <= _WIDTH and (lo == hi or (lo / _WIDTH).denominator == 1),
            "gap resolution")
    _check_polynomial(r, adj, degree, lo, hi)
    # Verify the product directly, using the graph rather than P.
    packed = r["ldl"]
    require(type(packed) is list and len(packed) == n - 1, "LDL shape")
    L = [_vector(row, k + 1) for k, row in enumerate(packed)]
    D = [row[-1] for row in L]
    for i, row in enumerate(L):
        require(D[i] >= 0, "negative LDL pivot")
        row[i] = Q(1)
        for j in range(i + 1):
            require(i == j or D[j] or not row[j], "noncanonical null column")
            entry = sum(row[k] * L[j][k] * D[k] for k in range(j + 1))
            lap = degree[i] if i == j else -int(i in adj[j])
            cov = degree[i] * (vol * (i == j) - degree[j])
            require(vol**2 * entry == vol * lap - lo * cov, "LDL product")
    x = _vector(r["ray"], n)
    require(x[-1] == 0 and any(x), "invalid grounded vector")
    energy = sum((x[i] - x[j])**2 for i, j in edges)
    mean = sum(d * z for d, z in zip(degree, x)) / vol
    variance = sum(d * (z - mean)**2 for d, z in zip(degree, x))
    require(energy == hi * variance, "Rayleigh quotient")
    # Fix the scale and check the defining equations of the Schur witness.
    k = max(i for i, z in enumerate(x) if z)
    require(x[k] == 1 and (lo != hi or D.index(0) == k), "Rayleigh pivot")
    t = lo if lo == hi else lo + _WIDTH
    for i in range(k):
        flux = sum(x[i] - x[j] for j in adj[i])
        require(flux == t * degree[i] * (x[i] - mean), "Rayleigh equations")


def _check_commute(r, edges, adj, u, v):
    n = len(adj)
    hu, hv, z = (_vector(r[key], n) for key in ("hit_u", "hit_v", "voltage"))
    errors = [abs(z[v])]
    for i, neighbors in enumerate(adj):
        for h, target in ((hu, u), (hv, v)):
            rhs = 0 if i == target else 1 + sum(h[j] for j in neighbors) / len(neighbors)
            errors.append(abs(h[i] - rhs))
        current = sum(z[i] - z[j] for j in neighbors)
        errors.append(abs(current - (i == u) + (i == v)))
    require(read_q(r["residual"]) == max(errors) == 0, "hitting or voltage residual")
    resistance, commute = read_q(r["resistance"]), read_q(r["commute"])
    require(resistance == z[u] - z[v] > 0, "effective resistance")
    require(commute == hu[v] + hv[u] == 2 * len(edges) * resistance, "commute time")


def _verify_graph(r):
    require(set(r) == {"kind", "id", "edges", "P", "pi", "cut", "phi", "gap_lo",
                      "gap_hi", "ldl", "ray", "u", "v", "hit_u", "hit_v", "voltage",
                      "gap_poly", "resistance", "commute", "residual"}, "graph fields")
    n, edges, u, v = _GRAPHS[r["id"]]
    require(same([r["edges"], r["u"], r["v"]], [edges, u, v]), "wrong graph")
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    degree = list(map(len, adj))
    P, pi = _matrix(r["P"], n), _vector(r["pi"], n)
    check_chain(P, pi)
    for i, d in enumerate(degree):
        require(pi[i] * (2 * len(edges)) == d, "degree law")
        require(all(d * p == int(j in adj[i]) for j, p in enumerate(P[i])), "walk law")
    phi = _check_cut(r, edges, degree)
    _check_spectrum(r, edges, adj, degree, phi)
    _check_commute(r, edges, adj, u, v)


def _verify_obstruction(r):
    name = r["id"]
    spec = {item["id"]: item for item in _obstructions()}[name]
    require(same(spec, r), "wrong obstruction instance")
    n = len(r["P"])
    P = _matrix(r["P"], n)
    if name == "bad-row":
        require(sum(P[r["row"]]) == read_q(r["row_sum"]) != 1, "row sum")
        return
    check_chain(P, _vector(r["pi"], n), reversible=name != "kolmogorov")
    if name == "kolmogorov":
        cycle = r["cycle"]
        arcs = list(zip(cycle, cycle[1:] + cycle[:1]))
        forward = prod(P[i][j] for i, j in arcs)
        reverse = prod(P[j][i] for i, j in arcs)
        require(read_q(r["forward"]) == forward != reverse == read_q(r["reverse"]),
                "cycle products")
    elif name == "period-two":
        x = _vector(r["eigenvector"], n)
        require(any(x) and read_q(r["eigenvalue"]) == -1, "periodic witness")
        for i, row in enumerate(P):
            require(sum(p * z for p, z in zip(row, x)) == -x[i], "periodic eigenpair")
    else:
        closed = r["closed"]
        require(0 < len(closed) < n, "trivial closed set")
        for i in closed:
            require(sum(P[i][j] for j in closed) == 1, "set is not closed")


def verify(record):
    """Check a named graph or obstruction certificate, raising ValueError on failure."""
    require(type(record) is dict, "expected an object")
    try:
        if record["kind"] == "graph":
            _verify_graph(record)
        else:
            require(record["kind"] == "obstruction", "unknown kind")
            _verify_obstruction(record)
    except (KeyError, TypeError, IndexError, ZeroDivisionError) as exc:
        raise ValueError("malformed graph certificate") from exc


if __name__ == "__main__":
    for certificate in records():
        verify(certificate)
    print(f"Verified {len(IDS)} graph and obstruction certificates")
