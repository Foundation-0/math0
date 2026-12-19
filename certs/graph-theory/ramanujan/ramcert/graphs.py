"""Deterministic constructions of undirected simple graphs.

A graph is a tuple of nonnegative integers. Bit j of row i is A[i,j].
Vertices start at zero. Signings use the edge order returned by edges().
"""

from itertools import combinations, product
from math import isqrt


def from_edges(n, edges):
    """Build a graph, rejecting loops, repeated edges and invalid vertices."""
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive vertex count")
    rows = [0] * n
    for i, j in edges:
        if type(i) is not int or type(j) is not int or not (0 <= i < n and 0 <= j < n):
            raise ValueError("invalid endpoint")
        if i == j or rows[i] & (1 << j):
            raise ValueError("loop or duplicate edge")
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def _bits(row):
    if row < 0:
        raise ValueError("negative bitmask")
    while row:
        bit = row & -row
        yield bit.bit_length() - 1
        row ^= bit


def edges(g):
    """Yield each edge (i, j) once, i < j, in lexicographic order."""
    for i, row in enumerate(g):
        for j in _bits(row >> (i + 1)):
            yield i, i + 1 + j


def check_simple(g):
    """Check the representation and undirected simple graph conditions."""
    if type(g) is not tuple or not g or any(type(row) is not int for row in g):
        raise ValueError("expected a nonempty tuple of integer rows")
    for i, row in enumerate(g):
        if row < 0 or row >> len(g) or row & (1 << i):
            raise ValueError("invalid adjacency row")
        if any(not (g[j] & (1 << i)) for j in _bits(row)):
            raise ValueError("asymmetric adjacency")


def validate(g):
    """Return the common degree. Components and isolated vertices are allowed."""
    check_simple(g)
    d = g[0].bit_count()
    if any(row.bit_count() != d for row in g):
        raise ValueError("irregular graph")
    return d


def complete(n):
    return from_edges(n, combinations(range(n), 2))


def biclique(d):
    return from_edges(2 * d, product(range(d), range(d, 2 * d)))


def _disjoint(sets):
    return ((i, j) for i, j in combinations(range(len(sets)), 2)
            if not sets[i] & sets[j])


def petersen():
    """Kneser graph on pairs of a five-set."""
    pairs = [sum(1 << i for i in pair) for pair in combinations(range(5), 2)]
    return from_edges(10, _disjoint(pairs))


def _fano_lines():
    # Points are the nonzero vectors of F_2^3. Three distinct points
    # lie on a line precisely when they sum to zero.
    return [sum(1 << (i - 1) for i in (a, b, c))
            for a, b, c in combinations(range(1, 8), 3) if a ^ b ^ c == 0]


def heawood():
    """Point-line incidence graph of the Fano plane."""
    return from_edges(14, ((i, j) for j, line in enumerate(_fano_lines(), 7)
                           for i in _bits(line)))


def coxeter():
    """Disjoint triangles of the Fano plane."""
    lines = _fano_lines()
    triangles = [mask for mask in range(128) if mask.bit_count() == 3 and mask not in lines]
    return from_edges(28, _disjoint(triangles))


def hoffman_singleton():
    """Five pentagons, five pentagrams and affine incidence over F_5."""
    def links():
        for a, b in product(range(5), repeat=2):
            v = 5 * a + b
            yield v, 5 * a + (b + 1) % 5
            yield 25 + v, 25 + 5 * a + (b + 2) % 5
            for c in range(5):
                yield v, 25 + 5 * c + (b + a * c) % 5

    return from_edges(50, links())


def _witt_blocks():
    """Derive S(3,6,22) by fixing coordinates 22 and 23 in Golay octads."""
    generator = sum(1 << i for i in (11, 9, 7, 6, 5, 1, 0))
    blocks = []
    for message in range(1 << 12):
        word = 0
        for i in _bits(message):
            word ^= generator << i
        # The parity coordinate 23 extends a word of weight seven to eight.
        if word.bit_count() == 7 and word & (1 << 22):
            blocks.append(word ^ (1 << 22))
    return blocks


def higman_sims():
    """One distinguished vertex, 22 points and 77 blocks of S(3,6,22)."""
    blocks = _witt_blocks()

    def links():
        for i in range(22):
            yield i, 22
        for j, block in enumerate(blocks, 23):
            for i in _bits(block):
                yield i, j
        for i, j in _disjoint(blocks):
            yield 23 + i, 23 + j

    return from_edges(100, links())


def _prime(p):
    return type(p) is int and p >= 2 and all(p % a for a in range(2, isqrt(p) + 1))


def paley(q):
    """Paley graph over a prime field of order 1 modulo 4."""
    if not _prime(q) or q % 4 != 1:
        raise ValueError("expected a prime q = 1 mod 4")
    squares = {i * i % q for i in range(1, q)}
    return from_edges(q, ((i, j) for i, j in combinations(range(q), 2)
                          if j - i in squares))


def _projective(matrix, q):
    """Choose the representative whose first nonzero entry is 1."""
    first = next(x % q for x in matrix if x % q)
    scale = pow(first, -1, q)
    return tuple(scale * x % q for x in matrix)


def _lps_generators(p, q):
    # i = [[0,1],[-1,0]], j = [[r,s],[s,-r]], k = ij.
    # The relation r^2 + s^2 = -1 splits the quaternions for every odd q.
    r, s = next((r, s) for r, s in product(range(q), repeat=2)
                if (r*r + s*s + 1) % q == 0)
    limit = 2 * isqrt(p // 4)
    even = range(-limit, limit + 1, 2)
    for a in range(1, isqrt(p) + 1, 2):
        for b, c in product(even, repeat=2):
            rem = p - a*a - b*b - c*c
            if rem < 0:
                continue
            root = isqrt(rem)
            if root % 2 or root * root != rem:
                continue
            for d in ((root, -root) if root else (0,)):
                u, v = r*c + s*d, s*c - r*d
                yield _projective((a + u, b + v, -b + v, a - u), q)


def lps(p, q):
    """Construct an LPS Cayley graph in PGL(2,q) or its index-two subgroup.

    Require p = 1 mod 4 and a distinct odd prime q. Check simplicity and
    generation directly, including when q is small compared with p.
    """
    if not _prime(p) or p % 4 != 1 or not _prime(q) or q == 2 or p == q:
        raise ValueError("expected distinct primes p = 1 mod 4 and q odd")
    order = q * (q*q - 1)
    if pow(p, (q - 1) // 2, q) == 1:
        order //= 2  # Square determinant gives PSL(2,q).
    identity = (1, 0, 0, 1)
    generators = tuple(_lps_generators(p, q))
    if len(generators) != p + 1 or len(set(generators)) != p + 1 or identity in generators:
        raise ValueError("the projected generators do not give a simple graph")

    # Enumerate the generated subgroup by right multiplication from I.
    index = {identity: 0}
    queue = [identity]
    rows = []
    for a, b, c, d in queue:
        row = 0
        for x, y, z, w in generators:
            neighbor = _projective((a*x + b*z, a*y + b*w, c*x + d*z, c*y + d*w), q)
            if neighbor not in index:
                index[neighbor] = len(queue)
                queue.append(neighbor)
            row |= 1 << index[neighbor]
        rows.append(row)
    g = tuple(rows)
    if len(g) != order or validate(g) != p + 1:
        raise ValueError("failed Cayley order or degree check")
    return g


def lift_bases():
    for n in (4, 5, 6):
        yield f"K{n}", complete(n)
    for d in (3, 4):
        yield f"K{d}_{d}", biclique(d)
    yield "Petersen", petersen()
    yield "Heawood", heawood()


def families():
    yield from lift_bases()
    yield "K7", complete(7)
    yield "K8", complete(8)
    yield "K5_5", biclique(5)
    yield "Coxeter", coxeter()
    yield "HoffmanSingleton", hoffman_singleton()
    yield "HigmanSims", higman_sims()
    for q in (5, 13, 17, 29, 37, 41):
        yield f"P{q}", paley(q)
    for p, q in ((5, 3), (13, 5), (17, 5), (29, 7)):
        yield f"LPS{p}_{q}", lps(p, q)
