"""Recover characters by splitting the center of each integral group algebra."""

from itertools import permutations, product
from math import isqrt, lcm

ZERO = (0, 0)
ONE = (1, 0)


def exact(a, b):
    if not b or a % b:
        raise ValueError("expected exact division")
    return a // b


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(k, x):
    return k * x[0], k * x[1]


def total(xs):
    a = b = 0
    for c, d in xs:
        a += c
        b += d
    return a, b


class Ring:
    """Pairs represent a + b*u, with u^2 = trace*u - norm."""

    def __init__(self, code):
        self.code = code
        self.trace, self.norm = ((0, 0), (-1, 1), (1, -1), (1, 2), (0, 1))[code]
        self.discriminant = self.trace ** 2 - 4 * self.norm

    def times(self, x, y):
        a, b = x
        c, d = y
        return a*c - self.norm*b*d, a*d + b*c + self.trace*b*d

    def other(self, x):
        return x[0] + self.trace * x[1], -x[1]

    def conjugate(self, x):
        return self.other(x) if self.discriminant < 0 else x

    def divide(self, x, y):
        factor = self.other(y)
        a, b = self.times(x, factor)
        norm, imag = self.times(y, factor)
        if imag:
            raise ValueError("nonrational norm")
        return exact(a, norm), exact(b, norm)


def permutation_group(n, alternating):
    def even(p):
        return sum(x > y for j, y in enumerate(p) for x in p[:j]) % 2 == 0

    return [p for p in permutations(range(n)) if not alternating or even(p)]


def binary_actions():
    """Faithful action on the eight bit vectors, ordered by the three rows."""
    actions = []
    for rows in product(range(8), repeat=3):
        images = tuple(sum(((row & x).bit_count() & 1) << j
                           for j, row in enumerate(rows)) for x in range(8))
        if len(set(images)) == 8:
            actions.append(images)
    return actions


def table(gid):
    if gid in (2, 3):
        # Normal form x^a y^b, y^2 = x^twist.
        twist = 0 if gid == 2 else 2

        def multiply(i, j):
            b, a = divmod(i, 4)
            d, c = divmod(j, 4)
            return (a + (-1)**b * c + twist*b*d) % 4 + 4 * (b ^ d)

        return tuple(tuple(multiply(i, j) for j in range(8)) for i in range(8))
    if gid == 9:
        return tuple(tuple((i + j) % 4 for j in range(4)) for i in range(4))
    if gid == 8:
        elements = binary_actions()
    else:
        n = {1: 3, 4: 4, 5: 4, 6: 5, 7: 5}[gid]
        elements = permutation_group(n, gid in (4, 6))
    index = {p: i for i, p in enumerate(elements)}
    return tuple(tuple(index[tuple(a[x] for x in b)] for b in elements)
                 for a in elements)


def projective_isomorphism(t):
    """Match the projective line action to GL(3,2) by extending two generators."""
    def fraction(x, y):
        return (x * pow(y, -1, 7)) % 7 if y % 7 else 7

    # Equal permutations identify the two lifts in SL(2,7). Insertion order
    # retains the lexicographically first lift as the canonical representative.
    actions = {}
    for a, b, c, d in product(range(7), repeat=4):
        if (a*d - b*c) % 7 == 1:
            perm = tuple(fraction(a*x+b, c*x+d) for x in range(7)) + (fraction(a, c),)
            actions[perm] = actions.get(perm, 0) + 1
    if len(actions) != len(t) or set(actions.values()) != {2}:
        raise ValueError("projective lifts")
    generators = ((7, 6, 3, 2, 5, 4, 1, 0), (1, 2, 3, 4, 5, 6, 0, 7))
    mapping = [tuple(range(8))]
    index = {mapping[0]: 0}
    for p in mapping:
        for i, s in zip((1, 33), generators):
            q = tuple(p[x] for x in s)
            j = t[index[p]][i]
            if q not in index:
                mapping.append(q)
                index[q] = j
            if index[q] != j:
                raise ValueError("inconsistent generator images")
    if index.keys() != actions.keys() or set(index.values()) != set(range(len(t))):
        raise ValueError("projective bijection")
    for p, q in product(actions, repeat=2):
        if index[tuple(p[x] for x in q)] != t[index[p]][index[q]]:
            raise ValueError("projective homomorphism")
    return [index[p] for p in actions]


def conjugacy(t, order):
    all_g = tuple(range(order))
    if len(t) != order or t[0] != all_g:
        raise ValueError("order or left identity")
    inverse = []
    for i, row in enumerate(t):
        if row[0] != i or sorted(row) != list(all_g) or t[row.index(0)][i] != 0:
            raise ValueError("right identity, Latin row or inverse")
        inverse.append(row.index(0))
        for j in all_g:
            if tuple(map(row.__getitem__, t[j])) != t[row[j]]:
                raise ValueError("associativity")
    unseen = set(all_g)
    classes = []
    while unseen:
        x = min(unseen)
        orbit = {t[t[g][x]][inverse[g]] for g in all_g}
        if not orbit <= unseen:
            raise ValueError("conjugacy orbits overlap")
        classes.append(tuple(sorted(orbit)))
        unseen -= orbit
    classes.sort(key=lambda c: (len(c), c[0]))
    center = sum(all(t[g][h] == t[h][g] for h in all_g) for g in all_g)
    if center != sum(len(c) == 1 for c in classes):
        raise ValueError("center size")
    return classes, center


def check_simple(sizes):
    # A normal subgroup must be a union of classes and contain the identity.
    possible = {1}
    for size in sizes[1:]:
        possible |= {n + size for n in possible}
    order = sum(sizes)
    if any(order % n == 0 and 1 < n < order for n in possible):
        raise ValueError("class sizes do not exclude a proper normal subgroup")


def structure(t, classes):
    """Count products hitting each individual target in the class."""
    def coefficients(left, right):
        counts = [0] * len(t)
        for x in left:
            for y in right:
                counts[t[x][y]] += 1
        if any(counts[z] != counts[c[0]] for c in classes for z in c):
            raise ValueError("noncentral class sum")
        return tuple(counts[c[0]] for c in classes)

    return [[coefficients(a, b) for b in classes] for a in classes]


def charpoly(matrix):
    """Monic coefficients (highest first) by Faddeev-LeVerrier."""
    indices = range(len(matrix))
    b = [[int(i == j) for j in indices] for i in indices]
    result = [1]
    for k in indices:
        b = [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
             for row in matrix]
        c = exact(-sum(b[i][i] for i in indices), k + 1)
        result.append(c)
        for i in indices:
            b[i][i] += c
    return result


def simple_roots(poly, bound, ring):
    """Each example has at most one pair of nonrational central characters."""
    roots = []
    for x in range(-bound, bound + 1):
        quotient = [1]
        for c in poly[1:]:
            quotient.append(c + x * quotient[-1])
        if quotient[-1] == 0:
            poly = quotient[:-1]
            roots.append((x, 0))
            if len(poly) == 1:
                return roots
    if len(poly) == 3 and ring.code:
        _, b, c = poly
        square = exact(b*b - 4*c, ring.discriminant)
        if square > 0 and isqrt(square)**2 == square:
            y = isqrt(square)
            x = exact(-b - ring.trace*y, 2)
            return roots + [(x, y), ring.other((x, y))]
    return None


def characters(constants, sizes, ring):
    """Find one central element with simple spectrum and project onto each root."""
    ids = range(len(sizes))
    for power in range(1, len(sizes) + 1):
        weights = [i**power for i in ids]
        # The matrix acts on row vectors of class-sum coefficients.
        matrix = [[sum(weights[k]*constants[k][i][j] for k in ids)
                   for j in ids] for i in ids]
        poly = charpoly(matrix)
        bound = sum(s*w for s, w in zip(sizes, weights))
        roots = simple_roots(poly, bound, ring)
        if roots is not None:
            break
    else:
        raise ValueError("no separating central element")

    rows = []
    for root in roots:
        # Horner evaluation of P(X)/(X-root) at the central element.
        q = ONE
        v = [ONE] + [ZERO] * (len(sizes) - 1)
        derivative = ONE
        for c in poly[1:-1]:
            q = plus((c, 0), ring.times(root, q))
            derivative = plus(ring.times(root, derivative), q)
            v = [total(scale(k, x) for k, x in zip(col, v)) for col in zip(*matrix)]
            v[0] = plus(v[0], q)
        if plus((poly[-1], 0), ring.times(root, q)) != ZERO:
            raise ValueError("central eigenvalue")
        # v/P'(root) is the primitive idempotent with coefficient
        # d*conjugate(chi(g))/|G| on g.
        square, b = ring.divide(scale(sum(sizes), v[0]), derivative)
        if b or square < 1 or isqrt(square)**2 != square:
            raise ValueError("primitive idempotent norm")
        degree = isqrt(square)
        rows.append(tuple(ring.conjugate(ring.divide(scale(degree, x), v[0]))
                          for x in v))
    rows.sort(reverse=True)
    rows.sort(key=lambda row: row[0])
    return rows


def certify(rows, ring, sizes, center, constants):
    order = sum(sizes)
    ids = range(len(sizes))
    degrees = [row[0][0] for row in rows]
    if len(rows) != len(sizes) or sum(d*d for d in degrees) != order:
        raise ValueError("sum of squares")
    for i, d in enumerate(degrees):
        if d < 1 or rows[i][0][1] or order % d or exact(order, center) % d:
            raise ValueError("degree or center index")
    conj = [tuple(map(ring.conjugate, row)) for row in rows]
    times = ring.times
    for i, j in product(ids, repeat=2):
        row = total(scale(sizes[k], times(rows[i][k], conj[j][k])) for k in ids)
        if row != (order * (i == j), 0):
            raise ValueError("row orthogonality")
        col = total(times(rows[k][i], conj[k][j]) for k in ids)
        if col != (exact(order, sizes[i]) * (i == j), 0):
            raise ValueError("column orthogonality")

    denominator = lcm(*degrees)
    for a, b, c in product(ids, repeat=3):
        numerator = total(scale(denominator // degrees[i],
                                times(times(rows[i][a], rows[i][b]), conj[i][c]))
                          for i in ids)
        u, v = scale(sizes[a] * sizes[b], numerator)
        count = exact(u, order * denominator)
        if v or count < 0 or count != constants[a][b][c]:
            raise ValueError("Burnside structure constant")


def indicators(gid, rows, t, classes, squares):
    class_of = {x: j for j, c in enumerate(classes) for x in c}
    result = []
    for row in rows:
        a, b = total(row[class_of[x]] for x in squares)
        nu = exact(a, len(t))
        if b or nu not in (-1, 0, 1):
            raise ValueError("indicator range")
        result.append(nu)
    roots = squares.count(0)
    if sum(nu*r[0][0] for nu, r in zip(result, rows)) != roots:
        raise ValueError("involution formula")
    if gid == 2 and (result != [1, 1, 1, 1, 1] or roots != 6):
        raise ValueError("dihedral indicator")
    if gid == 3 and (result != [1, 1, 1, 1, -1] or roots != 2 or squares.count(2) != 6):
        raise ValueError("quaternion indicator")
    if gid in (4, 8, 9):
        complex_degrees = [row[0][0] for row, nu in zip(rows, result) if nu == 0]
        if complex_degrees != ([3, 3] if gid == 8 else [1, 1]):
            raise ValueError("complex pair")
    return result, roots


def groups(emit):
    dihedral = None
    orders = (6, 8, 8, 12, 24, 60, 120, 168, 4)
    for gid, order in enumerate(orders, 1):
        ring = Ring({4: 1, 6: 2, 8: 3, 9: 4}.get(gid, 0))
        t = table(gid)
        classes, center = conjugacy(t, order)
        sizes = list(map(len, classes))
        if gid in (6, 8):
            check_simple(sizes)
        constants = structure(t, classes)
        rows = characters(constants, sizes, ring)
        certify(rows, ring, sizes, center, constants)
        if gid == 2:
            dihedral = (sizes, rows)
        if gid == 3 and dihedral != (sizes, rows):
            raise ValueError("D8 and Q8 tables differ")
        if gid == 8 and [r[0][0] for r in rows] != [1, 3, 3, 6, 7, 8]:
            raise ValueError("GL(3,2) degrees")
        squares = [row[g] for g, row in enumerate(t)]
        fs, roots = indicators(gid, rows, t, classes, squares)

        emit("GROUP", gid, order, len(classes), center, ring.code)
        emit("GPOWER", *squares)
        for i, products in enumerate(t):
            emit("GMULT", i, *products)
        for i, orbit in enumerate(classes):
            emit("GCLASS", i, len(orbit), *orbit)
        for i, row in enumerate(rows):
            emit("GCHAR", i, *(n for pair in row for n in pair))
        for a, row in enumerate(constants):
            for b, counts in enumerate(row):
                emit("GCONST", a, b, *counts)
        emit("GFS", *fs, roots)
        if gid == 8:
            emit("GISOM", *projective_isomorphism(t))
