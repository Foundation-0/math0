"""Exact arithmetic for the integral, cone and filtration certificates."""

import argparse
import hashlib
import json
import re
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent


class Failure(ValueError):
    pass


def require(test, tag):
    if not test:
        raise Failure(tag)


def normalize(x):
    if type(x) is int or type(x) is str:
        return x
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else str(x)
    if type(x) in (list, tuple):
        return [normalize(a) for a in x]
    if type(x) is dict:
        return {k: normalize(v) for k, v in x.items()}
    raise Failure("schema")


def transpose(a):
    return list(map(list, zip(*a)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mul(a, b):
    return [[dot(x, y) for y in transpose(b)] for x in a]


def det(a):
    if not a:
        return 1
    return sum(
        (-1) ** j * x * det([r[:j] + r[j + 1 :] for r in a[1:]]) for j, x in enumerate(a[0]) if x
    )


def choose(n, k):
    z = 1
    for j in range(k):
        z = z * (n - j) // (j + 1)
    return z


def zonal(h, x, k):
    a, b = F(1), x
    for i in range(1, k):
        a, b = b, ((2 * i + h - 2) * x * b - i * a) / (i + h - 2)
    return b if k else a


def fourth(h, s):
    return s * s + 2 * s * (1 - s) / (h - 1) + 3 * (1 - s) ** 2 / ((h - 1) * (h + 1))


def hodge(g, pair):
    # Orthogonal plane projectors, calculated solely with the four-point Gram.
    c = g[0][1]
    area = 1 - c * c

    def inv(i, j):
        return [[1 / area, -g[i][j] / area], [-g[i][j] / area, 1 / area]]

    cross = [[g[i][j] for j in pair] for i in [0, 1]]
    p = mul(mul(inv(0, 1), cross), mul(inv(*pair), transpose(cross)))
    residual = det(g) if pair == (2, 3) else 0
    return residual - F(27, 28) * area**2 * (F(30, 29) - p[0][0] - p[1][1])


def four():
    out = {}
    n = 75
    spec = [-7] * 45 + [9] * 9 + [11] * 20 + [14]
    moments = [sum(x**i for x in spec) for i in range(5)]
    require(moments[:3] == [n, 0, n * 74] and sum(x > -7 for x in spec) == 30, "rank")
    t = F(moments[3], n * 74 * 73)
    v = (F(moments[4], n * 74) - 147) / (73 * 72)
    out.update(
        spectrum=spec,
        moments=moments,
        triangle=t,
        cycle=v,
        relative=F(48 * 30, 49 - 30),
        parity=73 + 73 * 72 * v - 8 * 73 * t + 15,
    )
    signs = (1, -1)

    def law(i, j, k):
        return (1 + t * (i + j + k + i * j * k) + v * (i * j + j * k + k * i)) / 8

    weights = [law(*p) for p in product(signs, repeat=3)]
    orbit = [weights[0], sum(weights[1:7]), weights[7]]
    counts = [choose(n, 4) * x for x in orbit]
    triples = choose(n, 3) * (1 - t) / 2
    require(
        min(weights) > 0
        and sum(weights) == 1
        and len(set(weights[1:7])) == 1
        and all(x.denominator == 1 for x in counts + [triples])
        and 2 * counts[1] + 4 * counts[2] == 72 * triples,
        "orbits",
    )
    out.update(weights=weights, counts=counts, negative=triples)
    primitive = [F(0)] * 3
    grams = []
    for i, j, k in product(signs, repeat=3):
        g = [
            [F(x, 7) for x in row]
            for row in [[7, 1, 1, 1], [1, 7, i, j], [1, i, 7, k], [1, j, k, 7]]
        ]
        grams.append(det(g))
        for b, pair in enumerate([(0, 1), (0, 2), (2, 3)]):
            primitive[b] += law(i, j, k) * hodge(g, pair)
    a, b, c = primitive
    eigen = [a + 146 * b + choose(73, 2) * c, a + 71 * b - 72 * c, a - 2 * b + c]
    require(min(grams + eigen) > 0, "primitive")
    out.update(gram=grams, primitive=primitive, eigen=eigen)
    for h, angles, mult in [
        (30, [F(1, 7), F(-1, 7)], [37, 37]),
        (29, [F(1, 8), F(-1, 6)], [73 * (1 + t) / 2, 73 * (1 - t) / 2]),
    ]:
        for k in range(1, 4):
            z = 1 + dot(mult, [zonal(h, x, k) for x in angles])
            require(z >= 0, "zonal")
            out[f"h{h}k{k}"] = z
        out[f"tail{h}"] = 1 - sum(mult) * max(fourth(h, x * x) for x in angles)
    mass = [(1 + i * t) / 2 for i in signs]

    def block(i, j, k):
        r, s = (F(2, 7 * (7 + z)) for z in (i, j))

        def poly(e):
            if i == j:
                return zonal(28, (F(e, 7) - r) / (1 - r), k)
            if k % 2:
                return 0  # cancels with the other sign
            return 1 if k == 0 else (28 * F(1, 49) / ((1 - r) * (1 - s)) - 1) / 27

        return (1 + i * t) / 2 * (i == j) + 72 * sum(law(i, j, e) * poly(e) for e in signs)

    for k in range(4):
        mat = [[block(i, j, k) for j in signs] for i in signs]
        if k == 0:
            mat = [[mat[i][j] - 73 * mass[i] * mass[j] for j in range(2)] for i in range(2)]
        require(mat == transpose(mat) and min(mat[0][0], mat[1][1], det(mat)) >= 0, "harmonic")
        out[f"anchor{k}"] = mat
        out[f"minor{k}"] = det(mat)
    out["tail28"] = 1 - 72 * fourth(28, F(1, 25))
    require(min(out[f"tail{h}"] for h in range(28, 31)) > 0, "tail")
    # Check the transverse support including the off-type squared angle.
    for i, j, k in product(signs, repeat=3):
        r, s = [F(2, 7 * (7 + z)) for z in (i, j)]
        require((F(k, 7) - r * (i == j)) ** 2 * 25 <= (1 - r) * (1 - s), "tail_support")
    # Subset obstruction for this same spectrum
    q = [(x + 7) * (x - 9) * (x - 11) for x in spec]
    m = [77 + 4 * x - x * x for x in spec]
    require(
        all(z >= 0 and 5 * y + 2 * z >= 0 and y * y <= 32 * y + 19 * z for y, z in zip(m, q)),
        "spectral",
    )
    lower = (9 * 75 - sum(q) + 7) // 8
    gaps = [2 * j * j - F(4, 5) * j * j + (75 - 115) * j for j in range(lower, 76)]
    require(
        min(gaps) > 0 and all((r * r - 2 * r - 3) >= 0 for r in range(-100, 101) if r % 4 == 3),
        "subset",
    )
    out.update(qtrace=sum(q), subset=lower, margin=min(gaps), qresidue=(3 * sum(q)) % 8)
    return out


def plus(*args):
    z = {}
    for a in args:
        for i, x in a.items():
            z[i] = z.get(i, 0) + x
    return {i: x for i, x in z.items() if x}


def scale(t, a):
    return {i: t * x for i, x in a.items() if t * x}


def minus(a, b):
    return plus(a, scale(-1, b))


def glennie(j, x, y, z, degree=8):
    def triple(a, b, c):
        return scale(2, minus(plus(j(j(a, b), c), j(j(c, b), a)), j(j(a, c), b)))

    def u(a, b):
        return minus(scale(2, j(a, j(a, b))), j(j(a, a), b))

    def h(a, b):
        if degree == 8:
            return minus(triple(u(a, u(b, z)), z, j(a, b)), u(a, u(b, u(z, j(a, b)))))
        return minus(
            scale(2, j(u(a, z), triple(b, u(z, j(b, b)), a))), u(a, u(z, triple(a, u(b, z), b)))
        )

    return h(x, y), h(y, x)


def words():
    def concat(a, b):
        return plus(*({i + j: x * y} for i, x in a.items() for j, y in b.items()))

    def j(a, b):
        return scale(F(1, 2), plus(concat(a, b), concat(b, a)))

    out = {}
    for d in [8, 9]:
        a, b = glennie(j, {"x": 1}, {"y": 1}, {"z": 1}, d)
        require(a == b and len(a) == 2, "special")
        out[str(d)] = a
    return out


LINES = [123, 145, 176, 246, 257, 347, 365]
OCT = {(0, i): (1, i) for i in range(8)}
for i in range(1, 8):
    OCT[i, 0], OCT[i, i] = (1, i), (-1, 0)
for line in LINES:
    i, j, k = map(int, str(line))
    for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
        OCT[a, b], OCT[b, a] = (1, c), (-1, c)


def tensor():
    # Third partials of the octonionic cubic
    g = {}

    def insert(i, j, k, t):
        for a, b, c in set(permutations((i, j, k))):
            g.setdefault((a, b), {})[c] = t

    insert(0, 1, 2, 1)
    for i in range(24):
        insert(i // 8, i + 3, i + 3, -2)
    for (i, j), (s, k) in OCT.items():
        insert(3 + i, 11 + j, 19 + k, 2 * s * (-1 if k else 1))
    return g


CUBIC = tensor()
UNIT = {0: 1, 1: 1, 2: 1}


def tr(a):
    return sum(a.get(i, 0) for i in range(3))


def cross(a, b):
    # Clear denominators once before the sparse tensor contraction.
    m, n = (lcm(*(x.denominator for x in v.values())) for v in (a, b))
    u = {i: int(x * m) for i, x in a.items()}
    v = {i: int(x * n) for i, x in b.items()}
    dual = {}
    for i, x in u.items():
        for j, y in v.items():
            for k, z in CUBIC.get((i, j), {}).items():
                dual[k] = dual.get(k, 0) + x * y * z
    return {k: F(z, m * n * (1 if k < 3 else 2)) for k, z in dual.items() if z}


def pairing(a, b):
    return sum(x * b.get(i, 0) * (1 if i < 3 else 2) for i, x in a.items())


def star(a, b):
    y = cross(a, b)
    return minus(scale(F(1, 2) * tr(y), UNIT), y)


def jordan(a, b):
    y = cross(a, b)
    return scale(F(1, 2), plus(y, scale(tr(a), b), scale(tr(b), a), scale(-tr(y), UNIT)))


TRIPS = list(combinations_with_replacement(range(7), 3))


def data(a, b, c):
    v = [UNIT, a, b, c, star(a, b), star(b, c), star(c, a)]
    pairs = {(i, j): cross(v[i], v[j]) for i, j in combinations_with_replacement(range(7), 2)}
    h, l = glennie(jordan, a, b, c)
    g = minus(h, l)
    return [pairing(pairs[i, j], v[k]) for i, j, k in TRIPS], F(pairing(g, c), 3), pairing(g, g)


def family(x, y, z, u, v, w):
    return data({0: 1, 2: -1}, {3: 1, 11: 1, 20: 1}, plus({5: x, 15: y, 25: z, 6: u, 16: v, 26: w}))


def elimination(rows):
    r = [list(x) for x in rows]
    d = 1
    i = 0
    for col in range(len(rows[0])):
        k = next((k for k in range(i, len(r)) if r[k][col]), None)
        if k is None:
            d = 0
            continue
        r[k], r[i] = r[i], r[k]
        x = r[i][col]
        d *= x * (-1 if k != i else 1)
        for j in range(i + 1, len(r)):
            if r[j][col]:
                r[j] = [b - F(r[j][col], x) * a for a, b in zip(r[i], r[j])]
        i += 1
    return i, d


LINEAR = [3, 6, 12, 5, 16, 11, 23, 44, 24]
QUAD = [18, 25, 20, 26, 46, 21, 47, 78, 27]


def systems(a, b):
    def evaluate(c, inds):
        v = [UNIT, a, b, c, star(a, b), star(b, c), star(c, a)]
        return [pairing(cross(v[i], v[j]), v[k]) for i, j, k in [TRIPS[h] for h in inds]]

    p = [evaluate({i: 1}, LINEAR) for i in [0, 1, 2, 3, 4, 11, 12, 19, 20]]

    def q(c):
        return evaluate(c, QUAD)

    pairs = [(5, 5), (5, 13), (5, 14), (5, 21), (5, 22), (13, 13), (13, 21), (13, 22), (21, 21)]
    r = [
        q({i: 1})
        if i == j
        else [x - y - z for x, y, z in zip(q({i: 1, j: 1}), q({i: 1}), q({j: 1}))]
        for i, j in pairs
    ]
    return transpose(p), transpose(r)


def split_check():
    # Real trilinear octonion product in complex coordinates, on the entire basis.
    def complex_basis(i):
        return i // 2, (i % 2 if i != 7 else 3)

    def rhs(x, y, z):
        (a, u), (b, v), (c, w) = map(complex_basis, (x, y, z))
        real = [1, 0, -1, 0]
        if not (a or b or c):
            return real[(u + v + w) % 4]
        for _ in range(3):
            if a == 0 and b == c and b:
                return -real[(u + v - w) % 4]
            a, b, c, u, v, w = b, c, a, v, w, u
        if {a, b, c} == {1, 2, 3}:
            return -(b - a) * (c - a) * (c - b) // 2 * real[(u + v + w) % 4]
        return 0

    for i, j, k in product(range(8), repeat=3):
        s, h = OCT[i, j]
        require(rhs(i, j, k) == s * (h == k) * (-1 if k else 1), "complex")
    return 8**3


def solve(a, b):
    """Cramer's rule using exact elimination, independent of the choice of signs."""
    base = elimination(a)[1]
    require(base != 0, "singular system")
    return [
        F(elimination([row[:i] + [x] + row[i + 1 :] for row, x in zip(a, b)])[1], base)
        for i in range(len(a))
    ]


def square_root(x):
    x = F(x)
    require(x >= 0, "negative norm")
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    require(y * y == x, "chart requires rational lengths")
    return y


def spectrum(t, s, n):
    # For a rationally split pencil, the common denominator clears every root.
    d = lcm(t.denominator, s.denominator, n.denominator)
    a, b, c = int(d * t), int(d**2 * s), int(d**3 * n)
    # The first critical point separates the two smallest roots. Search
    # the increasing branch on its left, including ties.
    lo = -1 - max(abs(a), abs(b), abs(c))
    hi = (a - isqrt(a * a - 3 * b)) // 3
    while lo < hi:
        m = (lo + hi) // 2
        if ((m - a) * m + b) * m < c:
            lo = m + 1
        else:
            hi = m
    require(((lo - a) * lo + b) * lo == c, "chart requires rational spectrum")
    rem = a - lo
    delta = square_root(rem**2 - 4 * (b - lo * rem))
    return [(rem + delta) / (2 * d), (rem - delta) / (2 * d), F(lo, d)]


def pencil(table):
    require(len(table) == len(TRIPS), "table length")
    d = dict(zip(TRIPS, map(F, table)))
    require(d[0, 0, 0] == 6, "unit normalization")
    roots = spectrum(d[0, 0, 1] / 2, d[0, 1, 1] / 2, d[1, 1, 1] / 6)
    if len(set(roots)) < 3:
        return None
    a = dict(enumerate(roots))
    b = {}
    for i, x in a.items():
        linear = d[1, 1, 2] - 2 * x * d[0, 1, 2] + x * x * d[0, 0, 2]
        b[i] = linear / (2 * (x - a[(i + 1) % 3]) * (x - a[(i + 2) % 3]))
    ab = star(a, b)
    rhs = [
        (pairing(cross(y, z), z) - d[key]) / 2
        for y, z, key in ((UNIT, b, (0, 2, 2)), (a, b, (1, 2, 2)), (UNIT, ab, (0, 4, 4)))
    ]
    norms = solve([[x**j for x in roots] for j in range(3)], rhs)
    stu = (d[2, 2, 2] / 6 - b[0] * b[1] * b[2] + dot(b.values(), norms)) / 2
    if norms[0] * norms[1] * norms[2] == stu**2:
        return None
    # Rotate the chart so any nonsquare slot norm comes last.
    for i, value in enumerate(norms):
        if isqrt(value.numerator * value.denominator) ** 2 != value.numerator * value.denominator:
            order = [(i + k) % 3 for k in (1, 2, 3)]
            a, b = (dict(enumerate(row[j] for j in order)) for row in (a, b))
            norms = [norms[j] for j in order]
            break
    b[3], b[11] = map(square_root, norms[:2])
    b[19] = stu / (b[3] * b[11])
    b[20] = square_root(norms[2] - b[19] ** 2)
    return a, b


def recovered(table):
    pair = pencil(table)
    if pair is None:
        return 0
    a, b = pair
    h = (a[0] - a[1]) * (a[1] - a[2]) * (a[0] - a[2]) * b[3] * b[11] * b[20]
    l, r = systems(a, b)
    scalar = solve(l, [table[i] for i in LINEAR])
    coords = [0, 1, 2, 3, 4, 11, 12, 19, 20]
    c = dict(zip(coords, scalar))
    base = data(a, b, c)[0]
    g = solve(r, [table[i] - base[i] for i in QUAD])
    # Real determinant of the 3 by 3 complex Hermitian Gram matrix.
    x, u, v, w, z, y, s, t, m = g
    dg = (
        x * y * m
        - x * (s * s + t * t)
        - y * (w * w + z * z)
        - m * (u * u + v * v)
        + 2 * ((u * s - v * t) * w + (u * t + v * s) * z)
    )
    mixed = (
        x * c[0]
        + y * c[1]
        + m * c[2]
        + 2 * (c[3] * s + c[4] * t + c[11] * w - c[12] * z + c[19] * u + c[20] * v)
    )
    real = (F(base[64] - table[64], 6) - mixed) / 2
    return 4 * h * h * (dg - real * real)


def rotate(x, turn):
    # Conjugation by I - 2ww^t/(w^tw), then a cyclic triality action.
    w = (1, 2, 2) if turn % 2 else (2, -2, 1)
    r = [[int(i == j) - F(2 * u * v, dot(w, w)) for j, v in enumerate(w)] for i, u in enumerate(w)]
    ans = {}
    for k in range(8):
        m = diagonal([x.get(i, 0) if k == 0 else 0 for i in range(3)])
        for i in range(3):
            j, l = (i + 1) % 3, (i + 2) % 3
            m[j][l] = x.get(3 + 8 * i + k, 0)
            m[l][j] = (-1 if k else 1) * m[j][l]
        y = mul(mul(r, m), transpose(r))
        if not k:
            ans.update({i: y[i][i] for i in range(3)})
        for i in range(3):
            ans[3 + 8 * i + k] = y[(i + 1) % 3][(i + 2) % 3]

    def times(u, v):
        z = [0] * 8
        for i, j in product(range(8), repeat=2):
            sign, k = OCT[i, j]
            z[k] += sign * u[i] * v[j]
        return z

    unit = [F(3 if i == turn % 8 else 1, 4) for i in range(8)]
    bar = [unit[0]] + [-v for v in unit[1:]]
    starts = [3 + 8 * ((turn + i) % 3) for i in range(3)]
    p, q, z = [[ans[j + i] for i in range(8)] for j in starts]
    for j, block in zip(starts, (times(unit, p), times(q, unit), times(times(bar, z), bar))):
        ans.update(enumerate(block, j))
    return plus(ans)


def stress():
    out = {}
    a = {0: 5, 1: 2, 2: -1}
    b = {0: 2, 1: 3, 2: -1, 3: 2, 11: 3, 19: -4, 20: 1}
    for j in range(4):
        c = {k: F(((k + 2) ** (j + 2) + 3 * k) % 17 - 8, k % 3 + 1) for k in range(27)}
        d, q, _ = data(a, b, c)
        computed = recovered(d)
        require(q * q == computed and q != 0, "dense reconstruction")
        out[str(j)] = [list(c.values()), q, computed]

    def trial(x, y, z, j, regular):
        d, q, norm = data(x, y, z)
        moved = [rotate(t, j) for t in (x, y, z)]
        table, signed, size = data(*moved)
        require((table, signed, size) == (d, q, norm), "triality")
        require((pencil(table) is not None) == regular, "pencil stratum")
        require(recovered(table) == q**2 and (regular or q == 0), "rotated recovery")
        return q

    c = {i: F((5 * i + 1) % 23 - 11 or 1, 7) for i in range(27)}
    for j, order in enumerate(permutations((5, 2, -1))):
        x = scale(F(j + 1, 3), dict(enumerate(order)))
        y = scale(F(j + 2, 5), {**b, 19: j - 2, 20: j + 1})
        z = {**c, 5: F(j + 2, 3), 15: F(-j - 1, 2)}
        require(trial(x, y, z, j, True) != 0, "regular witness")
    singular = [
        (dict(enumerate(row)), b)
        for row in [(1, 1, 3), (1, 3, 1), (3, 1, 1), (2, 2, 2), (0, 0, 0), (1, 0, 0)]
    ]
    for drop in [(3,), (11,), (19, 20), (20,), (3, 11, 19, 20)]:
        singular.append((a, {k: v for k, v in b.items() if k not in drop}))
    for j, (x, y) in enumerate(singular):
        trial(x, y, c, j, False)
    for j, z in enumerate([UNIT, {5: 2, 13: 3}, {5: 1, 15: 2, 21: 3}]):
        require(trial(a, b, z, j, True) == 0, "degenerate volume")
    return out


def collision_square(d033, d036, d066, d333):
    x, z = F(-d066 - d036, 4), F(-d066 + d036, 4)
    y = F(d066 - d033, 2)
    return 16 * (x * y * z - F(d333, 12) ** 2)


def albert():
    out = {
        "dense": stress(),
        "lines": LINES,
        "split": split_check(),
        "linear": LINEAR,
        "quadratic": QUAD,
    }
    for name, inds in [("L", LINEAR), ("H", QUAD)]:
        degrees = [
            [sum(i in s for i in TRIPS[h]) for h in inds] for s in [(1, 4, 6), (2, 4, 5), (3, 5, 6)]
        ]
        require(
            [sum(x) for x in degrees[:2]] == [9, 9]
            and set(degrees[2]) == {1 if name == "L" else 2},
            "bidegree",
        )
        out[name + "degrees"] = degrees
    cases = [
        (1, 1, 0, 1, 1, 0, -1),
        (2, 3, 4, 5, 2, 3, 5),
        (1, 1, 0, 0, 1, 0, -1),
        (0, 1, 1, 1, 1, 0, -1),
        (1, 0, 1, 1, 1, 0, -1),
        (1, 1, 1, 1, 1, 1, -1),
        (1, 1, 1, 1, 1, 0, 0),
        (1, 1, 1, 1, 1, 0, 1),
    ]
    for idx, (s, t, u, v, x, y, z) in enumerate(cases):
        a = {0: x, 1: y, 2: z}
        b = {3: s, 11: t, 19: u, 20: v, 0: 2, 1: 3, 2: 4}
        h = (x - y) * (y - z) * (x - z) * s * t * v
        l, r = systems(a, b)
        if idx == 0:
            out.update(L=l, H=r)
        k, d = elimination(l)
        j, e = elimination(r)
        q = data(a, b, {5: 1, 15: 1, 26: 1})[1]
        require(
            (d, e, q) == (-512 * h**3, -8192 * h**3, -2 * h) and (h != 0 or max(k, j) <= 6),
            "reconstruction",
        )
        out[f"chart{idx}"] = [s, t, u, v, x, y, z, h, k, j, d, e, q]
    dp, qp, gp = family(1, 1, 1, 1, 0, 0)
    dm, qm, gm = family(1, 1, 1, -1, 0, 0)
    require(dp == dm and qp == -qm == 4 and gp == gm, "sign")
    require(
        recovered(dp) == collision_square(*(dp[i] for i in (18, 21, 27, 64))) == qp**2,
        "collision sign",
    )
    cal = {0: 2, 1: 3, 2: 4, 3: 1, 11: 1, 20: 1}
    require(data({0: 1, 2: -1}, cal, {5: 1, 15: 1, 25: 1})[1] == 0, "real_volume")
    out.update(dataset=dp, sign=[qp, qm], norm=gp)
    # All degree <=3 coefficients on the affine collision space.
    grid = []
    for u, v, w in product(range(4), repeat=3):
        if u + v + w > 3:
            continue
        d, q, g = family(1, 1, 1, u, v, w)
        a, b, c = 1 + u * u, 1 + v * v, 1 + w * w
        require(
            [d[i] for i in [18, 21, 27, 64]]
            == [-2 * (a + b + c), 2 * (c - a), -2 * (a + c), -12 * (1 - u * v + u * w + v * w)]
            and q == 4 * (u + v - w + u * v * w),
            "span",
        )
        require(collision_square(d[18], d[21], d[27], d[64]) == q**2, "four readings")
        grid.append([u, v, w, d[18], d[21], d[27], d[64], q])
    for u, v, w in [(F(2, 3), F(-1, 5), F(1, 2)), (F(-3, 4), F(1, 7), 2)]:
        table, q, _ = family(1, 1, 1, u, v, w)
        require(
            collision_square(*(table[i] for i in (18, 21, 27, 64))) == q * q, "rational collision"
        )
    out["grid"] = grid
    a = {3: 1, 11: 1, 20: 1}
    b = {5: 1, 15: 1, 26: 1}
    c = {0: 1, 2: -1}
    d, q, g = data(a, b, c)
    e, r, f = data({3: 1, 11: 1, 22: 1}, {4: 1, 13: 1, 20: -1}, c)
    delta = [i for i in range(84) if d[i] != e[i]]
    require(
        len(delta) == 12
        and all(max(TRIPS[i]) > 3 for i in delta)
        and [q, g, r, f] == [-4, 72, 0, 0],
        "ordinary",
    )
    out.update(ordinary=[q, g, r, f], differences=delta)
    return out


def test_points(rows):
    # Use integral probes. Each coordinate spends its
    # absolute value on the unique matching signed ray, then on the axes.
    points, expected = [], []
    for seed in range(6):
        slots = [((j + 3) * (seed + 5) + j * j) % 19 - 9 for j in range(24)]
        costs = [sum(abs(x) for j, x in enumerate(slots) if j // 8 != i) for i in range(3)]
        for side in (1, 0, -1):
            diagonal = [v + 1 + i for i, v in enumerate(costs)]
            diagonal[seed % 3] = costs[seed % 3] + side
            point = diagonal + slots
            weights = []
            for ray in rows:
                k = next((k for k in range(3, 27) if ray[k]), None)
                if k is None:
                    i = ray.index(1)
                    weights.append(point[i] - costs[i])
                else:
                    weights.append(max(0, ray[k] * point[k]))
            require([dot(weights, col) for col in transpose(rows)] == point, "ray expansion")
            require((min(weights) >= 0) == (side >= 0), "ray membership")
            points.append(point)
            expected.append(side)
    return points, expected


def facets(rows):
    from operator import add

    points, expected = test_points(rows)
    minima = [None] * len(points)
    count = 0
    for i in range(3):
        # Tabulate two independent eight-sign dot products, including the
        # diagonal term in the first. Each sum evaluates all rays and probes.
        blocks = [j for j in range(3) if j != i]

        def half(block, diagonal):
            cols = transpose(rows + points)
            sums = [cols[i] if diagonal else [0] * len(cols[0])]
            for col in cols[3 + 8 * block : 11 + 8 * block]:
                sums = [
                    [a + sign * b for a, b in zip(old, col)] for sign in (1, -1) for old in sums
                ]
            return sums

        left, right = half(blocks[0], True), half(blocks[1], False)
        seen = set()
        for mask in range(len(left) * len(right)):
            lo, hi = mask & 255, mask >> 8
            values = list(map(add, left[lo], right[hi]))
            ray_values = values[: len(rows)]
            require(min(ray_values) >= 0 and ray_values.count(0) == 34, "facet incidence")
            if mask in (0, 1, 255, 256, 21845, 43690, 49683, 65535):
                wall = [row for row, x in zip(rows, ray_values) if not x]
                require(elimination(wall)[0] == 26, "facet rank")
            for j, value in enumerate(values[len(rows) :]):
                if minima[j] is None or value < minima[j]:
                    minima[j] = value
            # The rays span, so distinct evaluation vectors certify distinct forms.
            seen.add(bytes(ray_values))
            count += 1
        require(len(seen) == 1 << (len(rows[0]) - 3 - 8), "facet coverage")
    require(minima == expected, "facet membership")
    return count


def cone():
    rays = []
    for a, b, c in product(range(3), repeat=3):
        if not 0 < a + b + c <= 2:
            continue
        base = {i: d for i, d in enumerate((a, b, c)) if d}
        # Diagonal cofactors force each of the three squared norms.
        blocks = []
        for i, n in enumerate((b * c, c * a, a * b)):
            blocks.append(
                [{}] if not n else [{3 + i * 8 + j: s} for j in range(8) for s in (1, -1)]
            )
        for x, y, z in product(*blocks):
            p = plus(base, x, y, z)
            if gcd(*p.values()) == 1 and not cross(p, p):
                rays.append(p)
    vec = lambda x: [x.get(i, 0) for i in range(27)]
    rank = elimination(list(map(vec, rays)))[0]
    periods = [24 // (12 * tr(x)) for x in rays]
    require(
        rank == 27
        and len(rays) == 51
        and periods.count(2) == 3
        and all(12 * tr(x) * r == 24 for x, r in zip(rays, periods)),
        "rays",
    )
    # Third derivative form, diagonalization by a fixed orthogonal change at I.
    basis = [{0: 1, 1: 1, 2: 1}, {0: 1, 1: -1}, {0: 1, 1: 1, 2: -2}] + [
        {j: 1} for j in range(3, 27)
    ]
    diag = [pairing(cross(UNIT, x), x) for x in basis]
    require(
        diag == [6, -2, -6] + [-2] * 24
        and all(not pairing(cross(UNIT, x), y) for x, y in combinations(basis, 2)),
        "index",
    )
    require(all(v % 2 == 0 for (i, j), z in CUBIC.items() if i == j for v in z.values()), "Wall")
    ranks = []
    for k in (1, 2, 3):
        ranks.append(
            elimination([vec(cross({i: 1 for i in range(k)}, {j: 1})) for j in range(27)])[0]
        )
    require(ranks == [10, 18, 27], "Hessian")
    normals = []
    for i in range(3):
        f = [int(i == j) for j in range(3)] + [-int(j // 8 != i) for j in range(24)]
        wall = [x for x in rays if not dot(f, vec(x))]
        require(
            min(dot(f, vec(x)) for x in rays) == 0 and elimination(list(map(vec, wall)))[0] == 26,
            "wall",
        )
        h = plus(*wall)
        require(pairing(cross(h, h), h) > 0, "big")
        normals.append([f, vec(h), pairing(cross(h, h), h)])
    cuts = [((2 * x - 2 * x**3) % 12) for x in range(12)]
    require(not any(cuts), "flopRR")
    outside = {0: 1, 1: 4, 19: 2}
    require(
        not cross(outside, outside) and gcd(*outside.values()) == 1 and tr(outside) > 2, "excluded"
    )
    return {
        "rays": list(map(vec, rays)),
        "periods": periods,
        "dimension": rank,
        "signature": diag,
        "hessians": ranks,
        "facets": facets(list(map(vec, rays))),
        "normals": normals,
        "flop": cuts,
        "outside": vec(outside),
        "degree": 12 * tr(outside),
        "trace_one": periods.count(2),
        "trace_two": periods.count(1),
    }


def valuation(n, p):
    require(n != 0, "valuation")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def smith(a):
    # Diagonalize by unimodular row and column operations.
    a = [row[:] for row in a]
    factors = []
    while a and a[0]:
        entries = [(abs(x), i, j) for i, r in enumerate(a) for j, x in enumerate(r) if x]
        if not entries:
            break
        _, i, j = min(entries)
        a[0], a[i] = a[i], a[0]
        for r in a:
            r[0], r[j] = r[j], r[0]
        p = a[0][0]
        if p < 0:
            a[0] = [-x for x in a[0]]
            p = -p
        for i, r in enumerate(a[1:], 1):
            a[i] = [x - r[0] // p * y for x, y in zip(r, a[0])]
        if any(r[0] for r in a[1:]):
            continue
        a[0][1:] = [x % p for x in a[0][1:]]
        if any(a[0][1:]):
            continue
        bad = next((r for r in a[1:] if any(x % p for x in r)), None)
        if bad:
            a[0] = [x + y for x, y in zip(a[0], bad)]
            continue
        factors.append(p)
        a = [r[1:] for r in a[1:]]
    return factors


def profile(exps, depth):
    return [sum(min(v, i) for v in exps) for i in range(depth + 1)]


def local():
    out = {}
    for p in (2, 3, 5):
        a = [[1, p, 0], [0, p, 0], [0, 0, p * p]]
        b = [[p * p, 0, 0], [0, p, p], [0, 0, 1]]
        seq = []
        for mat in (a, b, mul(b, a), mul(a, a)):
            e = [valuation(x, p) for x in smith(mat)]
            for k in range(1, 4):
                minors = [
                    det([[mat[i][j] for j in cols] for i in rows])
                    for rows in combinations(range(3), k)
                    for cols in combinations(range(3), k)
                ]
                require(min(valuation(x, p) for x in minors if x) == sum(e[:k]), "minors")
            seq.append(e)
        gaps = [
            [sum(seq[0][-k:]) + sum(seq[i][-k:]) - sum(seq[j][-k:]) for k in (1, 2, 3)]
            for i, j in [(1, 2), (0, 3)]
        ]
        require(
            min(x for gap in gaps for x in gap) >= 0 and gaps[0][0] > 0 and gaps[1][0] == 0,
            "fusion",
        )
        out[f"legs{p}"] = [a, b, seq, gaps]
        # Independent image enumeration over Z/p^n.
        for n in (1, 2):
            q = p**n
            image = {tuple(dot(r, x) % q for r in mul(b, a)) for x in product(range(q), repeat=3)}
            require(len(image) * p ** profile(seq[2], n)[-1] == q**3, "saturation")
            out[f"image{p}_{n}"] = len(image)
    # One-step interval between pL and L, full lattice of subspaces mod 2.
    space = [frozenset([0])] + [frozenset([0, i]) for i in range(1, 4)] + [frozenset(range(4))]

    def join(x, y):
        return frozenset(i ^ j for i in x for j in y)

    def val(x):
        return len(x).bit_length() - 3

    def dist(x, y):
        return 2 * val(join(x, y)) - val(x) - val(y)

    def height(x):
        return val(join(x, space[1]))

    gaps = []
    for x, y in product(space, repeat=2):
        require(
            val(x) + val(y) == val(x & y) + val(join(x, y))
            and abs(height(x) - height(y)) <= dist(x, y),
            "premodule",
        )
        gaps.append(height(x) + height(y) - height(x & y) - height(join(x, y)))
        for u, v in product(space, repeat=2):
            require(
                max(dist(x & y, u & v), dist(join(x, y), join(u, v))) <= dist(x, u) + dist(y, v),
                "contraction",
            )
    require(min(gaps) == 0 and max(gaps) == 1, "envelope")
    out["submodular"] = gaps
    # Multiplication by (1,2) and (1,-2) in the Gaussian integers
    a, b = [[1, -2], [2, 1]], [[1, 2], [-2, 1]]
    gram = mul(transpose(a), a)
    lines = [[i for i in range(5) if all(dot(row, [i, 1]) % 5 == 0 for row in m)] for m in [a, b]]
    require(gram == mul(transpose(b), b) and det(a) == det(b) == 5 and lines == [[2], [3]], "flags")
    out.update(legs=[a, b], gram=gram, kernels=lines)
    # Bost with t(x,y)=6x on powers of 2 and 3, nontrivial source and kernel.
    totals = []
    for p, w in [(2, 2), (3, 1)]:
        src = [[p, 0], [1, p * p]]
        ker = p * p
        eta = valuation(det(src), p)
        ik = valuation(ker, p)
        index = valuation(gcd(*mul([[6, 0]], src)[0]), p)
        size = valuation(6, p)
        require(ik + index == eta + size, "Bost")
        totals.append([w, ik, index, eta, size])
    out["bost"] = totals
    out["weighted"] = [sum(r[0] * x for r, x in zip(totals, col)) for col in transpose(totals)[1:]]
    for n in (1, 2, 3):
        p = 3**n
        # sigma(a+bi)=a-bi over the unramified quadratic ring at 3
        diff = {(0, (-2 * b) % p) for b in range(p)}
        zero_trace = {(a, b) for a, b in product(range(p), repeat=2) if 2 * a % p == 0}
        require(diff == zero_trace, "cocycle")
        out[f"extension{n}"] = [len(diff), p * p // len(diff), [2 * c % p for c in [0, 1, 3, 9]]]
    out["delayed"] = [[3**k, valuation(2 * 3**k, 3), 2 * 3 ** (k + 1) % (3**k)] for k in (1, 2, 3)]
    # Distinct target lattices agreeing mod p.
    a, b = [[1, 0], [0, 9]], [[1, 0], [3, 9]]
    out["deeper"] = [
        [
            len(
                {tuple(dot(r, x) % p for r in m) for x in product(range(p), repeat=2)}
                & {tuple(dot(r, x) % p for r in a) for x in product(range(p), repeat=2)}
            )
            for m in [a, b]
        ]
        for p in (3, 9)
    ]
    require(out["deeper"] == [[3, 3], [9, 3]], "deeper")
    # The ray identity on non-coordinate lines mod 3 by adapted coordinates.
    trials = 0
    for k, n, l in product(range(4), repeat=3):
        # exponents in the adapted basis, meet=max, join=min
        depth = k + n + l
        ray = [min(n, max(0, e - k)) for e in (0, depth)]
        # The congruence y = 2x modulo 3^n cuts out the non-coordinate line.
        modulus = 3**n
        count = sum((y - 2 * x) % modulus == 0 for x, y in product(range(modulus), repeat=2))
        require(count * 3 ** sum(ray) == modulus**2, "ray")
        trials += 1
    # Mixed rank and relative kernel identities for all binary two by two maps.
    samples = 0
    for a, b, c, d in product(range(2), repeat=4):

        def app(x, a=a, b=b, c=c, d=d):
            return (((x & 1) * a + (x >> 1) * b) % 2) + 2 * (((x & 1) * c + (x >> 1) * d) % 2)

        for x, y in product(space, repeat=2):
            image = frozenset(app(z) for z in x)
            pre = frozenset(z for z in x if app(z) in y)
            require(val(join(image, y)) + val(pre) == val(x) + val(y), "rank_nullity")
            samples += 1
    out["relative"] = samples
    out["ray"] = trials
    for exponents in out["legs3"][2]:
        lengths = profile(exponents, 8)
        for i, j in combinations(range(9), 2):
            price = lengths[j] - lengths[i]
            bound = len(exponents) * (j - i)
            require(0 <= price <= bound and (price == bound) == (min(exponents) >= j), "charge")
    out["charge"] = [[sum(min(b, x) for x in [0, 1, 2]), 3 * b] for b in range(4)]
    return out


def diagonal(d):
    return [[x if i == j else 0 for i in range(len(d))] for j, x in enumerate(d)]


def split_power(p, a, k):
    # Coefficients of x^k modulo all Phi_{p^j}, j=0,...,a.
    column = [1]
    for j in range(a):
        d = p**j
        e = k % (p * d)
        column.extend(
            int(e == i) - int(e >= (p - 1) * d and e % d == i % d) for i in range((p - 1) * d)
        )
    return column


def sym_action(a, m):
    # Expand images of monomials directly in the symmetric quotient.
    cols = []
    for j in range(m + 1):
        c = [1]
        for r in range(m):
            b = int(r < j)
            c = [x * a[0][b] + y * a[1][b] for x, y in zip(c + [0], [0] + c)]
        cols.append(c)
    return transpose(cols)


def integral():
    out = {}
    fact = lcm = 1
    for m in range(1, 10):
        fact *= m
        lcm = lcm * (m + 1) // gcd(lcm, m + 1)
        d = [choose(m, j) for j in range(m + 1)]
        sn = smith(diagonal(d))
        loss = lcm // (m + 1)
        require(sn[-1] == loss and all(fact % x == loss % x == 0 for x in d), "denominator")
        a = [[1, 2], [3, 5]]
        action = sym_action(a, m)
        divided = transpose(sym_action(transpose(a), m))
        require(mul(action, diagonal(d)) == mul(diagonal(d), divided), "natural")
        out[f"sym{m}"] = [d, sn, loss, [fact // x for x in d], [loss // x for x in d]]
    # Trace plus scalar quotient, and trace plus doubled traceless part.
    out["quotient"] = smith([[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 0, 0], [0, 0, 1, 0]])
    out["kernel"] = smith([[1, 0, 0, 1], [1, 0, 0, -1], [0, 2, 0, 0], [0, 0, 2, 0]])
    for p, a in [(2, 1), (2, 2), (2, 3), (3, 2), (5, 1)]:
        n = p**a
        basis = transpose([split_power(p, a, k) for k in range(n)])
        s = smith(basis)
        target = sorted(
            [p**a] + [p ** (a - j - 1) for j in range(a) for _ in range((p - 1) * p**j)]
        )
        require(s == target, "gluing")
        out[f"cyc{n}"] = [basis, s]
        # Calculate simultaneous comparison by Smith reduction from its original basis.
        for m in [2, 4]:
            rows = [
                [x * y for x in u for y in v]
                for u in diagonal([choose(m, j) for j in range(m + 1)])
                for v in basis
            ]
            ex = sorted(valuation(k, p) for k in smith(rows))
            pred = sorted(valuation(k * choose(m, j), p) for k in target for j in range(m + 1))
            require(ex == pred, "joint")
            out[f"joint{n}_{m}"] = [ex, profile(ex, a + 3)]
        for r in [1, 2, 3, 5]:
            # Psi on the product in power bases, allowing a drop in conductor.
            blocks = [1] + [(p - 1) * p**j for j in range(a)]
            op = []
            for j, d in enumerate(blocks):
                b = max(0, j - valuation(r, p))
                first = sum(blocks[:b])
                op.extend(
                    transpose(
                        [
                            split_power(p, j, r * (i - first))[-d:]
                            if first <= i < first + blocks[b]
                            else [0] * d
                            for i in range(n)
                        ]
                    )
                )
            require(
                mul(op, basis) == transpose([split_power(p, a, (k * r) % n) for k in range(n)]),
                "Adams",
            )
        out[f"psi{n}"] = op
    require(all(y % 2 == 0 for y in out["sym3"][3]) and all(y % 2 for y in out["sym3"][0]), "norm")
    out["coupled"] = [profile([1, 1], 2), profile([0, 2], 2)]
    out["idempotent"] = [F(1, 2), F(1, 2)]
    require([dot(row, out["idempotent"]) for row in out["cyc2"][0]] == [1, 0], "projector")
    out["adamsC2"] = [[1, 0], [1, 0]]
    require(mul(out["adamsC2"], out["cyc2"][0]) == [[1, 1], [1, 1]], "even")
    # Two residue field components modulo 2 collapse to their common diagonal.
    out["glueC2"] = sorted(
        {tuple(dot(row, v) % 2 for row in out["cyc2"][0]) for v in product(range(2), repeat=2)}
    )
    return out


def motives():
    out = words()
    points = [[x, y] for x, y in product(range(5), repeat=2) if (y * y - x**3 + x) % 5 == 0]
    t = 5 - len(points)
    a = [[0, -5], [1, t]]
    z = [[0, 1], [-1, 0]]
    require(mul(mul(transpose(a), z), a) == [[0, 5], [-5, 0]], "similitude")
    seq = [2, t]
    mat = diagonal([1, 1])
    for j in range(1, 9):
        mat = mul(a, mat)
        if j > 1:
            seq.append(t * seq[-1] - 5 * seq[-2])
        require(seq[j] == mat[0][0] + mat[1][1] and det(mat) == 5**j, "recurrence")
    out.update(points=points, count=len(points) + 1, trace=t, adams=seq, companion=a)
    x, y = [[1, 0], [0, 0]], [[0, 1], [1, 0]]
    twice = [[a + b for a, b in zip(u, v)] for u, v in zip(mul(x, y), mul(y, x))]
    require(any(x % 2 for row in twice for x in row), "Jordan")
    out["twice"] = twice
    # A finite projection presented on two copies of h^1.
    p = [[6, 0], [0, 0]]
    betti = [[x * y for x in row for y in v] for row in p for v in diagonal([1, 1])]
    factors = smith(p)
    realized = smith(betti)
    require(factors == [6] and realized == factors * 2, "multiplicity")
    out["projection"] = [factors, realized]
    # Genus zero, characteristic zero. Include infinity in the branch count.
    for n in [2, 3, 5]:
        for shift in [0, 2]:
            outside = (n - 1) * int(shift != 0)
            support = n + 2 if not shift else 2 * n + 1
            require(3 * n - support + outside == 2 * n - 2, "RH")
            out[f"cover{n}_{shift}"] = [outside, support, F(n, support - 3) if support > 3 else 0]
    return out


SECTIONS = (four, albert, cone, local, integral, motives)
COUNTS = {"four": 33, "albert": 23, "cone": 12, "local": 23, "integral": 35, "motives": 15}
TEXT = {
    "MANUSCRIPT.md": "c89affa32f870d1c0bb55e729c19f0e904fbe992a0c0afa80233b022c6d0ec94",
    "STUDY_REPORT.md": "22bfc94e58def23d3f936a51ffc1a8e0a5a5169c5a736f7d0c4681b85c73a430",
}


def derive():
    reference = normalize({f.__name__: f() for f in SECTIONS})
    require({k: len(v) for k, v in reference.items()} == COUNTS, "section_counts")
    return reference


def unique(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "duplicate")
    return d


def reject(token):
    raise Failure("number")


def decode(blob):
    result = json.loads(blob, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)
    return normalize(result)


def inputs():
    return (
        decode((ROOT / "grothendieck_bridge_certificates.json").read_bytes()),
        {k: (ROOT / k).read_bytes() for k in TEXT},
    )


def bind(pages, live):
    f, a, c, z, m = (live[k] for k in ("four", "albert", "cone", "integral", "motives"))
    h, _, _, dl, dh, q = a["chart0"][7:]
    coeff = (F(dl, h**3), F(dh, h**3))
    volume = F(-q, h)
    length = z["joint8_4"][1][-1]
    doubled = length * len(m["projection"][1])
    size = f["moments"][0]
    ray_count = len(c["rays"])
    wall = c["normals"][0]
    tight = sum(dot(wall[0], v) == 0 for v in c["rays"])
    tails = [f[f"tail{j}"] for j in (28, 29, 30)]
    triple = [size, *f["counts"]]
    cone_values = (ray_count, c["dimension"], c["facets"])
    for name, raw in pages.items():
        page = raw.decode("utf-8")

        def claim(label, template, *expected):
            # Each marker captures one complete displayed number in its own context.
            pattern = r"(-?[0-9]+(?:/[0-9]+)?)".join(map(re.escape, template.split("~")))
            hits = list(re.finditer(pattern, page))
            require(
                len(hits) == 1 and hits[0].groups() == tuple(map(str, expected)),
                "prose." + name + "." + label,
            )

        claim("volume", r"Q_8=~h\operatorname{Im}\det Z", volume)
        claim("singular", "If $h=0$, return zero.")
        claim(
            "lattice",
            "The count $~=~+~$ uses the integer coordinate lattice with ~ units per octonion slot.",
            ray_count,
            c["trace_one"],
            c["trace_two"],
            c["trace_two"] // 3,
        )
        claim(
            "order",
            "The Coxeter maximal order has ~ units per slot, so the same trace gate gives $~+~=~$ rays there.",
            240,
            c["trace_one"],
            240 * 3,
            c["trace_one"] + 240 * 3,
        )
        labels = ",".join("".join(map(str, TRIPS[i])) for i in (18, 21, 27, 64))
        claim("family", labels)
        claim("floor", "floor is ~.", F(f["relative"]) // 1)
        if name == "MANUSCRIPT.md":
            claim("determinants", r"\det L=~ h^3,\qquad \det H'=~ h^3.", *coeff)
            claim("readings", "There are ~ entries with repetitions.", len(a["dataset"]))
            claim(
                "conclusion",
                "This table determines $Q_8^2$ on every real triple. It does not determine the sign.",
            )
            claim("regular", r"If $h\ne0$ solve the two systems in order.")
            claim(
                "square",
                r"~h^2\left(\det(Z\bar Z^t)-(\operatorname{Re}\det Z)^2\right).",
                volume**2,
            )
            claim("sign", r"all ~ entries agree and $Q_8=\pm~$.", len(a["dataset"]), a["sign"][0])
            claim("calibration", "the determinants are $~,~$", dl, dh)
            claim("basis", "checked on all ~ basis triples.", a["split"])
            claim("profile", "lengths through depth six are $(~,~,~,~,~,~,~)$.", *z["joint8_4"][1])
            claim(
                "length",
                "The combined length ~ at order 8 and degree 4 therefore becomes ~.",
                length,
                doubled,
            )
            claim(
                "weighted",
                "kernel height, index, source height and size are $~,~,~,~$.",
                *live["local"]["weighted"],
            )
            claim("abstract", "formal size $~$.", size)
            claim("size", "At $(a,d,n)=(7,30,~)$", size)
            claim("moments", "starting at degree zero are $~,~,~,~,~$.", *f["moments"])
            claim(
                "counts",
                "unordered counts $~,~,~$ and the common triangle marginal gives $~$ negative triples.",
                *f["counts"],
                f["negative"],
            )
            claim("law", r"t=~,\qquad v=~.", f["triangle"], f["cycle"])
            for field, template in (
                ("weights", "The masses have numerators $~,~,~$ over $~$"),
                ("gram", "The three determinants are $~,~,~$ divided by $~$"),
            ):
                numbers = [F(f[field][j]) for j in (0, 1, 7)]
                common = lcm(*(x.denominator for x in numbers))
                claim(field, template, *(x * common for x in numbers), common)
            claim("constant", "The corrected constant block is $~$ times", f["anchor0"][0][0])
            claim(
                "minors",
                "determinants\n$$\n" + r"~,\qquad ~,\qquad" + "\n~.",
                *(f[f"minor{i}"] for i in (1, 2, 3)),
            )
            claim("relative", "equals $~$, whose floor", f["relative"])
            claim("frame", "There is no claim of a tight frame at ~.", size)
            claim("parity", "averages to $~>0$.", f["parity"])
            claim("residue", "necessarily ~ by trace ~.", f["qresidue"], f["qtrace"])
            claim("subset", "At least ~ vertices have", f["subset"])
            claim("bound", r"~l+2l^2-4l^2/5\le\operatorname{tr}_W M^2\le115l.", size)
            claim("primitive", "(a_0,b_0,c_0)=(~,~,~).", *f["primitive"])
            claim("eigen", "They are respectively $~,~,~$.", *f["eigen"])
            claim("tail", r"at least $m_i\,~$ using", tails[0])
            claim("tails", "give margins $~,~$.", *tails[1:])
            claim("margin", "The contradiction margin is at least ~.", f["margin"])
            claim(
                "cone",
                "at most ~ such rational rays. Their joint positive hull attains this bound numerically, has dimension ~ and has $~$ facets.",
                *cone_values,
            )
            claim("wall", "Its cube is ~ independently of signs.", wall[2])
            claim("hessians", "Hessian ranks are $~,~,~$", *c["hessians"])
            claim(
                "patterns",
                r"there are exactly $~\cdot2^{~}$ facets.",
                len(c["normals"]),
                c["trace_two"] // 3,
            )
        else:
            claim(
                "determinants",
                "From ~ readings, the two determinants $~h^3,~h^3$",
                len(a["dataset"]),
                *coeff,
            )
            claim(
                "conclusion",
                "The squared Glennie invariant follows for every compact real Albert triple, including $h=0$.",
            )
            claim("regular", "Otherwise solve both systems.")
            claim("sign", "Identical tables can have $Q_8=+~$ and $Q_8=~$.", *a["sign"])
            claim("relative", "The relative bound is $~$.", f["relative"])
            claim(
                "length",
                "The combined length ~ at order 8 and degree 4 becomes ~ on",
                length,
                doubled,
            )
            claim("depth", "length stabilizes at ~ at depth ~.", length, max(z["joint8_4"][0]))
            claim("counts", "At $(7,30,~)$ the integral orbit counts $(~,~,~)$", *triple)
            claim(
                "law",
                "give $t=~$ and $v=~$, with ~ negative triples.",
                f["triangle"],
                f["cycle"],
                f["negative"],
            )
            claim("eigen", "The primitive eigenvalues are $~,~,~$.", *f["eigen"])
            claim("tails", "for two, one and zero anchors are $~,~,~$.", *tails)
            claim("margin", "with margin ~. Actual size ~ is excluded", f["margin"], size)
            claim(
                "cone",
                "exactly ~ eligible primitive positive rank one vectors. Their hull spans dimension ~. All ~ facets allow numerical type I updates.",
                *cone_values,
            )
            claim("wall", "the ~ tight rays on each facet has cube ~.", tight, wall[2])


def compare(cert, pages, reference):
    require(cert.keys() == reference.keys(), "sections")
    for section, group in reference.items():
        require(
            type(cert[section]) is dict and cert[section].keys() == group.keys(), section + ".keys"
        )
        for key, value in group.items():
            require(cert[section][key] == value, section + "." + key)
    require(pages.keys() == TEXT.keys(), "pages")
    bind(pages, reference)
    for k, h in TEXT.items():
        require(hashlib.sha256(pages[k]).hexdigest() == h, "text." + k)


def second(cert):
    import importlib.util

    spec = importlib.util.spec_from_file_location("second", ROOT / "independent_checks.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    try:
        module.replay(cert)
    except module.Rejection as exc:
        raise Failure(str(exc)) from exc


def main():
    argparse.ArgumentParser(allow_abbrev=False).parse_args()
    cert, pages = inputs()
    compare(cert, pages, derive())
    second(cert)
    print(
        "PASS "
        + " ".join(f"{k}={n}" for k, n in COUNTS.items())
        + f" text={len(TEXT)} total={sum(COUNTS.values()) + len(TEXT)} independent=PASS"
    )


if __name__ == "__main__":
    try:
        main()
    except Failure as exc:
        raise SystemExit("FAIL " + str(exc)) from None
