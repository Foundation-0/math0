"""Second arithmetic route. No imports from the primary calculation."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt, lcm, prod


class Rejection(ValueError):
    pass


def check(ok, tag):
    if not ok:
        raise Rejection("independent." + tag)


def conj(a):
    return (a[0],) + tuple(-x for x in a[1:])


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cd(x, y):
    if len(x) == 1:
        return (x[0] * y[0],)
    m = len(x) // 2
    a, b, c, d = x[:m], x[m:], y[:m], y[m:]
    return add(cd(a, c), tuple(-i for i in cd(conj(d), b))) + add(cd(d, a), cd(b, conj(c)))


E = [tuple(int(i == j) for j in range(8)) for i in range(8)]
TABLE = [[cd(x, y) for y in E] for x in E]
Z = (0,) * 8


def oct_product(x, y):
    ans = [0] * 8
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    ans[i ^ j] += a * b * TABLE[i][j][i ^ j]
    return tuple(ans)


def matrix(entries):
    h = [[Z] * 3 for i in range(3)]
    for k, v in entries.items():
        if k < 3:
            h[k][k] = (v,) + (0,) * 7
        else:
            p, r = divmod(k - 3, 8)
            i, j = (p + 1) % 3, (p + 2) % 3
            h[i][j] = add(h[i][j], tuple(v * x for x in E[r]))
            h[j][i] = conj(h[i][j])
    return [entry for row in h for entry in row]


def combine(*pairs):
    return [
        tuple(sum(t * a[i][j] for t, a in pairs if a[i][j]) for j in range(8)) for i in range(9)
    ]


def jordan(a, b):
    r = [Z] * 9
    for i in range(3):
        for j in range(i, 3):
            v = Z
            for k in range(3):
                v = add(
                    v,
                    add(
                        oct_product(a[i * 3 + k], b[k * 3 + j]),
                        oct_product(b[i * 3 + k], a[k * 3 + j]),
                    ),
                )
            r[i * 3 + j] = tuple(x // 2 if type(x) is int and x % 2 == 0 else Q(x, 2) for x in v)
            r[j * 3 + i] = conj(r[i * 3 + j])
    return r


def trace(a):
    return sum(a[i][0] for i in (0, 4, 8))


def form(a, b):
    return sum(x * y for u, v in zip(a, b) for x, y in zip(u, v) if x and y)


def quad(a, b):
    return combine((2, jordan(a, jordan(a, b))), (-1, jordan(jordan(a, a), b)))


def half(a, b, c):
    d = quad(a, quad(b, c))
    e = jordan(a, b)
    return combine(
        (1, quad(combine((1, d), (1, e)), c)),
        (-1, quad(d, c)),
        (-1, quad(e, c)),
        (-1, quad(a, quad(b, quad(c, e)))),
    )


ONE = matrix({0: 1, 1: 1, 2: 1})
LABELS = ["".join(map(str, t)) for t in combinations_with_replacement(range(7), 3)]
FIRST = "003 006 016 005 025 015 045 145 046".split()
SECOND = "033 055 035 056 155 036 156 456 066".split()


def inverse(x, y):
    return combine(
        (-2, jordan(x, y)),
        (trace(x), y),
        (trace(y), x),
        (Q(form(x, y) - trace(x) * trace(y), 2), ONE),
    )


def readings(x, y, z, keys=LABELS):
    # Clear each class separately and undo all three scales after polarization.
    classes, scales = [], []
    for m in [ONE, x, y, z, inverse(x, y), inverse(y, z), inverse(z, x)]:
        factor = lcm(*(v.denominator for cell in m for v in cell))
        scales.append(factor)
        classes.append([tuple(int(factor * v) for v in cell) for cell in m])
    pairs = {}
    result = {}
    for key in keys:
        i, j, k = map(int, key)
        a, b, c = classes[i], classes[j], classes[k]
        if (i, j) not in pairs:
            pairs[i, j] = jordan(a, b)
        result[key] = Q(
            2 * form(pairs[i, j], c)
            + trace(a) * trace(b) * trace(c)
            - trace(a) * form(b, c)
            - trace(b) * form(a, c)
            - trace(c) * form(a, b),
            scales[i] * scales[j] * scales[k],
        )
    return result


def eliminate(rows, values):
    aug = [list(map(Q, r)) + [Q(y)] for r, y in zip(rows, values)]
    volume = 1
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if aug[i][j]), None)
        check(pivot is not None, "invertibility")
        if j != pivot:
            aug[j], aug[pivot] = aug[pivot], aug[j]
            volume = -volume
        h = aug[j][j]
        volume *= h
        aug[j] = [x / h for x in aug[j]]
        for i, row in enumerate(aug):
            if i != j and row[j]:
                aug[i] = [x - row[j] * y for x, y in zip(row, aug[j])]
    return [r[-1] for r in aug], volume


def rational_length(q):
    check(q >= 0, "length")
    r = Q(isqrt(q.numerator * q.denominator), q.denominator)
    check(r * r == q, "rational chart")
    return r


def diagonalize(d):
    # Rational root theorem on the primitive cubic, followed by deflation.
    t, s, c = d["001"] / 2, d["011"] / 2, d["111"] / 6
    if t * t * s * s - 4 * s**3 - 4 * t**3 * c - 27 * c * c + 18 * t * s * c == 0:
        return None

    def divisors(n):
        for i in range(1, isqrt(abs(n)) + 1):
            if n % i == 0:
                yield i
                yield abs(n) // i

    scale = lcm(t.denominator, s.denominator, c.denominator)
    candidates = (
        Q(sign * i, j)
        for j in divisors(scale)
        for i in divisors(int(c * scale))
        for sign in (1, -1)
    )
    r = next((x for x in candidates if x**3 - t * x * x + s * x == c), None) if c else Q(0)
    check(r is not None, "split pencil")
    diff = rational_length((t - r) ** 2 - 4 * (s - r * (t - r)))
    a = sorted([r, (t - r + diff) / 2, (t - r - diff) / 2])
    # Fit the diagonal from the three polarized coefficients at once.
    vand = [[1] * 3, [t - x for x in a], [x * x - t * x + s for x in a]]
    b, _ = eliminate(vand, [d["002"] / 2, d["012"], d["112"] / 2])
    ab = [
        sum(a[j] * b[k] for j, k in permutations(range(3), 2) if i not in (j, k)) for i in range(3)
    ]
    ab = [sum(ab) / 2 - x for x in ab]

    def pairs(v):
        return sum(x * y for x, y in combinations(v, 2))

    m0 = pairs(b) - d["022"] / 2
    m1 = sum(a[i] * b[(i + 1) % 3] * b[(i + 2) % 3] for i in range(3)) - d["122"] / 2
    m2 = pairs(ab) - d["044"] / 2
    lengths = []
    for i, u in enumerate(a):
        v, w = a[(i + 1) % 3], a[(i + 2) % 3]
        lengths.append((m2 - (v + w) * m1 + v * w * m0) / ((u - v) * (u - w)))
    product_real = (d["222"] / 6 - prod(b) + sum(x * y for x, y in zip(b, lengths))) / 2
    area = prod(lengths) - product_real**2
    if not area:
        return None
    order = sorted(
        range(3),
        key=lambda i: (
            isqrt(lengths[i].numerator * lengths[i].denominator) ** 2
            != lengths[i].numerator * lengths[i].denominator
        ),
    )
    x, y, z = (a[i] for i in order)
    p, q = (rational_length(lengths[i]) for i in order[:2])
    h = (x - y) * (y - z) * (x - z) * rational_length(area)
    return (
        matrix({0: x, 1: y, 2: z}),
        matrix(
            {
                0: b[order[0]],
                1: b[order[1]],
                2: b[order[2]],
                3: p,
                11: q,
                19: product_real / (p * q),
                20: rational_length(area) / (p * q),
            }
        ),
        h,
    )


def reconstruct(table):
    check(len(table) == 84, "readings")
    d = dict(zip(LABELS, map(Q, table)))
    pair = diagonalize(d)
    if pair is None:
        return 0
    a, b, h = pair
    indices = [0, 1, 2, 3, 4, 11, 12, 19, 20]
    cols = [readings(a, b, matrix({i: 1}), FIRST) for i in indices]
    sol, det_l = eliminate([[col[k] for col in cols] for k in FIRST], [d[k] for k in FIRST])
    check(det_l == -512 * h**3, "linear determinant")
    scalar = matrix(dict(zip(indices, sol)))
    base = readings(a, b, scalar, SECOND + ["333"])
    # Calibrate the cubic mixed term on the same nine Gram basis vectors.
    # These probes have only one transverse column, so their volume is zero.
    probes = [{5: 1}, {13: 1}, {21: 1}]
    for i, j in combinations([5, 13, 21], 2):
        probes.extend([{i: 1, j: 1}, {i: 1, j + 1: 1}])
    cols = [readings(a, b, combine((1, scalar), (1, matrix(z))), SECOND + ["333"]) for z in probes]
    weights, det_h = eliminate(
        [[col[k] - base[k] for col in cols] for k in SECOND], [d[k] - base[k] for k in SECOND]
    )
    check(det_h == -8192 * h**3, "Gram determinant")
    real = (
        base["333"]
        + sum(w * (col["333"] - base["333"]) for w, col in zip(weights, cols))
        - d["333"]
    ) / 12
    # Expand the rank-one probe combination as a realification of a
    # Hermitian matrix. Its real determinant is the square of its volume.
    gram = [[Q(0)] * 6 for _ in range(6)]
    for w, row in zip(weights, probes):
        v = [row.get(i + k, 0) for i in (5, 13, 21) for k in (0, 1)]
        iv = [v[i ^ 1] * (1 if i % 2 else -1) for i in range(6)]
        for i, j in product(range(6), repeat=2):
            gram[i][j] += w * (v[i] * v[j] + iv[i] * iv[j])
    for j in range(6):
        if not gram[j][j]:
            volume = 0
            break
        for i in range(j + 1, 6):
            ratio = gram[i][j] / gram[j][j]
            gram[i] = [x - ratio * y for x, y in zip(gram[i], gram[j])]
    else:
        volume = rational_length(prod(gram[i][i] for i in range(6)))
    return (2 * h) ** 2 * (volume - real**2)


def twist(m):
    # A real orthogonal conjugation followed by unit-octonion triality.
    r = [(2, 2, 1), (1, -2, 2), (2, -1, -2)]
    y = [
        tuple(
            Q(sum(r[i][k] * r[j][l] * m[3 * k + l][s] for k, l in product(range(3), repeat=2)), 9)
            for s in range(8)
        )
        for i, j in product(range(3), repeat=2)
    ]
    u = tuple(Q(v, 4) for v in (1, -1, 1, 3, 1, -1, 1, 1))
    y[5] = oct_product(u, y[5])
    y[6] = oct_product(y[6], u)
    y[1] = oct_product(conj(u), oct_product(y[1], conj(u)))
    for j, k in [(5, 7), (6, 2), (1, 3)]:
        y[k] = conj(y[j])
    return y


def signed(a, b, c):
    scaled = []
    factor = 3
    for m in (a, b, c):
        k = 4 * lcm(*(v.denominator for cell in m for v in cell))
        scaled.append([tuple(int(k * v) for v in cell) for cell in m])
        factor *= k**3
    x, y, z = scaled
    return Q(form(half(x, y, z), z) - form(half(y, x, z), z), factor)


def reconstruction_tests():
    slots = {0: 3, 1: -2, 2: 4, 3: 2, 11: 1, 19: 3, 20: 4}
    dense = {i: Q((7 * i + 3) % 29 - 14 or 2, 3) for i in range(27)}
    roots = (Q(-1, 2), Q(3, 2), 4)

    def test(row, entries, third, singular, zero):
        sample = matrix(dict(enumerate(row))), matrix(entries), matrix(third)
        table = list(readings(*sample).values())
        q = signed(*sample)
        transformed = tuple(map(twist, sample))
        moved = list(readings(*transformed).values())
        check(moved == table and signed(*transformed) == q, "rotation")
        check((diagonalize(dict(zip(LABELS, map(Q, moved)))) is None) == singular, "stratum")
        check((q == 0) == zero and reconstruct(moved) == q * q, "recovery")

    for perm in permutations(roots):
        test(perm, slots, dense, False, False)
    for row in [(0, 0, 1), (2, 1, 2), (1, 3, 3), (4, 4, 4), (0, 0, 0), (0, 2, 0)]:
        test(row, slots, dense, True, True)
    for omit in [(3,), (11,), (19, 20), (20,), (3, 11, 19, 20)]:
        test(roots, {i: v for i, v in slots.items() if i not in omit}, dense, True, True)
    for z in [{0: 1, 1: 1, 2: 1}, {5: 3, 13: 1, 15: 2, 21: 3}]:
        test(roots, slots, z, False, True)


def four_only(a, b, c, d):
    return (c * c - b * b) * (c - a) * Q(1, 2) - Q(d * d, 9)


def exceptional(cert):
    a = matrix({0: 1, 2: -1})
    b = matrix({3: 1, 11: 1, 20: 1})

    def compute(c, ids):
        keys = [LABELS[h] for h in ids]
        return list(readings(a, b, c, keys).values())

    for u, v, w in [(1, 0, 0), (-1, 0, 0), (Q(1, 2), Q(-2, 3), Q(5, 7)), (3, 2, -1)]:
        c = matrix({5: 1, 15: 1, 25: 1, 6: u, 16: v, 26: w})
        table = readings(a, b, c)
        q = signed(a, b, c)
        check(four_only(*(table[k] for k in ("033", "036", "066", "333"))) == q * q, "collision")
        if v == w == 0:
            check(list(table.values()) == list(map(Q, cert["dataset"])), "cubic")
            check(q == 4 * u and reconstruct(list(table.values())) == q * q, "Glennie")
    reconstruction_tests()
    # The calibration includes a diagonal on B.
    b = matrix({3: 1, 11: 1, 20: 1, 0: 2, 1: 3, 2: 4})
    for j, i in enumerate([0, 1, 2, 3, 4, 11, 12, 19, 20]):
        check(compute(matrix({i: 1}), cert["linear"]) == [Q(r[j]) for r in cert["L"]], "linear")
    for n, (i, j) in enumerate(
        [(5, 5), (5, 13), (5, 14), (5, 21), (5, 22), (13, 13), (13, 21), (13, 22), (21, 21)]
    ):
        f = lambda x: compute(matrix(x), cert["quadratic"])
        col = f({i: 1, j: 1})
        if i != j:
            col = [u - v - w for u, v, w in zip(col, f({i: 1}), f({j: 1}))]
        check(col == [Q(r[n]) for r in cert["H"]], "quadratic")


def averaged(c):
    counts = c["counts"]
    totals = [0, 0, 0]
    # Sum over all edge signs, without fixing an anchor.
    for edges in product([-1, 1], repeat=6):
        g = [[7 * int(i == j) for j in range(4)] for i in range(4)]
        it = iter(edges)
        for i in range(4):
            for j in range(i):
                g[i][j] = g[j][i] = next(it)
        neg = sum(g[i][j] * g[j][k] * g[k][i] < 0 for i, j, k in permutations(range(4), 3)) // 6
        weight = Q(counts[neg // 2], sum(counts) * (48 if neg == 2 else 8))
        for s, (k, l) in enumerate([(0, 1), (0, 2), (2, 3)]):
            x, y = g[0][k], g[0][l]
            z, w = g[1][k], g[1][l]
            h, t = g[0][1], g[k][l]
            contraction = (
                49 * (x * x + y * y + z * z + w * w)
                - 14 * h * (x * z + y * w)
                - 14 * t * (x * y + z * w)
                + 2 * h * t * (x * w + y * z)
            )
            totals[s] += (
                weight * ((x * w - y * z) ** 2 - Q(contraction, 28) + Q(2 * 48**2, 28 * 29)) / 2401
            )
    check(totals == list(map(Q, c["primitive"])), "Weyl")
    # Project by signed anchor sums and differences, with no pattern formula.
    freq = [Q(counts[0], sum(counts)), Q(counts[1], 6 * sum(counts)), Q(counts[2], sum(counts))]
    for i, j in product([1, -1], repeat=2):
        row, col = int(i < 0), int(j < 0)
        masses = [freq[0] + 3 * freq[1], freq[2] + 3 * freq[1]]
        for degree in range(4):
            total = masses[row] * int(i == j)
            for k in (1, -1):
                part = 0 if i == j == k == 1 else 2 if i == j == k == -1 else 1
                ri = Q(2, 7 * (7 + i))
                rj = Q(2, 7 * (7 + j))
                x = (Q(k, 7) - ri) / (1 - ri) if i == j else 0
                y = x * x if i == j else Q(1, 49) / ((1 - ri) * (1 - rj))
                polynomials = [1, x, (28 * y - 1) / 27, (30 * y - 3) * x / 27]
                total += 72 * freq[part] * polynomials[degree]
            if degree == 0:
                total -= 73 * masses[row] * masses[col]
            check(total == Q(c["anchor" + str(degree)][row][col]), "projected")
    for j in range(4):
        block = c["anchor" + str(j)]
        check(
            Q(block[0][0]) * Q(block[1][1]) - Q(block[0][1]) ** 2 == Q(c["minor" + str(j)]) >= 0,
            "anchors",
        )


def wall_rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for k, x in enumerate(v):
            if x:
                if k not in basis:
                    basis[k] = [a / x for a in v]
                    break
                v = [a - x * b for a, b in zip(v, basis[k])]
    return len(basis)


def check_cone(c):
    # Construct the generators directly in slot order.
    rays = [[int(i == k) for k in range(27)] for i in range(3)]
    for j, sign in product(range(24), (-1, 1)):
        r = [int(i != j // 8) for i in range(3)] + [0] * 24
        r[3 + j] = sign
        rays.append(r)
    check(sorted(rays) == sorted(c["rays"]) and wall_rank(rays) == c["dimension"], "generators")
    for line in rays:
        m = matrix(dict(enumerate(line)))
        check(jordan(m, m) == combine((trace(m), m)), "ray")
    probes, target = [], []
    for n in range(6):
        weights = [1, 2, 3]
        for j in range(24):
            w = (j * j + j * n + 2 * n) % 5 - 2
            weights.extend([max(-w, 0), max(w, 0)])
        interior = [sum(w * x for w, x in zip(weights, col)) for col in zip(*rays)]
        for step in (0, 1, 2):
            v = interior[:]
            v[n % 3] -= step * weights[n % 3]
            probes.append(v)
            target.append(1 - step)

    # Pack one evaluation per byte. The absolute row bound prevents any
    # borrow or carry across byte boundaries, including for outside points.
    tests = rays + probes
    check(max(sum(map(abs, row[3:])) + max(map(abs, row[:3])) for row in tests) < 128, "packing")
    columns = [sum(x << (8 * i) for i, x in enumerate(col)) for col in zip(*tests)]
    bias = int.from_bytes(bytes([128]) * len(tests), "little")
    low = [256] * len(probes)
    total = 0
    for i in range(3):
        cols = [x for j, x in enumerate(columns[3:]) if j // 8 != i]
        # Gray code changes exactly one signed column at each step.
        acc = bias + columns[i] - sum(cols)
        previous = 0
        for step in range(1 << len(cols)):
            gray = step ^ (step >> 1)
            if step:
                changed = gray ^ previous
                acc += (2 if gray & changed else -2) * cols[changed.bit_length() - 1]
            previous = gray
            levels = acc.to_bytes(len(tests), "little")
            faces = levels[: len(rays)]
            check(faces.count(128) == 34 and min(faces) == 128, "incidence")
            if step % 8191 == 0:
                check(wall_rank([r for r, x in zip(rays, faces) if x == 128]) == 26, "wall rank")
            low = list(map(min, low, levels[len(rays) :]))
            total += 1
    check(total == c["facets"], "facets")
    check([(v > 128) - (v < 128) for v in low] == target, "inequalities")


def replay(cert):
    exceptional(cert["albert"])
    averaged(cert["four"])
    check_cone(cert["cone"])
    d = cert["integral"]
    for m in range(1, 10):
        row, s, loss, _, _ = d["sym" + str(m)]
        poly = [1]
        for _ in range(m):
            poly = [a + b for a, b in zip([0] + poly, poly + [0])]
        check(poly == row, "binomial")
        for i in range(len(poly)):
            for j in range(i + 1, len(poly)):
                g = gcd(poly[i], poly[j])
                poly[i], poly[j] = g, poly[i] * poly[j] // g
        check(poly == s and loss == s[-1], "Smith")
    for n in [2, 4, 5, 8, 9]:
        a, s = d["cyc" + str(n)]
        # Integer row reduction to a triangular matrix, independent determinant check.
        r = [x[:] for x in a]
        volume = 1
        for j in range(n):
            for i in range(j + 1, n):
                while r[i][j]:
                    k = r[j][j] // r[i][j]
                    r[j], r[i] = r[i], [x - k * y for x, y in zip(r[j], r[i])]
            volume *= abs(r[j][j])
        for factor in s:
            volume = Q(volume, factor)
        check(volume == 1, "index")
    for f in cert["local"]["legs"]:
        check(abs(f[0][0] * f[1][1] - f[0][1] * f[1][0]) == 5, "leg")
    check(
        sum(1 for i, j in product(range(5), repeat=2) if (j * j - i * (i - 1) * (i + 1)) % 5 == 0)
        == cert["motives"]["count"] - 1,
        "curve",
    )
