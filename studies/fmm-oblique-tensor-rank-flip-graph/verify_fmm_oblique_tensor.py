"""Exact, offline certificates for the accompanying tensor note. No third-party imports."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, lcm, isqrt
from functools import lru_cache


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rejects(test, reason):
    try:
        test()
    except ValueError as exc:
        check(str(exc) == reason, f"unexpected rejection: {exc}")
    else:
        raise RuntimeError("accepted invalid input: " + reason)


def domain(x, p):
    check(p in (0, 2), "domain")
    check(type(x) is int or (p == 0 and type(x) is Fraction), "coefficient")
    return x % 2 if p else x


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def add(a, b, w=1, p=0):
    check(len(a) == len(b), "length")
    return tuple(domain(x + w*y, p) for x, y in zip(a, b))


def fmt(n, m, p):
    return n*m, m*p, p*n


def school(n, m, p):
    return tuple((unit(n*m, i*m+j), unit(m*p, j*p+k), unit(p*n, k*n+i))
                 for i, j, k in product(range(n), range(m), range(p)))


def mm(n, m, p):
    return tuple(int(a % m == b // p and b % p == c // n and c % n == a // m)
                 for a, b, c in product(*map(range, fmt(n, m, p))))


def array(terms, dims, p=0, allow_zero=False):
    check(len(dims) == 3 and all(d > 0 for d in dims), "dimensions")
    for t in terms:
        check(tuple(map(len, t)) == dims, "shape")
        for v in t:
            reduced = tuple(domain(x, p) for x in v)
            check(allow_zero or any(reduced), "zero factor")
    return tuple(domain(sum(a[i]*b[j]*c[k] for a, b, c in terms), p)
                 for i, j, k in product(*map(range, dims)))


def verify(terms, dims, target, p=0):
    check(array(terms, dims, p) == tuple(domain(z, p) for z in target), "contraction")
    return terms


def check_mm(terms, shape, length):
    check(len(terms) == length, "product count")
    dims, target = fmt(*shape), mm(*shape)
    check(sum(target) == shape[0]*shape[1]*shape[2], "wire height")
    rational = tuple(tuple(tuple(map(Fraction, v)) for v in t) for t in terms)
    verify(terms, dims, target)
    verify(terms, dims, target, 2)
    verify(rational, dims, target)
    print(f"MM {shape} products={length} entries={len(target)} Z Q F2 PASS")


def decode(s):
    return tuple({'+': 1, '-': -1, '0': 0}[x] for x in s)


def neg(v, p=0):
    return tuple(domain(-x, p) for x in v)


def canonical(t, p=0):
    a, b, c = (tuple(domain(x, p) for x in v) for v in t)
    check(all(map(any, (a, b, c))), "zero factor")
    if next(x for x in a if x) < 0:
        a, c = neg(a), neg(c)
    if next(x for x in b if x) < 0:
        b, c = neg(b), neg(c)
    return a, b, c


STRASSEN = tuple(tuple(map(decode, row.split())) for row in (
    '+00+ +00+ +00+', '00++ +000 0+0-', '+000 0+0- 00++',
    '000+ -0+0 ++00', '++00 000+ -0+0', '-0+0 ++00 000+', '0+0- 00++ +000'))


def extend():
    return tuple((a, b[:2]+(0,)+b[2:]+(0,), c+(0, 0)) for a, b, c in STRASSEN) + tuple(
        (unit(4, i*2+j), unit(6, j*3+2), unit(6, 4+i)) for i, j in product(range(2), repeat=2))


# Hopcroft and Kerr (1971), doi:10.1137/0120004. Row-major data via
# A. Sedoglavic, https://fmm.univ-lille.fr/2x3x3_tensor.mpl.bz2
RECT = (
    ((0, 0, 0, 1, 0, 0), (1, 0, -1, -1, 0, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0)),
    ((0, 1, 0, 0, 0, 0), (0, -1, 0, 0, 1, -1, 0, 0, 0), (0, 0, 1, 1, 0, 0)),
    ((0, 0, 1, 0, 0, 0), (0, 0, -1, 0, 0, 0, 0, -1, 1), (0, 0, 0, 0, 1, 0)),
    ((0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 0, -1, -1, 0, 1), (0, 0, 0, 0, 0, 1)),
    ((1, 1, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0)),
    ((1, 0, 1, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0, 0), (1, 1, 0, 0, 1, 1)),
    ((1, 0, 0, -1, 0, 0), (1, -1, 0, 0, 0, 0, -1, 0, 0), (1, 0, 0, 0, 0, 0)),
    ((0, 1, 0, 1, 0, 0), (0, -1, 0, 1, 0, 0, 0, 0, 0), (1, 0, 0, -1, 0, 0)),
    ((0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 0, 0, 0, 0, 0), (0, 1, 0, 1, 0, 0)),
    ((0, 1, 0, 0, -1, 0), (0, 0, 0, 1, -1, 0, 0, 1, 0), (0, 0, 0, 1, 0, 0)),
    ((0, 0, 0, 0, 1, 1), (0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 1, 1, 1, 1)),
    ((1, 0, 1, -1, 0, 0), (0, 0, -1, 0, 0, 0, 1, 0, 0), (1, 1, 0, 0, 0, 1)),
    ((0, 1, 0, 0, -1, -1), (0, 0, 0, 0, 0, 1, 0, -1, 0), (0, 0, 1, 1, 1, 0)),
    ((0, 1, 1, 0, -1, -1), (0, 0, 0, 0, 0, 0, 0, 1, 0), (0, 0, 1, 0, 1, 0)),
    ((-1, 0, -1, 1, 0, 1), (0, 0, 0, 0, 0, 0, 1, 0, 0), (0, 1, 0, 0, 0, 1)),
)


def reflect(v):
    return tuple(v[3*j+i]*(-1 if (i == 1) != (j == 1) else 1)
                 for i, j in product(range(3), repeat=2))


def orbit(seed):
    todo = [canonical(seed)]
    seen = set()
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        a, b, c = t
        swap_columns = tuple(c[i+2-j] for i in (0, 3, 6) for j in range(3))
        todo.extend(map(canonical, [(b, c, a), (a[::-1], b[6:]+b[3:6]+b[:3], swap_columns),
                                    (reflect(b), reflect(a), reflect(c))]))
    return sorted(seen)


def laderman():
    # Ballard et al., arXiv:1801.00843v1, §2.3, with (10) repaired by a residual slice.
    cubes = [orbit((decode(s),)*3) for s in ('0000+0000', '00000000+', '-+0-00000', '+00+00000')]
    rest = sum(cubes, [])
    target = mm(3, 3, 3)
    middle = tuple(sum(a[1]*b[j]*c[3] for a, b, c in rest) - target[81+9*j+3]
                   for j in range(9))
    check(middle == decode('+-0+-+0-+'), "residual slice")
    left, right = decode('0-0000000'), decode('000+00000')
    printed = orbit((left, decode('+-0+--0++'), right))
    check(len(printed) == 12, "printed orbit")
    rejects(lambda: verify(rest+printed, (9,)*3, target), "contraction")
    cubes.insert(3, orbit((left, middle, right)))
    check(list(map(len, cubes)) == [1, 4, 4, 6, 8], "orbit sizes")
    terms = tuple(sum(cubes, []))
    check(len(set(terms)) == 23, "disjoint orbits")
    rotate = [canonical((b, c, a)) for a, b, c in terms]
    check(set(rotate) == set(terms) and sum(t == u for t, u in zip(terms, rotate)) == 5,
          "cyclic fixed points")
    return terms


def binary(v):
    return sum((z % 2) << j for j, z in enumerate(v))


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i in pivots:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return len(pivots)


def isolated(terms):
    for factors in zip(*terms):
        labels = set(map(binary, factors))
        check(0 not in labels and len(labels) == len(terms), "parallel factors")


def dyad(a, b):
    return sum(b << (4*i) for i in range(4) if (a >> i) & 1)


def mat2(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) % 2
                 for i, j in product(range(2), repeat=2))


def strassen_orbit():
    gl = [x for x in product(range(2), repeat=4) if (x[0]*x[3]-x[1]*x[2]) % 2]
    check(len(gl) == 6, "GL2 size")

    def move(p, a, q):
        return mat2(mat2(p, a), (q[3], q[1], q[2], q[0]))

    bases = set()
    endpoints = set()
    for p, q, r in product(gl, repeat=3):
        s = tuple((move(p, a, q), move(q, b, r), move(r, c, p)) for a, b, c in STRASSEN)
        verify(s, (4,)*3, mm(2, 2, 2), 2)
        isolated(s)
        endpoints.add(tuple(sorted(tuple(map(binary, t)) for t in s)))
        bases.add(tuple(sorted(dyad(binary(a), binary(b)) for a, b, _ in s)))
    return bases, endpoints


def uniqueness():
    # Each k,i slice identifies the coordinates for j=0 and j=1 modulo the slice space.
    def quotient(x):
        for k, i in product(range(2), repeat=2):
            start = 8*i+k
            if x & (1 << start):
                x ^= 65 << start
        return x

    groups = defaultdict(list)
    for a, b in product(range(1, 16), repeat=2):
        x = dyad(a, b)
        groups[quotient(x)].append(x)
    check(0 not in groups and Counter(map(len, groups.values())) == {1: 171, 2: 27}, "fibers")
    sizes = {k: len(v) for k, v in groups.items()}
    spaces = set()
    for x, y, z in combinations(groups, 3):
        xy = x ^ y
        if xy == z:
            continue
        if (sizes[x]+sizes[y]+sizes[z]+sizes.get(xy, 0)+sizes.get(x ^ z, 0)
                + sizes.get(y ^ z, 0)+sizes.get(xy ^ z, 0) >= 7):
            spaces.add(tuple(sorted((x, y, z, xy, x ^ z, y ^ z, xy ^ z))))
    bases = set()
    for plane in spaces:
        lifts = sorted(t for k in plane for t in groups.get(k, ()))
        for candidate in combinations(lifts, 7):
            if rank2(candidate) == 7:
                bases.add(candidate)
    orbit_bases, endpoints = strassen_orbit()
    check(len(spaces) == 8334 and len(bases) == 36 and bases == orbit_bases and len(endpoints) == 36, "classification")
    print("222 F2 quotient planes>=7: 8334; bases=orbit=36; stabilizer=6")
    return endpoints


def evolve(s, target, dims, step, p=0, merge=False):
    """Only return fully checked children. The order of the two affected terms matters."""
    verify(s, dims, target, p)
    r, h, k, w = step
    check(all(type(z) is int for z in step) and 0 <= r < len(s) and 0 <= h < len(s)
          and r != h and k in range(3) and w in (-1, 1), "move")
    u, v = (k+1) % 3, (k+2) % 3
    a, b = list(canonical(s[r], p)), list(canonical(s[h], p))

    def align(i, j):
        if a[i] != b[i]:
            check(a[i] == neg(b[i], p), "shared factor")
            b[i], b[j] = neg(b[i], p), neg(b[j], p)

    align(k, u)
    out = list(s)
    if merge:
        align(u, v)
        a[v] = add(a[v], b[v], p=p)
        out[r] = canonical(a, p)
        del out[h]
    else:
        a[u] = add(a[u], b[u], w, p)
        b[v] = add(b[v], a[v], -w, p)
        out[r], out[h] = canonical(a, p), canonical(b, p)
    return verify(tuple(out), dims, target, p)


STEPS = ((2, 3, 0, 1), (5, 4, 0, 1), (7, 6, 0, 1), (7, 2, 1, 1), (4, 6, 2, 1),
         (7, 6, 0, 1), (1, 0, 0, 1), (3, 0, 2, -1), (0, 7, 1, -1), (1, 5, 1, 1))


def path():
    dims, target = (4,)*3, mm(2, 2, 2)
    for p in (0, 2):
        s = school(2, 2, 2)
        rejects(lambda: evolve(s, target, dims, (0, 7, 1, 1), p), "shared factor")
        rejects(lambda: evolve(s, target, dims, STEPS[0], p, True), "shared factor")
        # A one-sided shear has a nonzero residual even in characteristic two.
        bad = list(s)
        a, b, c = s[2]
        bad[2] = (a, add(b, s[3][1]), c)
        rejects(lambda: verify(bad, dims, target, p), "contraction")
        for step in STEPS:
            s = evolve(s, target, dims, step, p)
        s = evolve(s, target, dims, (0, 1, 2, 1), p, True)
        check(sorted(s) == sorted(canonical(t, p) for t in STRASSEN), "path terminal")


def flips(s):
    # Binary masks. Check the changed two-term tensor in all 64 coordinates at once.
    for i, j in permutations(range(8), 2):
        for k in range(3):
            if s[i][k] != s[j][k]:
                continue
            a, b = list(s[i]), list(s[j])
            a[k-2] ^= b[k-2]
            b[k-1] ^= a[k-1]
            if 0 in a or 0 in b:
                continue
            check(packed(a) ^ packed(b) == packed(s[i]) ^ packed(s[j]), "pair invariant")
            t = list(s)
            t[i], t[j] = tuple(a), tuple(b)
            yield tuple(sorted(t))


def packed(t):
    return pack_tuple(tuple(t))


@lru_cache(maxsize=None)
def pack_tuple(t):
    a, b, c = t
    ab = dyad(a, b)
    return sum(c << (4*i) for i in range(16) if (ab >> i) & 1)


def splits(s):
    for i, t in enumerate(s):
        for k in range(3):
            for x in range(1, 16):
                y = x ^ t[k]
                if x < y:
                    a, b = (t[:k]+(z,)+t[k+1:] for z in (x, y))
                    check(packed(a) ^ packed(b) == packed(t), "split")
                    yield tuple(sorted(s[:i]+s[i+1:]+(a, b)))


def distances(start, depth=5):
    seen = {s: 0 for s in start}
    layer = set(seen)
    for i in range(1, depth+1):
        layer = {v for s in layer for v in flips(s) if v not in seen}
        seen.update(dict.fromkeys(layer, i))
    return seen


def shortest(endpoints):
    def masks(s):
        return tuple(sorted(tuple(map(binary, t)) for t in s))
    f = distances([masks(school(2, 2, 2))])
    b = distances(splits(masks(STRASSEN)))
    d = min(f[v]+b[v] for v in f.keys() & b.keys())
    check((len(f), len(b), d) == (19865, 8751, 10), "flip distance")
    check(len(f.keys() & b.keys()) == 84, "midpoints")
    any_terminal = distances((v for s in endpoints for v in splits(s)), 2)
    check(min(f[x]+any_terminal[x] for x in f.keys() & any_terminal.keys()) == 7,
          "orbit flip distance")
    print("222 F2 any optimal endpoint: 7 flips + 1 merge")
    print("222 F2 balls=19865,8751 shortest=10 flips + 1 merge; integral path PASS")


def incidences(s):
    slots = [(r, i, j) for r, t in enumerate(s) for i, v in enumerate(t)
             for j, x in enumerate(v) if x]
    lookup = {slot: j for j, slot in enumerate(slots)}
    cells = defaultdict(list)
    boxes = []
    for r, t in enumerate(s):
        box = tuple(tuple(i for i, x in enumerate(v) if x) for v in t)
        boxes.append(box)
        for pos in product(*box):
            mon = tuple(lookup[r, k, j] for k, j in enumerate(pos))
            sign = t[0][pos[0]] * t[1][pos[1]] * t[2][pos[2]]
            cells[pos].append((sign, mon))
    check(len(slots) == 153 and Counter(map(len, cells.values())) == {1: 23, 2: 92, 3: 4},
          "incidence histogram")
    return slots, cells, boxes


def supported(s):
    slots, cells, boxes = incidences(s)
    pivots = {}
    forced = set()

    def residual(lhs, rhs=()):
        row = [int(i in lhs)-int(i in rhs) for i in range(len(slots))]
        for i in sorted(pivots):
            if row[i]:
                row = [x-row[i]*y for x, y in zip(row, pivots[i])]
        return row

    def impose(row):
        if any(row):
            i = next(i for i, x in enumerate(row) if x)
            check(abs(row[i]) == 1, "nonunit pivot")
            pivots[i] = [row[i]*x for x in row]

    for entries in cells.values():
        signs, mons = zip(*entries)
        if len(mons) == 1:
            check(signs == (1,), "singleton")
            forced.update(mons[0])
            impose(residual(mons[0]))
        elif len(mons) == 2:
            check(sum(signs) == 0, "double")
            impose(residual(*mons))
    while True:
        before = len(forced)
        for terms in cells.values():
            if len(terms) == 2 and any(forced.issuperset(m) for _, m in terms):
                for _, m in terms:
                    forced.update(m)
        if len(forced) == before:
            break
    check(len(forced) == 153 and len(pivots) == 91, "unit propagation and pivots")
    last = []
    for terms in cells.values():
        if len(terms) == 3:
            signs, mons = zip(*terms)
            check(sum(signs) == 1 and len({tuple(residual(m)) for m in mons}) == 1,
                  "triple monomials")
            last.append(mons[0])
    for m in last:
        impose(residual(m))
    check(len(pivots) == 95, "unit parameters")

    # Explicit characters on the free coordinates. Test all equations symbolically.
    characters = [residual([i]) for i in range(len(slots))]
    for terms in cells.values():
        coeffs = Counter()
        for sign, m in terms:
            power = tuple(map(sum, zip(*(characters[j] for j in m))))
            coeffs[power] += sign
        check(all(v == (len(terms) % 2 if not any(k) else 0) for k, v in coeffs.items()),
              "Laurent identity")

    # Gauge on slots: two independent rescalings per term and one sign per wire basis vector.
    gauge = []
    for r, i, j in slots:
        local = (1, 2, 3)[i] << (2*r)
        left = 1 << (46+3*i+j//3)
        right = 1 << (46+3*((i+1) % 3)+j % 3)
        gauge.append(local ^ left ^ right)
    check(rank2(gauge) == 52, "sign gauge")
    deletion(cells, boxes)
    print("333 slots=153 units=153 pivots=91+4 parameters=58 sign gauge=52")


def deletion(cells, boxes):
    # Each box without singleton cells is one half of a pair of incident 2x2x2 boxes.
    supports = [set(product(*b)) for b in boxes]
    singles = {p for p, entries in cells.items() if len(entries) == 1}
    small = [i for i, b in enumerate(supports) if not singles & b]
    check(len(small) == 8, "deletion count")
    for b in small:
        parents = [i for i, x in enumerate(supports) if supports[b] < x]
        others = [i for i in small if i != b and supports[b] & supports[i]]
        check(len(parents) == len(others) == 1, "box neighbors")
        a, c = parents[0], others[0]
        check(list(map(len, (supports[a], supports[b], supports[c]))) == [27, 8, 8]
              and supports[c] < supports[a], "box sizes")
        common = supports[b] & supports[c]
        check(len(common) == 1, "corner")
        o, = common
        check(len(cells[o]) == 3 and all(len(cells[p]) == 2
              for p in (supports[b] | supports[c]) - common), "pair incidence")
        # The unique singletons in the parent give one mixed pair for each axis of each box.
        pairs = []
        for p in sorted(singles & supports[a]):
            x, = [j for j in range(3) if p[j] != o[j] and p[j] in boxes[b][j]]
            y, = [j for j in range(3) if p[j] != o[j] and p[j] in boxes[c][j]]
            pairs.append((x, y))
        check(all(sorted(col) == [0, 1, 2] for col in zip(*pairs)) and len(pairs) == 3,
              "mixed matching")
        check(all({p[j] for p in singles & supports[a]} == set(boxes[a][j])
                  for j in range(3)), "nonvanishing parent")


def jacobian(s):
    cols, restricted = [], []
    zeros = []
    for r, t in enumerate(s):
        for k in range(3):
            for j in range(9):
                sets = [[j] if m == k else [i for i, a in enumerate(v) if a % 2]
                        for m, v in enumerate(t)]
                col = sum(1 << (81*a+9*b+c) for a, b, c in product(*sets))
                cols.append(col)
                if t[k][j]:
                    restricted.append(col)
                else:
                    zeros.append((r, k, j//3, j % 3))
    check((len(cols), rank2(cols), len(restricted), rank2(restricted)) == (621, 545, 153, 95),
          "binary linearization")
    vectors = []
    for n, i, j in product(range(3), repeat=3):
        if i == j:
            continue
        mask = 0
        for l, (r, m, x, y) in enumerate(zeros):
            v = s[r][m]
            if (n == m and i == x and v[3*j+y]) or (n == (m+1) % 3 and j == y and v[3*x+i]):
                mask |= 1 << l
        vectors.append(mask)
    check(rank2(vectors) == 18, "transverse directions")
    print("333 binary Jacobian=545/621 supported=95/153 transverse=18 lift dimension=76")


def sandwich(s):
    # Matrix entries after a change of basis are row-matrix-column pairings.
    bases = [b for b in permutations(range(1, 8), 3) if b[0] ^ b[1] ^ b[2]]
    check(len(bases) == 168, "GL3")
    scores = {}
    for u, v in product(range(1, 8), repeat=2):
        scores[u, v] = sum(sum(a[3*i+j] for i, j in product(range(3), repeat=2)
                               if (u >> i) & 1 and (v >> j) & 1) % 2 for a, _, _ in s)
    opt = set()
    for x, y in product(bases, repeat=2):
        cost = sum(scores[i, j] for i in x for j in y)
        check(cost >= 51, "smaller support")
        if cost == 51:
            opt.add((x, y))
    standard = set(permutations((1, 2, 4)))
    check(opt == set(product(standard, repeat=2)), "equality bases")
    print("333 GL3(F2) minimum=51/mode at 36 pairs; total=153 at 216 triples")


E, F = (1, 0), (0, 1)
CUBE = (2, 2, 2)
W_TERMS = ((F, E, E), (E, F, E), (E, E, F))
W = (0, 1, 1, 0, 1, 0, 0, 0)
SECOND = W[::-1]
OCT = unit(8, 7)


def jet(polys, dims, target, order, p=0):
    """Factors are nonempty coefficient lists in ascending degree. Check through order."""
    check(type(order) is int and order >= 0 and any(domain(x, p) for x in target), "order")
    check(len(target) == dims[0]*dims[1]*dims[2], "jet format")
    layers = [[] for _ in range(order+1)]
    for factors in polys:
        check(len(factors) == 3 and all(factors), "polynomial")
        for d, terms in zip(dims, factors):
            for v in terms:
                check(len(v) == d, "shape")
                for x in v:
                    domain(x, p)
        for idx in product(*(range(len(v)) for v in factors)):
            deg = sum(idx)
            if deg <= order:
                layers[deg].append(tuple(v[i] for v, i in zip(factors, idx)))
    for i, layer in enumerate(layers):
        wanted = tuple(domain(x, p) if i == order else 0 for x in target)
        check(array(layer, dims, p, allow_zero=True) == wanted, "jet residual")
    return polys


def square_height(v):
    denom = lcm(*(Fraction(x).denominator for x in v))
    nums = [int(denom*x) for x in v]
    content = gcd(*nums)
    check(content != 0, "height of zero")
    return sum((x//content)**2 for x in nums)


def squared_distance(a, b):
    return sum(x*x for x in add(a, b, -1))


def flattenings(t):
    for k in range(3):
        rows = [[z for j, z in enumerate(t) if ((j >> k) & 1) == i] for i in range(2)]
        check(any((rows[0][a]*rows[1][b]-rows[0][b]*rows[1][a]) % 2
                  for a, b in combinations(range(4), 2)), "binary flattening")


def rank_two_pencil(t):
    # For independent slices the two distinct rational roots must both exist.
    a, b, c, d, e, f, g, h = t
    det0, det1 = a*d-b*c, e*h-f*g
    mixed = a*h+e*d-b*g-f*c
    check(det0 != 0 and any(t[i]*t[j+4] != t[j]*t[i+4]
                            for i, j in combinations(range(4), 2)), "regular pencil")
    delta = Fraction(mixed**2 - 4*det0*det1)
    return (delta > 0 and isqrt(delta.numerator)**2 == delta.numerator
            and isqrt(delta.denominator)**2 == delta.denominator)


def restriction():
    # Linear in the two parameters, so three evaluations certify the affine identity.
    for lam, mu in ((0, 0), (1, 0), (0, 1)):
        forms_a = (F, (1, lam), E, (0, mu))
        forms_b = forms_c = (E, F)
        terms = tuple((forms_a[2*i+j], forms_b[j], forms_c[i])
                      for i, j in product(range(2), repeat=2))
        target = add(add(W, unit(8, 6), lam), OCT, mu)
        check(array(terms, CUBE, allow_zero=True) == target, "restriction")


def separation():
    # det(x A0 + y A1) = -x^2 - x y - 2n y^2. P,Q are rank-one slice generators.
    for n in (1, 2, 3, 17, 101):
        mu = -2*n
        target = add(add(W, unit(8, 6)), OCT, mu)
        terms = (((1, 1), (1, 1), E), ((-1, 0), E, (1, -1)), ((0, mu), F, F))
        verify(terms, CUBE, target)
        verify(terms[:2], CUBE, target, 2)
        rejects(lambda: verify(terms[:2], CUBE, target), "contraction")
        flattenings(target)
        check(1+4*mu < 0 and not rank_two_pencil(target), "discriminant")
    print("pencil gap: full flattenings, F2=2 Q=3 Z=3; failed two-term lift rejected")


def heights():
    verify(W_TERMS, CUBE, W)
    flattenings(W)
    check(not rank_two_pencil(W), "double root")
    forward = (((E, F),)*3, ((neg(E),), (E,), (E,)))
    central = (((E, F),)*3, ((neg(E), F), (E, neg(F)), (E, neg(F))))
    for p in (0, 2):
        jet(forward, CUBE, W, 1, p)
        rejects(lambda: jet(forward[:1], CUBE, W, 1, p), "jet residual")
        rejects(lambda: jet(forward, CUBE, SECOND, 1, p), "jet residual")
        rejects(lambda: jet(forward, CUBE, W, 2, p), "jet residual")
    twice = add(W, W)
    jet(central, CUBE, twice, 1)
    rejects(lambda: jet(central, CUBE, twice, 1, 2), "order")
    for q in (1, 2, 3, 5, 16, 37, 1009):
        t = Fraction(1, q)
        a, b = (1, t), (1, -t)
        forward_val = add(add(W, SECOND, t), OCT, t*t)
        verify((((q, 1), a, a), ((-q, 0), E, E)), CUBE, forward_val)
        check(square_height(forward_val) == 3*q**4 + 3*q**2 + 1, "forward height")
        check(squared_distance(W, forward_val) == 3*t*t+t**4, "forward precision")
        check(square_height(array(((a, a, a),), CUBE)) == (1+q*q)**3, "term height")
        check(square_height(tuple(t*x for x in W)) == 3, "scalar invariance")
        centered = add(W, OCT, t*t)
        h = Fraction(1, 2)
        verify((((h*q, h), a, a), ((-h*q, h), b, b)), CUBE, centered)
        check(square_height(centered) == 3*q**4+1 and squared_distance(centered, W) == t**4,
              "central height")
    for n in range(2, 66):
        for sign in (-1, 1):
            t = Fraction(sign, n)
            terms = (((sign*n, 1), (1, t), E), ((-sign*n, 0), E, (1, -t)))
            for k in range(3):
                perm = tuple(z[k:]+z[:k] for z in terms)
                d = add(W, unit(8, (6, 5, 3)[k]), t)
                verify(perm, CUBE, d)
                check(square_height(d) == 3*n*n+1 and squared_distance(W, d) == t*t,
                      "sharp chart")
        # All possible primitive differences with m=n are single signed units.
        for i, sign in product((0, 1, 2, 3, 5, 6, 7), (-1, 1)):
            d = add(W, unit(8, i), Fraction(sign, n))
            if i in (1, 2, 4):
                check(all(d[j] for j in (1, 2, 4)), "weighted W")
            else:
                check(square_height(d) == 3*n*n+1, "unit error")
            expected = i in (3, 5, 6) or (i == 7 and sign == 1 and isqrt(n)**2 == n)
            check(rank_two_pencil(d) == expected, "shell classification")
    print("W rank=3 border=2; forward and central jets, scalar control, sharp height PASS")


def main():
    s = laderman()
    for terms, shape, count in ((STRASSEN, (2, 2, 2), 7), (extend(), (2, 2, 3), 11),
                                (RECT, (2, 3, 3), 15), (s, (3, 3, 3), 23)):
        check_mm(terms, shape, count)
        if count != 11:
            isolated(terms)
    check([len(set(map(binary, vs))) for vs in zip(*extend())] == [9, 9, 9], "extension")
    path()
    shortest(uniqueness())
    supported(s)
    jacobian(s)
    sandwich(s)
    restriction()
    separation()
    heights()
    print("PASS exact certificates; NO_FORCED_LINK")


if __name__ == "__main__":
    main()
