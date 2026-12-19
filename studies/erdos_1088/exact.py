"""Finite certificates for distinct distances. Run verify.py for both replays."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, isqrt, prod
from operator import xor
from pathlib import Path

FULL = 65535
BASIS = (7661, 16335, 11707, 11892)
SPECTRUM = (4, 6, 8, 10, 12)
LP = (6, 6, 3, 3, 1, 1)
ELIGIBLE = (0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 4, 4, 4, 1, 0, 0, 0)



def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def words():
    # An odd number of check columns leaves bit 16 set in the syndrome.
    return {x for x in range(1 << 16)
            if reduce(xor, (16 + i for i in range(16) if x >> i & 1), 0) == 0}


def span(basis):
    return [reduce(xor, subset, 0) for r in range(len(basis) + 1)
            for subset in combinations(basis, r)]


def local_table(code, basis=BASIS):
    reps = span(basis)
    require(len(set(reps)) == 16 and set(reps) <= code and max(reps) < 32768,
            "Invalid complementary representatives")

    def colour(i, j):
        w = (reps[i] ^ reps[j]).bit_count()
        return min(w, 16 - w)

    conflicts = []
    for i in range(16):
        forbidden = [(1 << a) | (1 << b) for a, b in permutations(range(16), 2)
                     if (colour(i, a), colour(i, b), colour(a, b)) == (4, 6, 8)]
        require(len(forbidden) == 8, "Local incidences")
        conflicts.append(forbidden)
    table = [0] * 17
    for occupied in range(1 << 16):
        m = occupied.bit_count()
        count = sum(1 for i, pairs in enumerate(conflicts) if occupied >> i & 1
                    and all(occupied & e != e for e in pairs))
        table[m] = max(table[m], count)
    require(tuple(table) == ELIGIBLE, "Local maxima")
    return {"lines": len(reps), "masks": 1 << len(reps),
            "maximum": max(i + v for i, v in enumerate(table)),
            "rainbows": 4 * sum(map(len, conflicts))}


def character_table(code):
    # XOR by the all-ones vector identifies the two representatives.
    w = [x for x in code if x & 1 == 0]
    a, b = ([x for x in w if min(x.bit_count(), 16 - x.bit_count()) == t] for t in (4, 6))
    require((len(w), len(a), len(b)) == (1024, 140, 448), "Valencies")
    # Construct a basis greedily, then use a Walsh transform on ten bits.
    ordered = [0]
    for x in sorted(w):
        if x not in ordered:
            ordered += [y ^ x for y in ordered]
    require(set(ordered) == set(w), "Basis")

    def transform(layer):
        vec = [int(x in layer) for x in ordered]
        for bit in range(10):
            for j in range(1024):
                i = j ^ (1 << bit)
                if i < j:
                    vec[i], vec[j] = vec[i] + vec[j], vec[i] - vec[j]
        return vec

    pairs = Counter(zip(transform(a), transform(b)))
    require(pairs[140, 448] == 1, "Constant character")
    require(max(F(x, 140)**2 + F(y, 448)**2 for x, y in pairs if x != 140) == F(2, 49),
            "Variance bound")
    rows = [sum(1 << j for j, y in enumerate(b) if (x ^ y).bit_count() == 8) for x in a]
    require(all(row.bit_count() == 192 for row in rows), "Left degree")
    require(all(sum(row >> j & 1 for row in rows) == 60 for j in range(448)), "Right degree")
    for row in rows:
        total = sum(abs(140 * (row & other).bit_count() - 192*60) for other in rows)
        require(F(total, 140*192*60) == F(9, 70), "Two-step contraction")
    return pairs


def delsarte(coefficients=LP):
    def k(j, x):
        return sum((-1) ** i * comb(x, i) * comb(15 - x, j - i) for i in range(j + 1))

    require(coefficients[0] > 0 and min(coefficients) >= 0, "Fourier signs")
    values = [sum(a * k(j, x) for j, a in enumerate(coefficients)) for x in range(16)]
    require(all(values[x] <= 0 for x in SPECTRUM), "Positive off-diagonal")
    require(F(values[0], coefficients[0]) == 1024, "Wrong quotient")
    require(all(values[x] == 0 for x in SPECTRUM), "Attainment")
    return values


def roots(d):
    points = {(0,) * d}
    for i, j in combinations(range(d), 2):
        for a, b in product((-2, 2), repeat=2):
            points.add(tuple(a * (t == i) + b * (t == j) for t in range(d)))
    if d == 8:
        points.update(v for v in product((-1, 1), repeat=d) if prod(v) == 1)
    return points


def distance(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y, strict=True))


def shell(points, size):
    labels = {distance(x, y) for x, y in combinations(points, 2)}
    require(len(points) == size and labels == {8, 16, 24, 32}, "Root shell")
    return [size, len(labels), 0]


def palette(n, D, t):
    s, r = comb(n, 2) - 1, n - 3
    require(D > s and D != s + r and t > 0, "Layer collision")
    first = {s + t*t*r - F((s - t*r)**2, D) - 2*t*j for j in range(r+1)}
    second = {r + t*t*r - F((r+t*r)**2, D) + 2*t*j for j in range(r+1)}
    require(first == second and len(first) == n-2, "Shared labels")
    return first


def johnson(D):
    colours = palette(4, D, F(2))
    colours.update(2*i for i in range(1, min(5, D-5) + 1))
    colours.update((2, 8, 6 - F(36, D), 8 - F(36, D)))
    size = comb(D, 5) + 2 * D
    return [size, len(colours), comb(size, 4)]


def fillers():
    patterns = list(combinations([0, 1, 2, 3], 3)) + [(0, 1, 7)]
    rows = [s.strip("| ").split(" | ") for s in Path(__file__).with_name(
        "extensions.md").read_text(encoding="utf-8").splitlines() if s.startswith("| ")
        and s[2].isdigit()]
    required = {t for t in combinations(range(1, 6), 3) if t[2] <= t[0] + t[1]}
    for row in rows:
        key = tuple(map(int, row[0]))
        require(key in required, "Triangle row")
        required.remove(key)
        for P, value in zip(patterns, row[1:], strict=True):
            labels = tuple(map(int, value))
            require(tuple(sorted(labels)) == key, "Triangle permutation")
            capacities = [5 - x.bit_count() for x in P]
            edges = [5 - labels[i] - (P[i-1] & P[i-2]).bit_count() for i in range(3)]
            common = max([0] + [sum(edges) - edges[i] - capacities[i] for i in range(3)])
            require(common <= min(edges), "Negative Venn region")
    require(not required, "Missing triangles")
    for S in range(6, 60):
        require(122 * (S - 5) > (S + 5) ** 2, "Small h")
        if S >= 10:
            require(122 * (S - 9) > (S - 5) ** 2, "Large h")
    return len(rows) * len(patterns)


def rainbow(quad, metric):
    labels = [metric(x, y) for x, y in combinations(quad, 2)]
    require(len(set(labels)) == 6 and min(labels) > 0, "No rainbow")
    return labels


def controls(code, short):
    def binary(x, y):
        return (x ^ y).bit_count()

    cases = {
        "full": (code, (0, FULL, 15, 4472)),
        "punctured": ({x >> 1 for x in code}, (0, 7, 408, 739)),
        "one_bit_flip": ((short - {0}) | {1}, (1, 30, 45, 2674)),
    }
    result = {}
    for name, (pool, quad) in cases.items():
        require(set(quad) <= pool, "Missing control point")
        result[name] = rainbow(quad, binary)
    # Quadratics in six variables without a constant term.
    linear = [sum(1 << i for i in range(64) if i >> j & 1) for j in range(6)]
    terms = linear + [x & y for x, y in combinations(linear, 2)]
    result["RM2"] = rainbow([reduce(xor, (w for i, w in enumerate(terms) if m >> i & 1), 0)
                             for m in (0, 1272650, 210670, 1272321)], binary)
    for n, support in [(16, set(range(1, 16, 2))), (24, {1, 12, 13, 14, 16, 17, 18, 22})]:
        a = 2 if n == 16 else 4
        x = tuple(a * (i in (0, 1)) for i in range(n))
        y = tuple(a * (i in (0, 2)) for i in range(n))
        z = tuple((a // 2) * (i in support) for i in range(n))
        result["BW16" if n == 16 else "Leech"] = rainbow([x, tuple(-i for i in x), y, z], distance)
    return result


def kernel(points, anchors):
    def labels(p):
        return [distance(p, a) for a in anchors]

    internal = [distance(x, y) for x, y in combinations(anchors, 2)]
    values = []
    for y, z in product(points, repeat=2):
        q = distance(y, z)
        v = prod(q - t for t in internal + labels(y) + labels(z))
        if y == z:
            require(v < 0, "Kernel diagonal")
        else:
            require(v == 0, "Kernel off-diagonal")
        values.append(v)
    return values


def ceil_sqrt(d):
    return isqrt(d-1)+1


def bounds():
    data = []
    for n in (4, 5, 6, 8, 26):
        ell = n - 2
        s = comb(n, 2) - 1
        degree = s + ell * (ell - 1)
        q = 32 * n * n
        theta = F(1, 4 * n)
        require(F(2 * n + 1, q) <= theta * (1 - theta) ** (2 * n), "Local lemma")
        for d in (4, 8, 15, 24, 50, 100, 324):
            D = d + 1
            lower = 0
            if n == 4:
                lower = max(25 if d >= 4 else 0, 241 if d >= 8 else 0,
                            1024 if d >= 15 else 0, comb(D, 5) + 2 * D if D >= 9 else 0)
            elif d >= s:
                lower = signed(n, D)
            if lower:
                ceiling = comb(d+s, s)
                data.append(dict(d=d, n=n, threshold_lower=lower + 1, few_distance=ceiling,
                                 log2_upper=(1 << 44)*n*n*ceil_sqrt(d),
                                 lifted=comb(d + 1 + degree, degree), greedy=(1 + ell * (ell - 1)) * ceiling))
    return data


def signed(n, D, change=0):
    r, s = n-3, comb(n, 2)-1
    if D == 2*s:
        a, b, t = (-1, 1, 1) if r % 2 else (-2, 2, 1)
    else:
        a, b = (-1, 3) if r % 2 else (0, 2)
        t = F(2*s-D, 2)
    t += change
    require(t != 0 and t*(a+b) == 2*s-D, "Layer shift")
    palettes = [{s + t*t*r - F((s-t*u)**2, D) - t*(u-l) for l in range(-r, r+1, 2)}
                for u in (a, b)]
    require(palettes[0] == palettes[1] and len(palettes[0]) == n-2, "Parity palette")
    require(4*r < comb(n, 2) and 2*r < D, "Sparse edge count")
    coefficient = sum(comb(r, (r+u)//2) for u in (a, b))
    if n >= 26:
        c, = ({-1, 1, 3} if r % 2 else {-2, 0, 2}) - {a, b}
        require((n-1)*(n-3) > 24*r and c*c < r, "Third layer")
        coefficient += comb(r, (r+c)//2)
    return comb(D, s) + coefficient*comb(D, r) + 1
