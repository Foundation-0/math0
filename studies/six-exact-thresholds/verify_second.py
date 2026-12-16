"""Reconstruct the second certificate on standard output using integer and rational arithmetic."""

import json
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, isqrt


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


# Polynomials in one variable, low coefficient first.
def plus(*rows):
    return [sum(r[i] for r in rows if len(r) > i) for i in range(max(map(len, rows)))]


def scale(row, k):
    return [a * k for a in row]


def times(r, s):
    out = [0] * (len(r) + len(s) - 1)
    for i, a in enumerate(r):
        for j, b in enumerate(s):
            out[i + j] += a * b
    return out


def bern(p):
    # A common positive multiple of the degree-16 Bernstein coefficients.
    check(len(p) <= 17, "degree")
    return [
        sum(
            c * comb(k, i) * factorial(i) * factorial(16 - i)
            for i, c in enumerate(p[: k + 1])
        )
        for k in range(17)
    ]


def split_coeffs(P):
    a, b = [], []
    while P:
        a.append(P[0] << (len(P) - 1))
        b.append(P[-1] << (len(P) - 1))
        P = [x + y for x, y in zip(P, P[1:])]
    return a, b[::-1]


def prove(p, conditions, label):
    # Strict positivity on a closed subset of [0,1].
    def visit(B, C, d):
        if any(max(c) < 0 for c in C) or min(B) > 0:
            return 1, d
        check(d < 32, (label, d, B[0], B[-1]))
        (a, b), *g = map(split_coeffs, [B] + C)
        l, i = visit(a, [u for u, v in g], d + 1)
        r, j = visit(b, [v for u, v in g], d + 1)
        return l + r, max(i, j)

    return visit(bern(p), [bern(q) for q in conditions], 0)


UNIT = 10**12
# Re even, Re odd, Im odd, Im even in the outer part,
# followed by the last three in its complement.
ROWS = [
    [495867768596, 504883546206, -72126220888, -192336589032],
    [780805523855, 166701786994, -208761930177, -129258000994],
    [396756608731, 615377597215, 291494651313, -18507596909],
    [589120081320, 490012078363, 105820497181, -36326439331],
    [279442649815, -541884986334, 374006892530, -102001879781],
    [799345472484, -271822209764, -104644092572, 123002705305],
    [477394646171, -494919670572, 225878092275, -25962999112],
]
CUTS = [
    [[-2235, 26267, 15952, -14616, 7838, 7586, -3153], 103500],
    [[23669, 5367, 6405, -2353, 10217, 24803, -9905], 103500],
    [[-12944, 10592, -5822, 20468, 5381, -4906, 3326], 103500],
    [[-4876, 6279, 17407, -2987, 9132, -4237, 3811], 101166],
    [[-14558, 33, 21139, -18, 18, 6155, -12], 103500],
    [[-22217, 3970, 2272, -2571, 2266, 1223, -1127], 103500],
    [[-18499, -478, 11796, 10898, -2994, 3913, 2702], 103500],
    [[-17607, 12581, 10338, 4795, 3874, 1977, -1203], 103500],
]
SIGNS = [(1, u, v, u * v, u, v, u * v) for u, v in product((-1, 1), repeat=2)]


def dot(a, b):
    check(len(a) == len(b), "length")
    return sum(x * y for x, y in zip(a, b))


def variants(z):
    return {tuple(x * y for x, y in zip(z, s)) for s in SIGNS}


def disk():
    limits = [5, 6, 7, 7, 10, 8, 10]
    tests = [
        (tuple(100000 * int(i == j) for j in range(7)), 100000 * k)
        for i, k in enumerate(limits)
    ]
    tests.extend(CUTS)
    cuts = [(w, c) for h, c in tests for w in sorted(variants(h))]
    cuts.append(((-100000, 0, 0, 0, 0, 0, 0), 500000))
    leaves = depth = 0
    # x=X/T, y=Y/T on each boundary in the first quadrant.
    for arc, (X, Y, T) in enumerate(
        [
            ([1, -1], [0], [1]),
            ([0], [0, 1], [1]),
            ([1, 0, -1], [0, 2], [1, 0, 1]),
            ([2, 0, 2], [1, 4], [4, -2, -4]),
            ([2, 0, 2], [1, -4], [4, 2, -4]),
        ]
    ):
        R = [[1]]
        I = [[0]]
        D = [[1]]
        for j in range(8):
            r, i = R[-1], I[-1]
            R.append(plus(times(X, r), scale(times(Y, i), -1)))
            I.append(plus(times(X, i), times(Y, r)))
            D.append(times(D[-1], T))

        def row(V, c):
            return plus(
                *(scale(times(V[j], D[8 - j]), a) for j, a in enumerate(c) if a)
            )

        h = row(R, [137, 0, 72, 0, 40, 0, 64, 0, 128])
        disk_row = plus(D[2], scale(times(X, X), -1), scale(times(Y, Y), -1))
        boundary = plus(scale(R[2], 4), I[2], scale(D[2], -1))
        basis = [range(0, 8, 2), range(1, 8, 2), range(1, 8, 2), range(2, 9, 2)]
        for cap in (0, 1):
            constraints = [T, X, Y, disk_row, scale(boundary, 2 * cap - 1)]
            errors = []
            for i, coeff in enumerate(ROWS):
                j = i if i < 4 else i - 3
                v = [0] * 9
                for k, a in zip(basis[j], coeff):
                    v[k] = -a
                errors.append(
                    plus(
                        scale(D[8], UNIT * (cap if i < 4 else 1 - cap)),
                        row(R if j < 2 else I, v),
                    )
                )
            for index, (w, c) in enumerate(cuts):
                poly = plus(
                    scale(h, c * UNIT),
                    scale(D[8], 1024 * 10**11),
                    *(scale(e, -1024 * a) for e, a in zip(errors, w)),
                )
                l, d = prove(poly, constraints, (arc, cap, index))
                leaves += l
                depth = max(depth, d)

    H = Q(137 * 555 - 2 * (72 * 4 + 40 * 16 + 64 * 64 + 128 * 256), 1024)
    F = dot(ROWS[0], [555, -8, -32, -128])
    check(H == Q(451, 1024), "budget")

    def bound(c):
        return UNIT * c * H + 555 * 10**11

    # Enumerate characters by inverting each four-sector transform.
    def triples(m, b):
        for a, g, t in product(*(range(-j, j + 1) for j in b)):
            if all((m + u * a + v * g + u * v * t) % 4 == 0 for _, u, v, *_ in SIGNS):
                yield a, g, t

    ranges = [bound(100000 * k) // UNIT // 100000 for k in limits]
    used = Counter()
    for m in range(556):
        if abs(m * UNIT - F) * 100000 > bound(500000):
            continue
        for a, b in product(triples(m, ranges[1:4]), triples(555 - m, ranges[4:])):
            z = (m,) + a + b
            if z != max(variants(z)):
                continue
            target = [m * UNIT - F] + [x * UNIT for x in z[1:]]
            for i, (h, c) in enumerate(CUTS):
                if max(dot(w, target) for w in variants(h)) > bound(c):
                    used[i] += 1
                    break
            else:
                raise ArithmeticError(("unexcluded", z))
    check(sum(used.values()) == 620, "sector census")
    r = Q(9999, 10000)
    series = [1]
    for k, c in [(74, Q(623, 1000)), (63, -Q(943, 1250))]:
        for _ in range(k):
            series = times(series, [1, -2 * r * c, r * r])[:5]
    p = times(series, [1, -4])[:5]
    f = [1]
    for i in range(1, 5):
        f.append(-sum(z * t for z, t in zip(p[1:], reversed(f))))
    check(times(p, f)[:5] == [1, 0, 0, 0, 0], "inverse")
    gaps = []
    while len(f) > 1:
        gaps.append(f[0] - abs(f[-1]))
        f = [f[0] * u - f[-1] * v for u, v in zip(f, reversed(f))][:-1]
    check(min(gaps) > 0 and 2 * (2 * 137 + 4) + 2 == 558, "interior roots")
    y = [1025, 260, 80, 80, 260, 1025]
    rayleigh = Q(
        sum(
            2 * 4 ** abs(i - j) * a * b
            for i, a in enumerate(y)
            for j, b in enumerate(y)
            if i != j
        ),
        dot(y, y),
    )
    check(2192 < rayleigh < 2193, "order eleven")
    return dict(
        order_eleven_rayleigh=rayleigh,
        H=H,
        F_scaled=F,
        ranges=ranges,
        leaves=leaves,
        depth=depth,
        exclusions=[used[i] for i in range(len(CUTS))],
        schur=gaps,
        dimensions=[558, 558],
    )


def strip():
    # (x,y) represents (sqrt(3)*x/2, y/2).
    def site(i):
        return i, 2 if i % 2 == 0 else -1

    def norm2(p):
        return 3 * p[0] ** 2 + p[1] ** 2

    def product4(p, q):
        return 3 * p[0] * q[0] + p[1] * q[1]

    def bounds(r, exponent):
        # r is a squared distance. Bound r^(-exponent/8).
        a = 10**96 * r.denominator**exponent // r.numerator**exponent
        w = isqrt(isqrt(isqrt(a)))
        check(w**8 <= a < (w + 1) ** 8, "eighth root")
        return w, w + 1

    # Tail after 26. Each distance exceeds 4|i|/5.
    # 26^(1/3)> 29/10.
    tail = 2 * Q(5, 4) ** 3 * Q(3, 5) / 26 / Q(29, 10) ** 2
    check(Q(29, 10) ** 3 < 26, "tail")
    top = []
    M = 256
    for j in (0, 1):
        normal = site(j)
        u, v = (site(i) for i in (-1, 0, 1) if i != j)

        def delta(i, k):
            return tuple(
                3 * M * t - (M - k) * a - k * b for t, a, b in zip(site(i), u, v)
            )

        largest = -1
        for k in range(M):
            value = 0
            for i in range(-26, 27):
                a, b = delta(i, k), delta(i, k + 1)
                num = max(product4(a, normal), product4(b, normal))
                if num <= 0 and abs(i) > 1:
                    continue
                if num > 0:
                    # Componentwise distance to the containing rectangle.
                    r = sum(
                        g * (min(x * x, y * y) if x * y > 0 else 0)
                        for g, x, y in zip((3, 1), a, b)
                    )
                    w = bounds(Q(r, 36 * M * M), 15)[1]
                else:
                    r = max(norm2(a), norm2(b))
                    w = bounds(Q(r, 36 * M * M), 15)[0]
                value += num * w
            largest = max(largest, Q(value, 12 * M * 10**12) + tail)
        check(largest < 0, ("face", j, largest))
        top.append(largest)
    # At exponent 3/2 on face 1 with only a right tail.
    low = 0
    for i in range(-1, 27):
        a = delta(i, M // 2)
        num = product4(a, normal)
        low += num * bounds(Q(norm2(a), 36 * M * M), 14)[int(num < 0)]
    check(low > 0, "opposite sign")
    return dict(upper=top, tail=tail, lower=Q(low, 12 * M * 10**12), subdivisions=M)


def polygons():
    out = []
    cases = [
        (
            1,
            [
                (-250, 93),
                (-50, 115),
                (150, 113),
                (350, 75),
                (250, -93),
                (50, -115),
                (-150, -113),
                (-350, -75),
            ],
            [
                (2530986465008, 326786307775),
                (1512971357204, -180897681400),
                (566800954118, 174978536268),
            ],
        ),
        (
            2,
            [
                (-250, 93),
                (-50, 95),
                (150, 93),
                (350, 85),
                (250, -93),
                (50, -95),
                (-150, -93),
                (-350, -85),
            ],
            [
                (2537371033523, 245431131290),
                (1521327023711, -279393878097),
                (496588402590, 259575496444),
            ],
        ),
        (
            1,
            [
                (-390, 75),
                (-200, 103),
                (0, 106),
                (200, 103),
                (390, 75),
                (300, -88),
                (100, -105),
                (-100, -105),
                (-300, -88),
            ],
            [
                (3055524358402, 237363620594),
                (2038210481312, -287100734287),
                (1074213532706, 222282504344),
                (0, -248951401293),
            ],
        ),
        (
            2,
            [
                (-400, 85),
                (-200, 93),
                (0, 96),
                (200, 93),
                (400, 85),
                (300, -93),
                (100, -95),
                (-100, -95),
                (-300, -93),
            ],
            [
                (3039363712439, 244795712540),
                (2023712746898, -279438870376),
                (994870631330, 259976186378),
                (0, -254408779304),
            ],
        ),
    ]
    rad = Q(1, 10**8)
    for alpha, V, seed in cases:
        points = seed + [(-x, -y if len(V) == 8 else y) for x, y in seed if x]
        check(len(points) == len(V) - 2 and len(set(V)) == len(V), "polygon size")
        P = [(Q(x, 100), Q(y, 100)) for x, y in V]
        W = [(Q(x, 10**12), Q(y, 10**12)) for x, y in points]
        for (x, y), (a, b) in combinations(W, 2):
            check(max(abs(x - a), abs(y - b)) > 2 * rad, "overlap")
        for u, v in zip(P, P[1:] + P[:1]):
            a, b = u
            dx, dy = v[0] - a, v[1] - b
            for z in P + W:
                if z in (u, v):
                    continue
                check(
                    dx * (z[1] - b) - dy * (z[0] - a) < -rad * (abs(dx) + abs(dy)),
                    "orientation",
                )
        ratios = []
        floor = []
        for x, y in W:
            s = alpha + 2
            X = Y = A = B = C = E = L = Q(0)
            for a, b in P:
                i, j = a - x, b - y
                r = i * i + j * j
                low = r - 2 * rad * (abs(i) + abs(j))
                check(low > 0, "singularity")
                unit = 10**36
                w = Q(isqrt(unit**2 * r.denominator**s // r.numerator**s), unit)
                check(w * w * r**s <= 1 < (w + Q(1, unit)) ** 2 * r**s, "power")
                X += i * w
                Y += j * w
                A += w * (s * i * i / r - 1)
                B += w * s * i * j / r
                C += w * (s * j * j / r - 1)
                E += (abs(i) + abs(j)) / unit
                L += Q(s + 1, unit) + 2 * rad * s * (s + 5) * max(1, low**-4)
            det = A * C - B * B
            bound = (A - L) * (C - L) - (abs(B) + L) ** 2
            check(A > L and C > L and bound > 0, "Hessian")
            ratio = max(
                abs(u * X + v * Y) + (abs(u) + abs(v)) * (E + 2 * rad * L)
                for u, v in [(C, -B), (-B, A)]
            ) / (rad * det)
            check(0 <= ratio < 1, "inclusion")
            ratios.append(1 + ratio * 10**8 // 1)
            floor.append(bound * 10**8 // 1)
        out.append(
            dict(
                alpha=alpha,
                vertices100=V,
                centres1e12=points,
                ratio_upper1e8=ratios,
                det_lower1e8=floor,
            )
        )
    check(sum(len(r["centres1e12"]) for r in out) == 26, "boxes")
    return out


def fourth():
    # Polynomial inequalities and the two exponential comparisons.
    for u, v in product(range(25), repeat=2):
        gap = 2 + Q(u + v, 2) - Q(2 * (u + 1) * (v + 1), u + v + 1)
        check(gap == Q((u - v) ** 2 + u + v, 2 * (u + v + 1)), "component identity")
    rate = Q(19, 20)
    check((Q(129, 128) ** 2 * Q(5, 6) / rate) ** 128 * 384**2 < 1, "short part")
    base = Q(10, 9)
    check(base**2 * Q(7, 9) < 1 < base**2 * Q(5, 6), "alteration")
    return dict(
        operator_limit=2, cutoff_denominator=128, short_rate=rate, alteration_base=base
    )


def carry():
    results = []
    pairs = 0
    nominal = Q(0)
    conditional = Q(0)
    no_hit = Q(1)
    for p in range(3, 1001, 2):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        pairs += p - 2
        if p > 29:
            nominal += Q(p - 3, p * p)
        q = (2 ** (p - 1) - 1) // p
        check(q % p, "empty prefix")
        m = p**3
        inv = [0] + [pow(i, -1, m) for i in range(1, p)]
        H = [0]
        J = [0]
        for i in inv[1:]:
            H.append((H[-1] + i) % m)
            J.append((J[-1] + i * i) % m)
        W = [0]
        prefix = [0]
        w = 2
        for j in range(1, p // 2 + 1):
            if j > 1:
                w = w * (2 * j - 1) * (j - 1) * inv[j] ** 2 * inv[2] % m
            W.append(w)
            prefix.append((prefix[-1] + w) % m)
        occupied = set()
        for s in range(3, p + 1):
            k = (p - 1) // s
            first = prefix[k] - 8 * q
            if first % p:
                continue
            check(s < p, "step")
            L = U = 0
            for j in range(1, k + 1):
                l = H[j - 1] + H[s * j]
                L += W[j] * l
                U += W[j] * (l * l - J[j - 1] - J[s * j]) * inv[2]
            second = 2 * q * prefix[k] - 4 * q * q - L
            third = q * q * prefix[k] - 2 * q * L + U
            digit = (first // p + second) % p
            slope = sum(W[j] * inv[s * j // p] for j in range(k + 1, len(W))) % p
            A = 4 + sum(
                (-4) ** (p - j)
                * comb(p, j)
                * comb(2 * j, j)
                * (-1) ** (s * j)
                * comb(p - 1, s * j)
                for j in range(k + 1)
            )
            check(
                A % p**4 == p * ((first + p * second + p * p * third) % m),
                "harmonic expansion",
            )
            check(A % p**2 == 0 and digit == A // p**2 % p, "second digit")
            a = 2
            while a <= 4 and A % p ** (a + 1) == 0:
                a += 1
            check(a <= 4, "precision")
            # Evaluate the original sum with independent integer coefficients.
            mod = p**5
            heights = []
            coeff = [
                (-4) ** (p - j) * comb(p, j) * comb(2 * j, j) % mod
                for j in range(p + 1)
            ]
            for h in range(1, a + 1):
                x = p**h - 1
                z = 4 - 2 * comb(x + s, s) + coeff[0]
                y = 1
                for j in range(1, p + 1):
                    for i in range(s * (j - 1) + 1, s * j + 1):
                        u, b = (i, p) if i % p else (i // p, 1)
                        y = y * (1 + b * x * pow(u, -1, mod)) % mod
                    z += coeff[j] * y
                z %= mod
                check((z - A - p ** (h + 1) * slope) % p ** min(h + 2, 5) == 0, "slope")
                check(z // p**2 % p == (digit + (h == 1) * slope) % p, "height digit")
                val = next(r for r in range(5) if z // p**r % p)
                heights.append([val, z // p**val % p])
            check(
                [v for v, t in heights]
                == (
                    [3] * a
                    if (p, s) == (7, 4)
                    else [min(h + 1, a) for h in range(1, a + 1)]
                ),
                "height law",
            )
            results.append(
                [p, s, k, L % p, digit, slope, A // p % p**3, a, A // p**a % p, heights]
            )
            if p > 29:
                conditional += Q(1, p)
                occupied.add(digit)
        no_hit *= 1 - Q(len(occupied), p)
    high = [(r[0], r[1], r[7]) for r in results if r[7] > 2]
    check(
        pairs == 75791
        and len(results) == 49
        and high == [(7, 4, 3), (17, 10, 4), (29, 8, 3)],
        "scan",
    )
    return dict(
        pairs=pairs,
        hits=results,
        nominal=nominal,
        conditional=conditional,
        conditional_no_hit=no_hit,
    )


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


@lru_cache(None)
def space(n):
    words = list(product(range(3), repeat=n))
    rows = [
        [sum(1 << i for i, w in enumerate(words) if w[j] == a) for a in range(3)]
        for j in range(n)
    ]
    return words, rows


@lru_cache(80000)
def good(n, x, y):
    """Bit set of words forming a rainbow somewhere with this pair."""
    W, R = space(n)
    m = 0
    for i, (a, b) in enumerate(zip(W[x], W[y])):
        if a != b:
            m |= R[i][3 - a - b]
    return m


def norm(L, n):
    """Reduce only by column permutations and independent symbol permutations."""
    W, R = space(n)
    cols = list(zip(*(W[i] for i in L)))

    def visit(a, js):
        if not js:
            return tuple(sorted(a))
        best = None
        for j in js:
            b = cols[j]
            groups = sorted(
                [tuple(sorted(x for x, y in zip(a, b) if y == i)) for i in range(3)],
                key=lambda t: (len(t), t),
            )
            key = tuple((len(t), t) for t in groups)
            if best is None or key < best:
                best = key
                choices = []
            if key == best:
                choices.append(j)
        val = None
        for j in choices:
            b = cols[j]
            sig = [
                (
                    sum(y == i for y in b),
                    tuple(sorted(x for x, y in zip(a, b) if y == i)),
                )
                for i in range(3)
            ]
            for p in permutations(range(3)):
                if sig[p[0]] <= sig[p[1]] <= sig[p[2]]:
                    perm = (p.index(0), p.index(1), p.index(2))
                    c = tuple(3 * x + perm[y] for x, y in zip(a, b))
                    z = visit(c, tuple(i for i in js if i != j))
                    if val is None or z < val:
                        val = z
        return val

    return visit((0,) * len(L), tuple(range(n)))


def split(B, n, k, allowed=None):
    """Cut complementary splits once. Intersect possible suffixes within each part."""
    r = len(B)
    if r < 2 * k:
        return
    T = [[good(n, x, y) for y in B] for x in B]

    def gen(A, D, i, U):
        if i == r:
            yield A, D, U
            return
        for l, h in [(A, D), (D, A)]:
            if len(l) >= (r - k):
                continue
            u = U
            for j in l:
                u &= T[i][j]
                if not u:
                    break
            if u.bit_count() >= k:
                if l is A:
                    yield from gen(A + (i,), D, i + 1, u)
                else:
                    yield from gen(A, D + (i,), i + 1, u)

    yield from gen((0,), (), 1, (1 << 3**n) - 1 if allowed is None else allowed)


def base():
    s = set()
    for m in range(4, 7):
        for J in combinations(range(1, 27), m - 1):
            B = (0,) + J
            if all((good(3, i, j) >> l) & 1 for i, j, l in combinations(B, 3)):
                s.add(norm(B, 3))
    return sorted(s)


def compat(B, n):
    N = {}

    def near(i):
        if i not in N:
            mask = (1 << 3**n) - 1
            for j in B:
                mask &= good(n, i, j)
            N[i] = mask
        return N[i]

    return near


def extend(G, n, m):
    out = set()
    W, R = space(n)
    for B in G:
        k = m - len(B)
        if k <= 0 or 2 * k > len(B):
            continue
        near = compat(B, n)

        def add(J, U):
            if len(J) == k:
                yield J
                return
            while U.bit_count() >= k - len(J):
                b = U & -U
                U -= b
                i = b.bit_length() - 1
                if len(J) + 1 == k:
                    yield J + (i,)
                    continue
                V = U & near(i)
                for j in J:
                    V &= good(n, i, j)
                if V.bit_count() >= k - len(J) - 1:
                    yield from add(J + (i,), V)

        allowed = (1 << 3**n) - 1
        if n == 6 and m == 15 and k == 5:
            # All columns in the completed code must have sizes 5,5,5.
            # Forbid any letter whose class is already full.
            for row in R:
                for t in row:
                    size = sum((t >> x) & 1 for x in B)
                    if size > 5:
                        allowed = 0
                    elif size == 5:
                        allowed &= ~t
            if not allowed:
                continue
        for A, D, S in split(B, n, k, allowed):
            for J in add((), S):
                L = (
                    tuple(B[i] for i in A)
                    + tuple(B[i] + 3**n for i in D)
                    + tuple(i + 2 * 3**n for i in J)
                )
                match = sorted((len(A), len(D), k))

                # Choose a smallest class globally at length six, size ten,
                # and at length seven, size fifteen. Otherwise maximise the profile.
                def admissible(row):
                    f = sorted(sum((t >> (x % 3**n)) & 1 for x in L) for t in row)
                    if n == 5 and m == 10:
                        return f >= match
                    return f[0] >= k if n == 6 and m == 15 else f <= match

                if all(map(admissible, R)):
                    out.add(norm(L, n + 1))
    return sorted(out)


def clique_bound(G, n, m):
    hist = Counter()
    for B in G:
        k = m - len(B)
        if k < 1 or 2 * k > len(B):
            continue
        near = compat(B, n)
        for A, D, S in split(B, n, k):

            def partition(order):
                # A new member must conflict with every earlier member.
                groups = []
                for v in order:
                    mask = near(v)
                    for j, H in enumerate(groups):
                        if not H & mask:
                            groups[j] = H | (1 << v)
                            break
                    else:
                        groups.append(1 << v)
                return groups

            J = partition(bits(S))
            if len(J) >= k:
                J = partition(reversed(list(bits(S))))
            if len(J) >= k:
                J = partition(
                    sorted(
                        bits(S), key=lambda v: (near(v) & S).bit_count(), reverse=True
                    )
                )
            check(len(J) < k and sum(J) == S, ("cover", n, m, k, B, A, D))
            hist[f"{k},{len(J)}"] += 1
    return dict(sorted(hist.items()))


def balanced_test():
    witness = """00000000 00001111 00110212 00220021 01021202
    11112112 11122002 11202011 11210020 02011120
    12102100 12121121 02200222 02211201 12222210
    20022210 20112201 20120121 21002222 21011020""".split()
    check(
        len(set(witness)) == 20
        and all(len(w) == 8 and set(w) <= set("012") for w in witness),
        "words",
    )
    check(
        all(
            any(len(set(c)) == 3 for c in zip(*triple))
            for triple in combinations(witness, 3)
        ),
        "triples",
    )
    three = base()
    four = sum((extend(three, 3, m) for m in range(5, 10)), [])
    five = sum((extend(four, 4, m) for m in range(7, 11)), [])
    check(len(three) == 10 and sum(len(B) >= 8 for B in five) == 329, "short codes")
    # Heredity and puncturing give the successive upper bounds.
    exclusions = [clique_bound(four, 4, 11), clique_bound(five, 5, 14)]
    large = sum((extend(five, 5, m) for m in (11, 12, 13)), [])
    exclusions.append(clique_bound(large, 6, 17))
    small = extend(five, 5, 10)
    # A missing letter in a ten-set leaves a five-coordinate ten-set.
    # Only 0,5,5 can fit into a balanced fifteen-set.
    binary = [
        tuple(x + 243 * int(i in I) for i, x in enumerate(B))
        for B in five
        if len(B) == 10
        for I in combinations(range(1, 10), 5)
    ]
    fifteen = extend(small + binary + large, 6, 15)
    sixteen = extend(large, 6, 16)
    check(
        len(fifteen) == 2164 and len(sixteen) == 3,
        ("size census", len(fifteen), len(sixteen)),
    )
    covers = clique_bound(fifteen + sixteen, 7, 21)
    return dict(
        sizes=[
            len(x) for x in (three, four, five, small, binary, large, fifteen, sixteen)
        ],
        shorter=exclusions,
        witness=witness,
        covers=covers,
        remaining=[7, 7, 7],
    )


def main():
    results = dict(
        strip=strip(),
        polygons=polygons(),
        disk=disk(),
        fourth=fourth(),
        carry=carry(),
        length_eight=balanced_test(),
    )
    print(json.dumps(results, indent=2, sort_keys=True, default=str, allow_nan=False))


if __name__ == "__main__":
    main()
