"""Sylvester discriminants, cubic Newton gaps and exact Wilkinson root disks."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod
from sys import float_info


def polynomial(roots):
    """Monic product in descending coefficient order."""
    p = [1]
    for root in roots:
        p = [a - root * b for a, b in zip(p + [0], [0] + p)]
    return p


def evaluate(p, x):
    y = 0
    for c in p:
        y = y * x + c
    return y


def determinant(matrix):
    """Bareiss elimination with exact pivot divisions."""
    sign, pivot = 1, 1
    n = len(matrix)
    for k in range(n - 1):
        if matrix[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if matrix[i][k]), None)
            if swap is None:
                return 0
            matrix[k], matrix[swap] = matrix[swap], matrix[k]
            sign = -sign
        row = matrix[k]
        for i in range(k + 1, n):
            r = matrix[i]
            for j in range(k + 1, n):
                num = row[k] * r[j] - r[k] * row[j]
                if isinstance(num, int) and isinstance(pivot, int):
                    r[j], rem = divmod(num, pivot)
                    if rem:
                        raise ValueError("non-exact determinant division")
                else:
                    r[j] = Q(num, pivot)
        pivot = row[k]
    return sign * matrix[-1][-1]


def discriminant(p):
    """Signed Sylvester resultant of a monic polynomial with its derivative."""
    n = len(p) - 1
    if n < 1 or p[0] != 1:
        raise ValueError("expected a monic polynomial of positive degree")
    dp = [(n - i) * c for i, c in enumerate(p[:-1])]
    matrix = [[0] * j + f + [0] * (rows - 1 - j)
              for f, rows in ((p, n - 1), (dp, n)) for j in range(rows)]
    return (-1) ** (n * (n - 1) // 2) * determinant(matrix)


def root_check(roots, p):
    if len(roots) + 1 != len(p):
        raise ValueError("root count")
    for x, multiplicity in Counter(roots).items():
        derivative = p
        for _ in range(multiplicity):
            if evaluate(derivative, x):
                raise ValueError("root or derivative residual")
            derivative = [(len(derivative) - j - 1) * c for j, c in enumerate(derivative[:-1])]
    d = discriminant(p)
    if d != prod((x - y) ** 2 for x, y in combinations(roots, 2)):
        raise ValueError("squared Vandermonde residual")
    if (d == 0) != (len(set(roots)) < len(roots)):
        raise ValueError("multiplicity residual")
    return d


def gaps(p):
    _, a, b, c = p
    s1, s2, s3 = Q(-a, 3), Q(b, 3), -c
    return s1 ** 2 - s2, s2 ** 2 - s1 * s3


def cubic_check(roots, p):
    pairs = [x * y for x, y in combinations(roots, 2)]
    squares = tuple(Q(sum((a - b) ** 2 for a, b in combinations(t, 2)), 18)
                    for t in (roots, pairs))
    if gaps(p) != squares:
        raise ValueError("real cubic sum of squares")
    return squares


def nonreal_check(p):
    d = discriminant(p)
    if d >= 0 or min(gaps(p)) >= 0:
        raise ValueError("missing nonreal cubic obstruction")
    return d


def binary64_errors(e, powers):
    """Compare single rounding and a left-to-right floating Newton recurrence."""
    if (float_info.radix, float_info.mant_dig, float_info.rounds) != (2, 53, 1):
        raise ValueError("requires binary64 round-to-nearest")
    approx = [1.0]
    for k in range(1, 21):
        total = 0.0
        for j in range(1, k + 1):
            term = approx[k - j] * float(powers[j])
            total += term if j % 2 else -term
        approx.append(total / k)
    direct = [Q(float(c)) - c for c in e]
    iterated = [Q(f) - c for f, c in zip(approx, e)]
    if direct != [0] * 13 + [16, -112, -160, -384, -512, 0, 0, 0]:
        raise ValueError("conversion error witness")
    if iterated[-2:] != [23205600256, -110426010624]:
        raise ValueError("Newton rounding witness")
    return direct, iterated


def wilkinson(p):
    roots = range(1, 21)
    d = root_check(roots, p)
    powers = [sum(i ** k for i in roots) for k in range(21)]
    e = [(-1) ** k * c for k, c in enumerate(p)]
    for k in range(1, 21):
        if k * p[k] + sum(p[k - i] * powers[i] for i in range(1, k + 1)):
            raise ValueError("Wilkinson Newton residual")
    if e[20] != factorial(20) or e[19] != factorial(20) * sum(Q(1, i) for i in roots):
        raise ValueError("Wilkinson factorial and harmonic identities")
    direct, iterated = binary64_errors(e, powers)
    return dict(e=e, disc=d, binary64_direct=list(map(str, direct)),
                binary64_newton=list(map(str, iterated)))


# Approximate centers are witnesses. Only the exact integer tests below certify them.
SCALE = 10 ** 6
RADIUS = 10
CENTERS = {
    -1: [(10095266, 643501), (11793634, 1652330), (13992358, 2518830),
         (16730737, 2812625), (19502439, 1940330)],
    1: [(10892998, 1149333), (12821709, 2123455), (15305904, 2775366),
        (18181314, 2548942), (20476768, 1039017)],
}


def scaled_taylor(p, a, b):
    """Gaussian integer coefficients, ascending, of S^20 p((a+bi+r*w)/S)."""
    terms = [(p[0], 0)]
    for k, c in enumerate(p[1:], 1):
        out = [(c * SCALE ** k, 0)] + [(0, 0)] * k
        for j, (x, y) in enumerate(terms):
            u, v = out[j]
            out[j] = u + a * x - b * y, v + a * y + b * x
            out[j + 1] = RADIUS * x, RADIUS * y
        terms = out
    return terms


def taylor_check(terms, sign, a, b):
    """Check the affine substitution at 21 points against the factored product."""
    if len(terms) != 21:
        raise ValueError("Taylor degree")
    for w in range(-10, 11):
        u = a + RADIUS * w
        x, y = 1 << 23, 0
        for j in range(1, 21):
            t = u - j * SCALE
            x, y = t * x - b * y, t * y + b * x
        v, h = sign * SCALE, 0
        for _ in range(19):
            v, h = u * v - b * h, u * h + b * v
        if (x + v, y + h) != tuple(sum(c[i] * w ** j for j, c in enumerate(terms))
                                  for i in (0, 1)):
            raise ValueError("affine substitution residual")


def phase_index(a, b, sign):
    """Track the argument of R(z) = z product(1-j/z) at z=(a+bi)/S.

    Each factor has argument in (0, pi), so each imaginary sign change
    crosses exactly one multiple of pi. Positive scaling preserves arguments.
    """
    x, y = a, b
    crossings = 0
    for j in range(1, 21):
        u, v = a * a + b * b - j * SCALE * a, j * SCALE * b
        old = y
        x, y = x * u - y * v, x * v + y * u
        if y == 0:
            raise ValueError("ambiguous phase witness")
        crossings += int(old * y < 0)
    if sign * x >= 0:
        raise ValueError("incorrect half-plane")
    return crossings + int((-1) ** crossings != -sign)


def disk(p, sign, center, gap):
    """One upper root by linear dominance, with the original gap identified."""
    a, b = center
    if min(a, b) <= RADIUS:
        raise ValueError("disk must lie in the open first quadrant")
    terms = scaled_taylor(p, a, b)
    taylor_check(terms, sign, a, b)
    total = sum(abs(x) + abs(y) for x, y in terms)
    u, v = map(abs, terms[1])
    dominance = max(u, v) - (total - u - v)
    # |p(z)| < |z|^19 keeps Re(W(z)/z^19) of fixed sign throughout the disk.
    separation = SCALE * (a - RADIUS) ** 19 - total
    if dominance <= 0 or separation <= 0:
        raise ValueError("unproved root disk or phase bound")
    m = phase_index(a, b, sign)
    if m != 20 - gap:
        raise ValueError("incorrect collision interval")
    return dict(center=center, pair=[gap, gap + 1], phase=m,
                dominance_margin=dominance, phase_margin=separation)


def perturb(w, sign):
    """Isolate all roots of W + sign * 2^-23 * x^19."""
    # H = xW' - 19W has one negative root and one in every interior gap.
    # All 20 are simple. Nonreal branches cannot collide as the level varies.
    h = [(1 - k) * c for k, c in enumerate(w)]
    if h[0] != 1 or evaluate(h, 0) >= 0 or any(
            (-1) ** j * evaluate(h, j) <= 0 for j in range(1, 21)):
        raise ValueError("critical point sign test")
    p = [c * (1 << 23) for c in w]
    p[1] += sign
    intervals = []
    for j in range(1, 21):
        step = -sign * (-1) ** j
        lo, hi = sorted((Q(j), j + Q(step, 1 if j == 20 else 2)))
        if evaluate(p, lo) * evaluate(p, hi) < 0:
            if intervals and lo < intervals[-1][1]:
                raise ValueError("overlapping real intervals")
            intervals.append((lo, hi))
    centers = CENTERS[sign]
    if any(abs(a - c) <= 2 * RADIUS for (a, _), (c, _) in combinations(centers, 2)):
        raise ValueError("overlapping nonreal disks")
    gaps_lost = range(10 if sign == -1 else 11, 20, 2)
    disks = [disk(p, sign, z, gap) for z, gap in zip(centers, gaps_lost)]
    if len(intervals) != 10 or len(intervals) + 2 * len(disks) != 20:
        raise ValueError("incomplete root isolation")
    if any(j < hi and lo < j + 1 for lo, hi in intervals for j in gaps_lost):
        raise ValueError("claimed collision gap has real root")
    return dict(shift=str(Q(sign, 1 << 23)), scale=SCALE, radius=RADIUS,
                upper_disks=disks, real_intervals=[[str(a), str(b)] for a, b in intervals])


def certificates():
    rows = []
    for n in range(1, 9):
        distinct = tuple(range(1, n + 1))
        cases = [distinct, tuple(Q((-1) ** j, j + 1) for j in distinct)]
        if n > 1:
            cases.extend([distinct[:-1] + (1,), (0,) * n])
        for roots in cases:
            p = polynomial(roots)
            rows.append(dict(roots=list(map(str, roots)), p=list(map(str, p)),
                             disc=str(root_check(roots, p))))
    cubics = []
    for roots in product(range(-2, 3), repeat=3):
        if min(roots) < 0 < max(roots):
            p = polynomial(roots)
            g = cubic_check(roots, p)
            cubics.append(dict(roots=roots, p=p, newton=list(map(str, g)), disc=root_check(roots, p),
                               power_gap=str(Q(p[2], 3) ** 3 - p[3] ** 2)))
    for p in ([1, -1, 1, -1], [1, 1, 1, 1], [1, 0, 3, 1], [1, 3, 3, 4]):
        cubics.append(dict(p=p, newton=list(map(str, gaps(p))), disc=nonreal_check(p)))
    w = polynomial(range(1, 21))
    return dict(discriminants=rows, cubics=cubics, wilkinson=[wilkinson(w)],
                perturbations=[perturb(w, sign) for sign in (-1, 1)])


def mutations():
    w = polynomial(range(1, 21))
    p = [c << 23 for c in w]
    p[1] -= 1
    e = [(-1) ** k * c for k, c in enumerate(w)]
    powers = [sum(i ** k for i in range(1, 21)) for k in range(21)]
    bad = [
        (root_check, ((1, 2, 2), polynomial((1, 1, 2)))),
        (root_check, ((1, 2, 3), polynomial((1, 2, 2)))),
        (cubic_check, ((1, -1, 2), [1, -2, -1, 3])),
        (nonreal_check, ([1, -6, 11, -6],)),
        (binary64_errors, (e[:-1] + [e[-1] + 1], powers)),
        (binary64_errors, (e, powers[:-1] + [powers[-1] + 2 ** 45])),
        (perturb, (w[:-1] + [0], -1)),
        (disk, (p, -1, (14000000, 2518830), 14)),
        (disk, (p, -1, CENTERS[-1][2], 16)),
        (disk, (p, 1, CENTERS[-1][2], 14)),
    ]
    for j in range(21):
        fake = w.copy()
        fake[j] += 1
        bad.append((wilkinson, (fake,)))
    for check, args in bad:
        try:
            check(*args)
        except ValueError:
            continue
        raise ValueError(f"undetected fault in {check.__name__}")
    return len(bad)
