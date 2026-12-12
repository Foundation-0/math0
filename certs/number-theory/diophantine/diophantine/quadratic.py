"""Integer witnesses for continued fractions and approximation constants."""

from fractions import Fraction
from math import gcd, isqrt

from .common import require


def _pell(d):
    root = isqrt(d)
    period = []
    a, b, c = root, 0, 1
    while True:
        b = c * a - b
        c = (d - b * b) // c
        a = (root + b) // c
        period.append(a)
        if a == 2 * root:
            break

    p, q, u, v = 1, 0, 0, 1
    witnesses = []
    for a in [root] + (period * (1 + len(period) % 2))[:-1]:
        p, q, u, v = a * p + u, a * q + v, p, q
        norm = p * p - d * q * q
        if abs(norm) == 1:
            witnesses.extend((norm, p, q))
    return [1, d, root, len(period), *period, *witnesses]


def _check_pell(row):
    require(len(row) >= 8)
    _, d, root, size = row[:4]
    require(2 <= d <= 1000 and 1 <= root <= 31 and root**2 < d < (root + 1)**2)
    require(1 <= size <= 100 and len(row) == 4 + size + 3 * (1 + size % 2))
    period = row[4:4 + size]
    u, v = root, d - root * root
    for i, a in enumerate(period, 1):
        require((v == 1) == (i == size), "nonprimitive period")
        require(1 <= a <= 62 and 0 <= a * v - u)
        require((a * v - u)**2 < d < ((a + 1) * v - u)**2, "bad digit")
        u = a * v - u
        v, remainder = divmod(d - u * u, v)
        require(v > 0 and remainder == 0)
    require((u, v) == (root, d - root * root), "incomplete period")

    for i in range(1 + size % 2):
        offset = 4 + size + 3 * i
        sign, x, y = row[offset:offset + 3]
        require(sign == (-1)**(size * (i + 1)) and x > 0 and y > 0)
        require(x * x - d * y * y == sign, "Pell norm")
        # Evaluate the finite continued fraction backwards to pin down the unit.
        p, q = 1, 0
        for a in reversed([root] + (period * (i + 1))[:-1]):
            p, q = a * p + q, p
        require((x, y) == (p, q), "nonfundamental solution")


def _sign(a, b, d):
    """Sign of a + b sqrt(d), with d positive and nonsquare."""
    if not b:
        return (a > 0) - (a < 0)
    if b < 0:
        return -_sign(-a, -b, d)
    return 1 if a >= 0 or a * a < b * b * d else -1


def _thresholds(d, r, s, p, q):
    # Compare |2q(sp-rq) - 2q² sqrt(d)| to s, then multiply
    # the absolute value by sqrt(d) and compare to s².
    a, b = 2 * q * (s * p - r * q), -2 * q * q
    direction = _sign(a, b, d)
    legendre = _sign(direction * a - s, direction * b, d) < 0
    sharp = _sign(direction * b * d - s * s, direction * a, d)
    return int(legendre), sharp


def _legendre(d, r, s, p, q):
    h, k, u, v = 1, 0, 0, 1
    index, n = -1, 0
    offset, div = r, s
    while k <= q:
        a = (isqrt(d) + offset) // div
        h, k, u, v = a * h + u, a * k + v, h, k
        if (h, k) == (p, q):
            index = n
            break
        n += 1
        offset = a * div - offset
        div = (d - offset * offset) // div
    return [2, d, r, s, p, q, index, *_thresholds(d, r, s, p, q)]


def _check_legendre(row):
    _, d, r, s, p, q, index, test, sharp = row
    require(2 <= d <= 1000 and isqrt(d)**2 != d)
    require(0 <= r and r * r < d and 1 <= s <= 1000 and (d - r * r) % s == 0)
    require(1 <= p <= 10**8 and 1 <= q <= 10**6 and gcd(p, q) == 1)
    require((test, sharp) == _thresholds(d, r, s, p, q), "approximation inequality")

    # The two finite expansions of p/q have different penultimate
    # convergents. Test their two open intervals without expanding alpha.
    x, y = p, q
    a, b, c, e = 1, 0, 0, 1
    n = -1
    while y:
        digit, rem = divmod(x, y)
        a, b, c, e = digit * a + b, a, digit * c + e, c
        x, y = y, rem
        n += 1
    side = _sign(q * r - p * s, q, d)
    found = -1
    for i, u, v in ((n, b, e), (n + 1, p - b, q - e)):
        if _sign((q + v) * r - (p + u) * s, q + v, d) != side:
            found = i
    require(index == found and (not test or found >= 0), "convergent index")


def _matrix(word):
    a, b, c, e = 1, 0, 0, 1
    for digit in word:
        a, b, c, e = digit * a + b, a, digit * c + e, c
    return a, b, c, e


def _markov(limit):
    # Concatenate neighbouring words, starting with the two metal ratios.
    records = [(1, 1, 1, [1, 1]), (2, 1, 1, [2, 2])]

    def descend(a, left, b, right, previous):
        m = 3 * a * b - previous
        if m <= limit:
            middle = left + right
            records.append((m, min(a, b), max(a, b), middle))
            descend(a, left, m, middle, b)
            descend(m, middle, b, right, a)

    descend(1, [1, 1], 2, [2, 2], 1)
    values = [3, limit, len(records)]
    for m, a, b, word in sorted(records):
        centers = [_matrix(word[i:] + word[:i])[2] for i in range(len(word))]
        bound = Fraction(m * m, 9 * m * m - 4)
        values.extend([m, a, b, len(word), *word, *centers,
                       bound.numerator, bound.denominator])
    return values


def _triples(limit):
    """Exhaust ordered triples via the discriminant in the largest entry."""
    triples = []
    for b in range(1, limit + 1):
        for a in range(1, b + 1):
            disc = (3 * a * b)**2 - 4 * (a * a + b * b)
            root = isqrt(disc)
            if root * root == disc:
                for twice in {3 * a * b - root, 3 * a * b + root}:
                    if twice % 2 == 0 and 2 * b <= twice <= 2 * limit:
                        triples.append((twice // 2, a, b))
    return sorted(triples)


def _phase(word):
    length = len(word)
    require(2 <= length <= 16 and length % 2 == 0)
    require(all(1 <= x <= 3 for x in word))
    for i in range(length):
        a, b, c, e = _matrix(word[i:] + word[:i])
        require(a * e - b * c == 1)
        yield c, (a + e)**2 - 4


def _check_markov(row):
    require(len(row) >= 3 and 2 <= row[1] <= 200)
    triples = _triples(row[1])
    require(len(triples) == row[2], "incomplete Markov list")
    start = 3
    previous = Fraction(1, 4)
    for m, a, b in triples:
        require(row[start:start + 3] == [m, a, b] and len(row) >= start + 4)
        length = row[start + 3]
        require(2 <= length <= 16 and len(row) >= start + 6 + 2 * length)
        start += 4
        word = row[start:start + length]
        phases = list(_phase(word))
        start += length
        centers = row[start:start + length]
        require(centers == [c for c, _ in phases] and min(centers) == m)
        require(all(disc == 9 * m * m - 4 for _, disc in phases))
        start += length
        k2 = min(Fraction(c * c, disc) for c, disc in phases)
        require(Fraction(1, 9) < k2 < previous)
        require(row[start:start + 2] == [k2.numerator, k2.denominator])
        previous = k2
        start += 2
    require(start == len(row))


def _check_gap(row):
    _, k, a, b, lo, c, e, hi, u, v, mixed_num, mixed_den = row
    require(k == 2 and (a, b, c, e) == (k, 1, k + 1, k + 1))
    for word, square in (([a, b], lo), ([c, e], hi)):
        require(max(Fraction(disc, z * z) for z, disc in _phase(word)) == square)
    # z <= (k+z)/(k+1+z) implies (k+2z)^2 <= k^2+4k.
    require(lo == k * k + 4 * k and 9 < lo < hi < (k + 2)**2)
    tail = 1 / (1 + Fraction(1, k + 2))
    require((u, v) == (tail.numerator, tail.denominator))
    mixed = k + 1 + 1 / (k + tail) + 1 / (k + 1 + tail)
    require((mixed_num, mixed_den) == (mixed.numerator, mixed.denominator))
    require(mixed * mixed > hi)


def verify(values):
    require(type(values) is list and all(type(x) is int for x in values), "expected integers")
    require(values and 1 <= values[0] <= 4, "quadratic record type")
    checks = (_check_pell, _check_legendre, _check_markov, _check_gap)
    checks[values[0] - 1](values)


def generate():
    for d in (2, 3, 5, 6, 7, 13, 61, 109, 181, 313, 421, 661):
        yield f"pell-{d}", _pell(d)
    for d, r, s, p, q in (
        (5, 1, 2, 1, 1), (5, 1, 2, 2, 1), (5, 1, 2, 987, 610),
        (2, 1, 1, 2, 1), (2, 1, 1, 5, 2), (2, 0, 1, 4, 3),
        (61, 0, 1, 125, 16), (61, 0, 1, 29718, 3805),
        (661, 0, 1, 22686845, 882416), (999, 3, 11, 1529, 486),
        (992, 0, 1, 31, 1), (992, 0, 1, 32, 1),
    ):
        yield f"legendre-{d}-{r}-{p}-{q}", _legendre(d, r, s, p, q)
    yield "markov", _markov(200)
    yield "spectrum-gap", [4, 2, 2, 1, 12, 3, 3, 13, 4, 5, 963, 266]


def mutations(values):
    def replace(i, x):
        changed = values.copy()
        changed[i] = x
        return changed

    if values[0] == 1:
        yield "Pell sign", replace(-3, -values[-3])
        yield "period digit", replace(4, values[4] + 1)
        yield "Pell norm", replace(-2, values[-2] + 1)
        if values[1] < 20:
            # The square of a valid norm-one unit still has norm one.
            x, y = values[-2:]
            yield "nonfundamental unit", values[:-2] + [2 * x * x - 1, 2 * x * y]
    elif values[0] == 2:
        yield "Legendre inequality", replace(-2, 1 - values[-2])
        yield "convergent index", replace(-3, -1 if values[-3] >= 0 else 0)
        yield "sharp constant", replace(-1, -values[-1])
    elif values[0] == 3:
        yield "missing Markov entry", replace(2, values[2] - 1)
        yield "wrong phase", replace(9, values[9] + 1)
        yield "wrong constant", replace(-1, values[-1] + 1)
    else:
        yield "endpoint square", replace(4, values[4] + 1)
        yield "mixed digits", replace(-2, values[-2] - 1)
        yield "tail bound", replace(-4, values[-4] - 1)
