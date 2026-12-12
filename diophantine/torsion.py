"""Full rational torsion from an addition table and two reductions."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from .common import require


# d, n, A, B, P of order n, Q of order d. None is the point at infinity.
_EXAMPLES = (
    (1, 1, -1, 1, None, None),
    (1, 2, -2, 0, (0, 0), None),
    (1, 3, 0, 4, (0, 2), None),
    (1, 4, -2, 1, (0, 1), None),
    (1, 5, -432, 8208, (24, 108), None),
    (1, 6, 0, 1, (2, 3), None),
    (1, 7, -43, 166, (3, 8), None),
    (1, 8, 1269, 127386, (-15, 324), None),
    (1, 9, -219, 1654, (11, 24), None),
    (1, 10, -58347, 3954150, (3, 1944), None),
    (1, 12, -1947, 108214, (-37, 360), None),
    (2, 2, -1, 0, (-1, 0), (1, 0)),
    (2, 4, -351, 1890, (-3, 54), (6, 0)),
    (2, 6, -24003, 1296702, (39, 648), (111, 0)),
    (2, 8, -1386747, 368636886, (-933, 29160), (282, 0)),
)


def add_points(A, left, right):
    """Add two rational points on the same nonsingular short equation."""
    if left is None:
        return right
    if right is None:
        return left
    x, y = map(Fraction, left)
    u, v = map(Fraction, right)
    if x == u:
        if y == -v:
            return None
        slope = (3 * x * x + A) / (2 * y)
    else:
        slope = (y - v) / (x - u)
    X = slope * slope - x - u
    return X, slope * (x - X) - y


def _prime(p):
    return 5 <= p <= 97 and all(p % i for i in range(2, isqrt(p) + 1))


def _counts(A, B, delta):
    for p in range(5, 98, 2):
        if _prime(p) and delta % p:
            # Euler's criterion gives zero, one or two lifts per x.
            count = 1 + sum((1 + pow(x**3 + A*x + B, (p-1)//2, p)) % p
                            for x in range(p))
            yield p, count


def _pair(A, B, delta, target):
    for (p, r), (q, s) in combinations(_counts(A, B, delta), 2):
        if s % p and r % q and gcd(r, s) == target:
            return p, r, q, s
    raise ValueError("no pair of reductions proves the full order")


def _encode(point):
    if point is None:
        return [0, 0, 0]
    x, y = point
    require(x.denominator == y.denominator == 1, "non-integral multiple")
    return [1, x.numerator, y.numerator]


def _sums(A, B):
    """Additional rational identities on y²=x³−x+1, away from torsion."""
    if (A, B) != (-1, 1):
        return [0]
    P = (0, 1)
    twice = add_points(A, P, P)
    triple = add_points(A, P, twice)
    result = [4]
    for left, right in ((P, P), (P, twice), (twice, twice), (triple, P)):
        points = left, right, add_points(A, left, right)
        for h in range(2, 33):
            scaled = [t for x, y in points for t in (x*h**2, y*h**3)]
            if all(t.denominator == 1 for t in scaled):
                result.extend([h, *(t.numerator for t in scaled)])
                break
        else:
            raise ValueError("rational point scale too large")
    return result


def generate():
    for d, n, A, B, P, Q in _EXAMPLES:
        delta = -16 * (4*A**3 + 27*B**2)
        result = [d, n, A, B, delta, *_pair(A, B, delta, d*n)]
        for i in range(d):
            point = Q if i else None
            for _ in range(n):
                result.extend(_encode(point))
                point = add_points(A, point, P)
        result.extend(_sums(A, B))
        yield f"torsion-{d}-{n:02d}", result


def _point(A, B, delta, z, x, y):
    if z == 0:
        require(x == y == 0, "noncanonical infinity")
        return None
    require(z == 1 and max(abs(x), abs(y)) <= 10**9, "bad affine data")
    require(y*y == x**3 + A*x + B, "off the curve")
    if y:
        require(delta % (y*y) == 0 and (delta // -16) % (y*y) == 0,
                "Lutz–Nagell divisibility")
    return x, y


def _reduction(A, B, delta, p, count):
    require(_prime(p) and delta % p, "need a good prime")
    lifts = [0] * p
    for y in range(p):
        lifts[y*y % p] += 1
    size = 1 + sum(lifts[(x**3 + A*x + B) % p] for x in range(p))
    require(size == count, "wrong reduction count")


def _check_sum(A, B, h, *coordinates):
    require(2 <= h <= 32 and all(abs(t) <= 10**9 for t in coordinates), "sum bounds")
    points = []
    for i in range(0, 6, 2):
        x = Fraction(coordinates[i], h**2)
        y = Fraction(coordinates[i + 1], h**3)
        require(y*y == x**3 + A*x + B, "bad rational point")
        points.append((x, y))
    require(any(t.denominator > 1 for point in points for t in point), "integral sum")
    require(add_points(A, points[0], points[1]) == points[2], "bad rational sum")


def verify(values):
    require(type(values) is list and all(type(x) is int for x in values), "expected integers")
    require(len(values) >= 9)
    d, n, A, B, delta, p, r, q, s = values[:9]
    require((d == 1 and n in (*range(1, 11), 12)) or
            (d == 2 and n in (2, 4, 6, 8)), "unsupported invariant factors")
    end = 9 + 3*d*n
    require(len(values) > end and 0 <= values[end] <= 4, "wrong table length")
    require(len(values) == end + 1 + 7*values[end], "wrong sum length")
    require(max(abs(A), abs(B)) <= 10**9, "coefficient bound")
    require(delta == -16 * (4*A**3 + 27*B**2) != 0, "bad discriminant")

    points = [_point(A, B, delta, *values[i:i+3]) for i in range(9, end, 3)]
    require(points[0] is None and len(set(points)) == d*n, "identity or injectivity")
    for i, left in enumerate(points):
        a, b = divmod(i, n)
        for j, right in enumerate(points):
            u, v = divmod(j, n)
            image = points[((a+u) % d)*n + (b+v) % n]
            require(add_points(A, left, right) == image, "addition table mismatch")

    _reduction(A, B, delta, p, r)
    _reduction(A, B, delta, q, s)
    require(p < q and s % p and r % q, "residue characteristic obstruction")
    require(gcd(r, s) == d*n, "full torsion unproved")
    for i in range(end + 1, len(values), 7):
        _check_sum(A, B, *values[i:i+7])


def mutations(values):
    """Include sound smaller subgroups with deliberately false full orders."""
    d, n = values[:2]
    for i, label in ((4, "discriminant"), (6, "first-count"), (8, "second-count")):
        mutant = values.copy()
        mutant[i] += 1
        yield label, mutant
    if n == 1:
        # Both counts are true and coprime, but 5 divides #E(F_31).
        yield "characteristic-gap", values[:7] + [31, 35] + values[9:]
    elif (d, n) == (1, 2):
        yield "singular-cubic", values[:2] + [0, 0, 0] + values[5:]
    else:
        yield "repeated-prime", values[:7] + values[5:7] + values[9:]
    if n == 1:
        yield "nondividing-square", values[:9] + [1, 3, 5] + values[12:]
        for j in range(values[12]):
            mutant = values.copy()
            mutant[19 + 7*j] *= -1
            yield f"negated-sum-{j+1}", mutant
        return
    if d == 2:
        yield "dependent-generators", values[:9+3*n] + values[9:9+3*n] + [0]
        yield "wrong-full-order", [1] + values[1:9+3*n] + [0]
    else:
        # Dividing the order by its smallest prime factor leaves a genuine
        # subgroup. Every pair sum still agrees, only maximality fails.
        step = next(k for k in range(2, n+1) if n % k == 0)
        subset = [t for i in range(9, 9+3*n, 3*step) for t in values[i:i+3]]
        yield "wrong-full-order", [1, n//step] + values[2:9] + subset + [0]
    if n >= 4:
        yield "wrong-multiple", values[:12] + values[15:18] + values[12:15] + values[18:]
