#!/usr/bin/env python3
"""Universal even-order reduction. Read BOUNDS.md for the inequalities."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import isqrt
import sys


ORDERS = (22, 34, 58)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def block(n, m, z=2):
    return (n - z)**(m - 1) * (n + (m - 1) * z) if m else 1


def threshold(n):
    # Squared determinant for two matching two-edge stars.
    h, d = n // 2, n - 2
    return ((2*n - 2) * d**(h-1) - 64 * (h-3) * d**(h-3))**2


def multiple_large(n, m):
    """Two or more |6| entries, or any |10| entry. Count unordered pairs."""
    scale = 1 << 24
    bound = isqrt(4 * scale**2 + 128 * scale**2 // (m * (m - 1)))
    return block(n, m, Q(bound, scale))


def small_det(a):
    """Leibniz expansion on at most five vertices."""
    total = 0
    for perm in permutations(range(len(a))):
        value = 1
        for i, j in enumerate(perm):
            value *= a[i][j]
            for prev in perm[:i]:
                if prev > j:
                    value = -value
        total += value
    return total


def single_large(n, m, size):
    """Extend a 2, 3 or 4 vertex core containing the unique large entry."""
    core = [[n if i == j else 2 for j in range(size)] for i in range(size)]
    core[0][1] = core[1][0] = 6
    if size > 2:
        core[-1][-2] = core[-2][-1] = -2
    a = small_det(core)
    b = max(small_det([row + [u] for row, u in zip(core, col)] + [list(col) + [n]])
            for col in product((-2, 2), repeat=size))
    d, r = n - 2, m - size
    require(r >= 1 and 0 <= b - d*a <= 2*a, "core range")
    return d**(r - 1) * (d*a + r*(b - d*a))


def triangle_weight(n, m):
    radius = n - 2 + m
    return 96 * sum(Q((j + 1) * m**(2*j),
                      (3 + 2*j) * radius**(3 + 2*j)) for j in range(3))


def degree_sequences(total, cap, slots):
    if total == 0:
        yield ()
    elif total <= cap * slots:
        for d in range(min(total, cap), 0, -1):
            for rest in degree_sequences(total - d, d, slots - 1):
                yield (d,) + rest


def realize(degrees, start=0, colors=None):
    """Sort tied vertices by incidence with the already chosen rows."""
    if not degrees:
        yield ()
        return
    degree, *tail = degrees
    colors = (degrees if colors is None else colors)[1:]
    possible = [i for i, d in enumerate(tail) if d > 0]
    for group in combinations(possible, degree):
        if any(i and colors[i] == colors[i-1] and i-1 not in group for i in group):
            continue
        remaining = tail.copy()
        edges = []
        for i in group:
            remaining[i] -= 1
            edges.append((start, start + i + 1))
        new = [2*c + int(i in group) for i, c in enumerate(colors)]
        for suffix in realize(remaining, start + 1, new):
            yield tuple(edges) + suffix


def incidence(m, edges):
    """First and second power sums of negative triangle counts at pairs."""
    mask = [0] * m
    for i, j in edges:
        mask[i] |= 1 << j
        mask[j] |= 1 << i
    total, square = 0, 0
    for i, j in combinations(range(m), 2):
        t = (mask[i] ^ mask[j]).bit_count()
        if mask[i] & (1 << j):
            t = m - t
        total += t
        square += t * t
    return total // 3, square


def graphs(n, m, budget):
    """Switching representatives. Keeping extra isomorphic copies is safe."""
    a = triangle_weight(n, m)
    b = 32 / (n - 2 + Q(6*m, 5))**4
    limit = budget // a
    for e in range((3 * limit) // m + 1):
        for degrees in degree_sequences(2 * e, (m - 1) // 2, m):
            lower = m * e - sum(d * d for d in degrees)
            if lower > limit:
                continue
            for edges in realize(degrees):
                t, s = incidence(m, edges)
                if 3*t < m*e:
                    continue
                cost = a*t + b*s
                if cost + cost**2 / 2 <= budget:
                    yield cost, edges


def patterns(n, m, budget):
    """Each item gives an upper bound on relative determinant and edits."""
    for cost, edges in graphs(n, m, budget):
        yield 1 / (1 + cost + cost**2 / 2), tuple((i, j, -2) for i, j in edges)
    top = block(n, m)
    require(m >= 5 and multiple_large(n, m) * (1 + budget) < top, "multiple large")
    for size in (3, 4):
        require(single_large(n, m, size) * (1 + budget) < top, "unbalanced large")
    bound = single_large(n, m, 2)
    require(bound * (1 - Q(16, n**2)) * (1 + budget) < top, "large with cross")
    if bound * (1 + budget) >= top:
        yield Q(bound, top), ((0, 1, 6),)


def endpoints(edits):
    # Labeled active vertices and one representative of all isolated vertices.
    return range(max((j for _, j, _ in edits), default=-1) + 2)


def order_cases(n):
    cut = threshold(n)
    extremum = block(n, n // 2)**2
    for factor in (1 - Q(64, n**2), 1 / (1 + Q(48, (n + 4)**2)),
                   1 - Q(32, n**2 - 4) + Q(256, (n**2 - 4)**2)):
        require(extremum * factor < cut, "cross estimate")
    for q in range(n // 2, -1, -1):
        p = n - q
        top = block(n, p) * block(n, q)
        if top < cut:
            continue
        budget = Q(top, cut) - 1
        left = list(patterns(n, p, budget))
        right = left if p == q else list(patterns(n, q, budget))
        for a, u in left:
            for b, v in right:
                cap = top * a * b
                if cap < cut or (p == q and u < v):
                    continue
                edits = u + tuple((p+i, p+j, w) for i, j, w in v)
                yield n, (p, q), edits
                if cap * (1 - Q(16, n**2)) >= cut:
                    for i, j in product(endpoints(u), endpoints(v)):
                        if i < p and j < q:
                            cross = ((i, p+j, 4),)
                            yield n, (p, q), tuple(sorted(edits + cross))
                if cap * (1 - Q(32, n * (n + 2))) >= cut:
                    require(not edits, "two crosses with defects")
                    for sign in (-4, 4):
                        yield n, (p, q), ((0, p, 4), (0, p+1, sign))
                        if p != q:
                            yield n, (p, q), ((0, p, 4), (1, p, sign))


def cases():
    for n in ORDERS:
        yield from order_cases(n)


def prefix(case):
    n, parts, edits = case
    change = ",".join(f"{i}:{j}:{value}" for i, j, value in edits) or "-"
    return f"{n} {parts[0]},{parts[1]} {change}"


def dual(case):
    """Discharge a determinant with exactly one remaining switching type."""
    n, (p, q), edits = case
    support = (n + 2) // 2
    if edits in (((0, 1, -2),), ((0, 1, -2), (p, p+1, -2))):
        require(min(p, q) > 3 and 2*len(edits) < support, "edge support")
        return
    star = ((0, 1, -2), (0, 2, -2))
    classes = [1, 2, p-3]
    if edits == star:
        classes += [q]
    else:
        require(edits == star + ((p, p+1, -2), (p, p+2, -2)), "unknown type")
        classes += [1, 2, q-3]
    require(min(classes) > 0, "empty class")
    # The leaf indicator has image in {0,+2,-2} on each class. The
    # pointwise product with the center image, divided by two, is in
    # {0,+1,-1} with the same support. Its required sum is -2.
    for signs in product((-1, 0, 1), repeat=len(classes)):
        if sum(w for w, s in zip(classes, signs) if s) == support:
            require(sum(w*s for w, s in zip(classes, signs)) != -2, "star support")


def verify(path):
    expected = {prefix(c): c for c in cases()}
    seen = set()
    passing = {}
    counts = {n: dict(generated=0, below=0, N=0, D=0, H=0, P=0) for n in ORDERS}
    with open(path, encoding="ascii") as f:
        for line in f:
            nstr, parts, edits, det, _, _, verdict = line.split()
            key = f"{nstr} {parts} {edits}"
            if key not in expected:
                continue
            require(key not in seen, "duplicate bound case")
            seen.add(key)
            n = int(nstr)
            row = counts[n]
            row["generated"] += 1
            if int(det) < threshold(n):
                row["below"] += 1
            else:
                require(verdict in ("N", "D", "H", "P"), "unknown status")
                row[verdict] += 1
                if verdict == "P":
                    require((n, det) not in passing, "ambiguous dual")
                    passing[n, det] = expected[key]
    require(seen == expected.keys(), "missing bound case")
    for c in passing.values():
        dual(c)
    for n, row in counts.items():
        upper = isqrt(threshold(n) - 1) >> (n-1)
        values = [isqrt(int(d)) >> (n-1) for order, d in passing if order == n]
        peak = str(max(values)) if values else f"<={upper}"
        print(n, "relaxed", peak, "upper", upper,
              " ".join(f"{k}={v}" for k, v in row.items()))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: bounds.py --cases | VERIFIED_GRAM_FILE")
    if sys.argv[1] == "--cases":
        for case in cases():
            print(prefix(case))
    else:
        verify(sys.argv[1])
