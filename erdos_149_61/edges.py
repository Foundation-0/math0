"""Evaluate the pentagon formulae by part sizes, rectangles and deleted walks."""

from functools import cache
from itertools import combinations, product


def component(code):
    # Return the two orders, number of holes, minimum hole degrees by shore,
    # integral savings and twice the fractional savings on the internal cells.
    if code > 100:
        n = code - 100
        if n == 3:
            return n, n, 6, 2, 2, 2, 4
        cells = n * (n - 2)
        return n, n, 2 * n, 2, 2, cells // 2, cells
    size = abs(code)
    large = (size + 1) // 2
    small = size // 2
    pairs = (large - 1) * (large - 2) // 2
    # A missing shore does not participate in its minimum.
    x, y = (large, small) if code > 0 else (small, large)
    return (x, y, size - 1, minimum(x, y), minimum(y, x), pairs, 2 * pairs)


def minimum(x, y):
    if x == 0:
        return 3
    if y == 0:
        return 0
    return 2 if x < y else 1


def exact(codes, c, d, e):
    parts = [component(k) for k in codes]
    a, b, holes, left, right, savings, doubled = zip(*parts)
    u, v = sum(a), sum(b)
    delta = max(u + d, v + d, c + e, v + e - min(left), u + c - min(right))
    edges = u * v - sum(holes) + u * e + v * c + d * (c + e)
    exterior = sum(min(x * e, y * c) for x, y in zip(a, b))
    cross = sum(min(a[i] * b[j], a[j] * b[i]) for i, j in combinations(range(len(parts)), 2))
    base = edges - exterior - cross
    integral = base - sum(savings)
    fractional2 = 2 * base - sum(doubled)
    defects = sum(k >= 105 and k % 2 for k in codes)
    if 2 * integral - fractional2 != defects or integral > budget(delta):
        raise ArithmeticError("gap or palette mismatch")
    return [codes, c, d, e, edges, delta, integral, fractional2]


def compute():
    singles = list(range(2, 15)) + list(range(102, 112))
    labels = (1, -1, 2, 3, -3, 4, 5, -5, 6, 102, 103, 104, 105)
    inputs = [[k] for k in singles]
    inputs += [
        [i, j]
        for h, i in enumerate(labels)
        for j in labels[h:]
        if [i, j] not in ([1, 1], [-1, -1])
    ]
    inputs += [[105] * 3, [1, -1, 5, -7, 105], [103] * 3 + [104], [105, 107, 109]]
    return [
        exact(codes, *sizes)
        for codes in inputs
        for sizes in ((1, 2, 3), (3, 1, 1), (2, 3, 2))
    ]


def budget(delta):
    return delta**2 + (delta // 2) ** 2


@cache
def patterns(a, b, transpose=False):
    """For each relation, maximise |X| for prescribed |Y| in X times Y."""
    links = []
    for bits in range(1 << (a * b)):
        # Keep repeated columns. All labellings count.
        cols = [(bits >> (j * a)) % (1 << a) for j in range(b)]
        if transpose:
            cols = [sum(((bits >> (i * b + j)) & 1) << i for i in range(a)) for j in range(b)]
        row_degree = max(sum((col >> i) & 1 for col in cols) for i in range(a))
        profile = [a]
        for r in range(1, b + 1):
            best = 0
            for subset in combinations(cols, r):
                intersection = (1 << a) - 1
                for col in subset:
                    intersection &= col
                best = max(best, intersection.bit_count())
            profile.append(best)
        links.append((bits.bit_count(), row_degree, profile))
    return links


def exterior():
    data = bytearray()
    rows = []
    for a, b in product(range(1, 5), repeat=2):
        if a * b > 12:
            continue
        count = tight = total = degree_sum = 0
        for size, deg, profile in patterns(a, b, transpose=True):
            for c, e in product(range(1, 4), repeat=2):
                best = max(x * e + y * c for y, x in enumerate(profile))
                for d in range(1, 4):
                    degree = max(a + d, b + d, c + e, deg + e, profile[1] + c)
                    used = size + d * (c + e) + best
                    if used > budget(degree):
                        raise ArithmeticError("one-link palette")
                    count += 1
                    tight += int(used == budget(degree))
                    data.extend((degree, used))
                    total += used
                    degree_sum += degree
        rows.append([a, b, count, tight, total, degree_sum])
    return rows, bytes(data)


def two_links():
    data = bytearray()
    rows = []
    for a, b, c, d in product(range(1, 4), repeat=4):
        if a * b + c * d > 11:
            continue
        count = tight = total = degree_sum = 0
        for (p, da, left), (q, dd, right) in product(patterns(a, b), patterns(d, c)):
            fixed = max(a + d, left[1] + c, right[1] + b)
            for e in range(1, 4):
                degree = max(fixed, max(da, dd) + e)
                best = max(
                    e * (x + w) + y * z
                    for y, x in enumerate(left)
                    for z, w in enumerate(right)
                )
                used = p + q + best
                if used > budget(degree):
                    raise ArithmeticError("two-link palette")
                count += 1
                tight += int(used == budget(degree))
                data.extend((degree, used))
                total += used
                degree_sum += degree
        rows.append([a, b, c, d, count, tight, total, degree_sum])
    return rows, bytes(data)


def balanced():
    """Both deleted links are disjoint unions of cycles with a perfect matching."""
    rows = []
    examples = ((3,), (5,), (6,), (3, 5), (5, 5))
    for left, right in product(examples, repeat=2):
        r, s = sum(left), sum(right)
        gaps = sum(n >= 5 and n % 2 for n in left + right)
        # Retained cells in each link pair off fractionally, except that the
        # three surviving cells of each six-cycle take just one colour.
        internal2 = r * (r - 2) + s * (s - 2) - (left + right).count(3)
        switch = r * s // (r + s)
        for e in (switch, switch + 1, min(r, s) + 2, min(r, s) + 6):
            exterior_cost = max(r * s, e * (r + s))
            degree = max(r + s, e + max(r, s) - 2)
            twice = internal2 + 2 * exterior_cost
            cost, parity = divmod(twice + gaps, 2)
            if parity or cost > budget(degree) or 5 * gaps > degree:
                raise ArithmeticError("balanced pentagon")
            rows.append([list(left), list(right), e, degree, cost, twice])
    return rows
