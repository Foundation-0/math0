"""Direct statistics and independent counts by the signed statistic."""

from collections import Counter

from .checks import expect_rejection, require
from .maps import conjugate
from .series import PROGRESSIONS

ENUM_LIMIT = 28
LIMIT = 200
RANK_FAILURES = {
    6: [1, 2, 1, 1, 0, 1, 1, 0, 1, 1, 2],
    17: [29, 29, 28, 26, 26, 25, 25, 26, 26, 28, 29],
}


def partitions(n, maximum=None):
    if n == 0:
        yield ()
        return
    ceiling = n if maximum is None else min(n, maximum)
    for head in range(ceiling, 0, -1):
        for tail in partitions(n - head, head):
            yield (head,) + tail


def validate(n, shapes, expected):
    require(len(shapes) == expected == len(set(shapes)), f"enumeration at {n}")
    for shape in shapes:
        require(all(type(x) is int and x > 0 for x in shape)
                and sum(shape) == n
                and all(x >= y for x, y in zip(shape, shape[1:])),
                f"invalid partition of {n}")


def rank(shape):
    return (shape[0] - len(shape)) if shape else 0


def crank(shape):
    ones = shape.count(1)
    if ones:
        return sum(part > ones for part in shape) - ones
    return shape[0] if shape else 0


def rank_counts(limit):
    """Delete the top row and left column, leaving an a by b rectangle."""
    result = [Counter() for _ in range(limit + 1)]
    result[0][0] = 1
    rectangles = [[1] + [0] * limit for _ in range(limit)]
    for a in range(limit):
        for b in range(limit - a):
            minimum = a + b + 1
            bounds = rectangles[b]
            if a and b:
                # Either < a rows, or a full first column that we can strip.
                for j in range(a, limit - minimum + 1):
                    bounds[j] += rectangles[b - 1][j - a]
            for j in range(limit - minimum + 1):
                if bounds[j]:
                    result[minimum + j][b - a] += bounds[j]
    return result


def crank_counts(limit):
    result = [Counter() for _ in range(limit + 1)]
    result[0][0] = 1
    small = [1] + [0] * limit
    for ones in range(1, limit + 1):
        if ones >= 2:
            # Include parts 2..ones. With no ones, mark one largest part.
            for j in range(ones, limit + 1):
                small[j] += small[j - ones]
                if small[j - ones]:
                    result[j][ones] += small[j - ones]

        # With ones present and t larger parts, subtract ones+1 from
        # each of the t. The remaining t rows have columns of height <= t.
        ways = small.copy()
        for t in range((limit - ones) // (ones + 1) + 1):
            minimum = ones + t * (ones + 1)
            if t:
                for j in range(t, limit - minimum + 1):
                    ways[j] += ways[j - t]
            for j in range(limit - minimum + 1):
                if ways[j]:
                    result[minimum + j][t - ones] += ways[j]
    return result


def histogram(distribution, modulus):
    bins = [0] * modulus
    for value, count in distribution.items():
        bins[value % modulus] += count
    return bins


def check_split(n, p, m, ranks, cranks):
    require(len(ranks) == len(cranks) == m and sum(ranks) == sum(cranks) == p,
            f"wrong histogram size or total at {n} mod {m}")
    if (m, n % m) in PROGRESSIONS:
        equal = [p // m] * m
        require(cranks == equal, f"crank split at {n} mod {m}")
        if m in (5, 7):
            require(ranks == equal, f"rank split at {n} mod {m}")
        else:
            require(ranks != equal, f"missing rank obstruction at {n}")
            if n in RANK_FAILURES:
                require(ranks == RANK_FAILURES[n], f"rank histogram at {n}")


def check_objects(rows, ranks, cranks):
    # A histogram cannot detect a permutation of the assigned statistics.
    for shape, r, c in rows:
        columns = conjugate(shape)
        height, second = (columns + (0, 0))[:2]
        ones = height - second
        larger = columns[ones] if ones < len(columns) else 0
        require(r == len(columns) - height, "rank by columns")
        require(c == (larger - ones if ones else len(columns)), "crank by columns")
    require(Counter(row[1] for row in rows) == ranks, "object ranks")
    require(Counter(row[2] for row in rows) == cranks, "object cranks")


def certificates(counts):
    ranks = rank_counts(LIMIT)
    cranks = crank_counts(LIMIT)
    objects = []
    histograms = []
    for n in range(LIMIT + 1):
        if n <= ENUM_LIMIT:
            shapes = list(partitions(n))
            validate(n, shapes, counts[n])
            entries = [(s, rank(s), crank(s)) for s in shapes]
            check_objects(entries, ranks[n], cranks[n])
            objects.append(dict(n=n, count=len(shapes), entries=entries))
        for m, _ in PROGRESSIONS:
            r = histogram(ranks[n], m)
            c = histogram(cranks[n], m)
            check_split(n, counts[n], m, r, c)
            histograms.append(dict(n=n, modulus=m, rank=r, crank=c))
    return {"statistics": objects, "histograms": histograms}


def mutation_tests():
    tests = 0
    for shapes in ([(2,), (2,)], [(2,)], [(1, 1), (2, 0)], [(2,), (1, 2)]):
        tests += expect_rejection(validate, 2, shapes, 2)
    tests += expect_rejection(validate, 3, [(1, 2)], 1)
    # Each swap leaves both histograms unchanged.
    tests += expect_rejection(check_objects, [((2,), -1, 2), ((1, 1), 1, -2)],
                              Counter([1, -1]), Counter([2, -2]))
    tests += expect_rejection(check_objects, [((2,), 1, -2), ((1, 1), -1, 2)],
                              Counter([1, -1]), Counter([2, -2]))
    entries = [((2, 1, 1), -1, -2)]
    tests += expect_rejection(check_objects, entries, Counter([1]), Counter([-2]))
    tests += expect_rejection(check_objects, entries, Counter([-1]), Counter([-1]))
    for m, n in PROGRESSIONS:
        equal = [1] * m
        skew = [0, 2] + equal[2:]
        actual = RANK_FAILURES.get(n, equal)
        tests += expect_rejection(check_split, n, m, m, actual, skew)
        tests += expect_rejection(check_split, n, m, m, equal if m == 11 else skew, equal)
    tests += expect_rejection(check_split, 17, 297, 11, [27] * 11, [27] * 11)
    tests += expect_rejection(check_split, 17, 297, 11, [26, 28] + [27] * 9, [27] * 11)
    return tests
