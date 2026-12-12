"""Finite certificates for Kostka support and the Jacobi–Trudi identity."""

from itertools import product, zip_longest
from math import prod


def semistandard(shape, alphabet, content=None):
    """Fill each row from the left with labels 1 through alphabet."""
    cells = [(i, j) for i, width in enumerate(shape) for j in range(width)]
    rows = [[0] * width for width in shape]
    remaining = list(content) if content is not None else None

    def fill(index):
        if index == len(cells):
            yield tuple(map(tuple, rows))
            return
        i, j = cells[index]
        lower = rows[i][j - 1] if j else 1
        if i:
            lower = max(lower, rows[i - 1][j] + 1)
        for label in range(lower, alphabet + 1):
            if remaining is not None:
                if not remaining[label - 1]:
                    continue
                remaining[label - 1] -= 1
            rows[i][j] = label
            yield from fill(index + 1)
            if remaining is not None:
                remaining[label - 1] += 1

    yield from fill(0)


def strip_count(shape, content):
    """Delete the largest label. Its cells form a horizontal strip."""
    if not content:
        return int(not shape)
    # Each surviving width lies between two successive original widths.
    choices = [range(lo, hi + 1) for lo, hi in zip(shape[1:] + (0,), shape)]
    target = sum(shape) - content[-1]
    return sum(
        strip_count(tuple(w for w in widths if w), content[:-1])
        for widths in product(*choices)
        if sum(widths) == target
    )


def first_deficit(shape, content):
    """A return value k proves the first k rows cannot hold labels 1..k."""
    capacity = 0
    for k, (width, copies) in enumerate(zip_longest(shape, content, fillvalue=0), 1):
        capacity += width - copies
        if capacity < 0:
            return k
    return None


def greedy_witness(shape, content):
    """Fill one horizontal strip at a time, from the largest label down."""
    widths = [*shape, 0]
    rows = [[0] * width for width in shape]
    for label in range(len(content), 0, -1):
        remaining = content[label - 1]
        # The row gaps must be measured before removing any of this strip.
        before = widths.copy()
        for i in reversed(range(len(shape))):
            take = min(remaining, before[i] - before[i + 1])
            widths[i] -= take
            rows[i][widths[i]:before[i]] = [label] * take
            remaining -= take
        if remaining:
            raise ValueError("horizontal strip does not fit")
    return tuple(map(tuple, rows))


def check_kostka(shape, content, count, witness, deficit):
    if count != strip_count(shape, content):
        raise ValueError("horizontal-strip count mismatch")
    if (count > 0) != (deficit is None):
        raise ValueError("dominance mismatch")
    if not count:
        if witness is not None or not 1 <= deficit <= len(content):
            raise ValueError("invalid obstruction")
        if (sum(shape[:deficit]) >= sum(content[:deficit])
                or any(sum(shape[:k]) < sum(content[:k]) for k in range(1, deficit))):
            raise ValueError("incorrect first deficient prefix")
        return
    if witness is None or tuple(map(len, witness)) != shape:
        raise ValueError("witness shape mismatch")
    labels = [i for i, copies in enumerate(content, 1) for _ in range(copies)]
    if sorted(value for row in witness for value in row) != labels:
        raise ValueError("witness content mismatch")
    if any(tuple(sorted(row)) != row for row in witness):
        raise ValueError("decreasing witness row")
    for upper, lower in zip(witness, witness[1:]):
        if any(a >= b for a, b in zip(upper, lower)):
            raise ValueError("non-strict witness column")


def kostka_records(shapes):
    """Certify every ordered pair of partitions of one size."""
    for shape, content in product(shapes, repeat=2):
        fillings = list(semistandard(shape, len(content), content))
        count = len(fillings)
        deficit = first_deficit(shape, content)
        witness = greedy_witness(shape, content) if deficit is None else None
        if witness is not None and witness not in fillings:
            raise ValueError("greedy witness absent from direct enumeration")
        check_kostka(shape, content, count, witness, deficit)
        yield dict(shape=shape, content=content, kostka=count,
                   witness=witness, deficit=deficit)


def jacobi_trudi(shape, x):
    # Ascending degrees multiply the series by (1 - value*t)^(-1).
    h = [1] + [0] * (shape[0] + len(shape) - 1)
    for value in x:
        for degree in range(1, len(h)):
            h[degree] += value * h[degree - 1]
    return [
        [h[width - i + j] if width - i + j >= 0 else 0 for j in range(len(shape))]
        for i, width in enumerate(shape)
    ]


def bareiss(matrix):
    """Fraction-free elimination with row exchanges and checked division."""
    a = [list(row) for row in matrix]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("matrix must be square")
    sign = previous = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = next((i for i in range(k + 1, n) if a[i][k]), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], remainder = divmod(numerator, previous)
                if remainder:
                    raise ArithmeticError("inexact Bareiss division")
        previous = pivot
    return sign * a[-1][-1] if n else 1


def check_schur(shape, x, matrix):
    determinant = bareiss(matrix)
    total = count = 0
    for tableau in semistandard(shape, len(x)):
        total += prod(x[label - 1] for row in tableau for label in row)
        count += 1
    if total != determinant:
        raise ValueError(f"Jacobi–Trudi mismatch for {shape}, {x}")
    return dict(shape=shape, x=x, matrix=matrix, determinant=determinant,
                sum=total, tableaux=count)


# At degree <= 7 the grid determines the polynomial in three variables
# by interpolation at x_3 = 1 followed by homogenization.
POINTS = tuple((a, b, 1) for a, b in product(range(-3, 5), repeat=2)) + (
    (-2,), (-1, 1), (0, 0, 0), (-2, 0, 1, 3), (-2, 1, -2, 0, 4),
    (2**70 + 1, -(2**60), 1, 2, -1, 0), (1,) * 7, (-2, 4, -3, 7, -1, 2, 3),
)


def schur_records(shapes):
    for shape, x in product(shapes, POINTS):
        yield check_schur(shape, x, jacobi_trudi(shape, x))


def mutations():
    """Inject false counts, broken tableaux, bad prefixes and matrix entries."""
    shape = (2, 1)
    content = (1, 1, 1)
    valid = ((1, 2), (3,))
    check_kostka(shape, content, 2, valid, None)
    check_kostka((3, 3), (4, 1, 1), 0, None, 1)
    check_kostka((4, 1, 1), (3, 3), 0, None, 2)
    faults = [
        (shape, content, 1, valid, None),
        (shape, content, 2, valid, 1),
        (shape, content, 2, None, None),
        (shape, content, 2, ((1, 2, 3),), None),
        (shape, content, 2, ((1, 1), (3,)), None),
        (shape, content, 2, ((2, 1), (3,)), None),
        (shape, content, 2, ((2, 3), (1,)), None),
        (shape, (2, 1), 1, ((1, 2), (1,)), None),
        ((3, 3), (4, 1, 1), 0, None, None),
        ((4, 1, 1), (3, 3), 0, None, 1),
        ((3, 3), (4, 1, 1), 0, valid, 1),
    ]
    for args in faults:
        try:
            check_kostka(*args)
        except ValueError:
            continue
        raise RuntimeError(f"accepted corrupted Kostka certificate {args}")

    x = (2, 3, 5)
    check_schur(shape, x, jacobi_trudi(shape, x))
    for i, j in product(range(2), repeat=2):
        matrix = jacobi_trudi(shape, x)
        matrix[i][j] += 1
        try:
            check_schur(shape, x, matrix)
        except ValueError:
            continue
        raise RuntimeError(f"accepted corrupted matrix entry {(i, j)}")
    return len(faults) + 4
