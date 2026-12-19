"""Finite Young diagrams. Only the input shape is shared by the three counts."""

from functools import cache
from itertools import chain, permutations
from math import factorial, isfinite, isinf, isnan, prod
from sys import float_info


def partitions(n, ceiling=None):
    """Each possible first row determines a disjoint class of partitions."""
    if n == 0:
        yield ()
        return
    for width in range(min(n, ceiling or n), 0, -1):
        for rest in partitions(n - width, width):
            yield (width,) + rest


def conjugate(shape):
    return tuple(sum(width >= j for width in shape) for j in range(1, shape[0] + 1))


def hook_rows(shape):
    """Count the cell itself, the arm to its right and the leg below it."""
    return tuple(
        tuple(width - j + sum(r > j for r in shape[i + 1:]) for j in range(width))
        for i, width in enumerate(shape)
    )


def dimension(shape):
    hooks = hook_rows(shape)
    product = prod(prod(row) for row in hooks)
    count, remainder = divmod(factorial(sum(shape)), product)
    if remainder or count <= 0:
        raise ValueError(f"invalid hook quotient for {shape}")
    return hooks, product, count


def standard_tableaux(shape):
    """Fill the diagram in label order. No hook counts or partition recursion."""
    grid = [[0] * width for width in shape]
    n = sum(shape)

    def fill(value):
        if value > n:
            yield tuple(map(tuple, grid))
            return
        for i, row in enumerate(grid):
            # Only the leftmost blank can accept the next label.
            if row[-1]:
                continue
            j = row.index(0)
            if i and not grid[i - 1][j]:
                continue
            row[j] = value
            yield from fill(value + 1)
            row[j] = 0

    yield from fill(1)


def predecessors(shape):
    """All lower covers in Young's lattice, by removal of a southeast corner."""
    for i, width in enumerate(shape):
        if i + 1 == len(shape) or width > shape[i + 1]:
            if width == 1:
                yield shape[:-1]
            else:
                yield shape[:i] + (width - 1,) + shape[i + 1:]


@cache
def branching(shape):
    if not shape:
        return 1
    return sum(branching(smaller) for smaller in predecessors(shape))


def validate_standard(shape, tableau, labels):
    if tuple(map(len, tableau)) != shape or sorted(chain.from_iterable(tableau)) != labels:
        raise ValueError("invalid standard labels or shape")
    for row in tableau:
        if any(a >= b for a, b in zip(row, row[1:])):
            raise ValueError("invalid standard row")
    for top, bottom in zip(tableau, tableau[1:]):
        if any(a >= b for a, b in zip(top, bottom)):
            raise ValueError("invalid standard column")


def shape_record(shape, save=None):
    hooks, product, f = dimension(shape)
    dual = conjugate(shape)
    dual_f = dimension(dual)[2]
    if conjugate(dual) != shape or dual_f != f:
        raise ValueError(f"conjugation failed for {shape}")
    # Retain only this shape's set unless the RSK sweep needs it later.
    seen = set() if save is None else save
    labels = list(range(1, sum(shape) + 1))
    for tableau in standard_tableaux(shape):
        validate_standard(shape, tableau, labels)
        if tableau in seen:
            raise ValueError(f"duplicate tableau for {shape}")
        seen.add(tableau)
    direct = len(seen)
    lattice = branching(shape)
    if direct != f or lattice != f:
        raise ValueError(f"dimension mismatch {shape}: {f}, {direct}, {lattice}")
    # Independently reconstruct each leg from the column heights.
    expected = tuple(tuple(width - j + dual[j] - i - 1 for j in range(width))
                     for i, width in enumerate(shape))
    if hooks != expected:
        raise ValueError("hook matrix mismatch")
    return dict(n=sum(shape), shape=shape, conjugate=dual, hooks=hooks, product=product,
                f=f, dual_f=dual_f, enumerated=direct, branching=lattice)


def totals(n, records):
    # Count involutions independently by choosing j unordered transpositions.
    fact = factorial(n)
    involutions = sum(fact // (2**j * factorial(j) * factorial(n - 2*j))
                      for j in range(n // 2 + 1))
    first = sum(r["f"] for r in records)
    second = sum(r["f"] ** 2 for r in records)
    if first != involutions or second != fact:
        raise ValueError(f"dimension sums failed for n={n}")
    result = dict(n=n, partitions=len(records), sum_f=first, sum_f_squared=second,
                  involutions=involutions, factorial=fact)
    if n <= 7:
        direct = sum(all(p[p[i]] == i for i in range(n))
                     for p in permutations(range(n)))
        if direct != first:
            raise ValueError(f"involution enumeration failed for n={n}")
        result["involutions_enumerated"] = direct
    return result


def binary64_records():
    """Keep all deliberately inexact arithmetic out of the integer certificates."""
    if (float_info.radix, float_info.mant_dig, float_info.max_exp) != (2, 53, 1024):
        raise RuntimeError("binary64 required for the floating-point witnesses")
    cases = [
        ((15, 8), "fractional"),
        ((29, 1), "fractional"),
        ((20, 10), "fractional"),
        ((20, 15, 10, 5), "wrong-integer"),
        ((170, 1), "factorial-overflow"),
        ((171, 1), "both-overflow"),
    ]
    for shape, kind in cases:
        n = sum(shape)
        hooks, product, f = dimension(shape)
        if branching(shape) != f:
            raise ValueError(f"witness dimension mismatch for {shape}")
        # Model a naive implementation with one rounded multiply per factor.
        numerator = prod(range(1, n + 1), start=1.0)
        denominator = prod((h for row in hooks for h in row), start=1.0)
        value = numerator / denominator
        conditions = {
            "fractional": isfinite(value) and not value.is_integer(),
            "wrong-integer": isfinite(value) and value.is_integer() and value != f,
            "factorial-overflow": isinf(numerator) and isfinite(denominator) and isinf(value),
            "both-overflow": isinf(numerator) and isinf(denominator) and isnan(value),
        }
        if not conditions[kind] or factorial(n) <= 2**53:
            raise ValueError(f"expected {kind} at {shape}")
        # Hex strings preserve the bits of finite results and keep JSON standard.
        yield dict(n=n, shape=shape, kind=kind, factorial=factorial(n), product=product,
                   f=f, factorial_hex=numerator.hex(), product_hex=denominator.hex(),
                   quotient_hex=value.hex(), quotient_text=repr(value))
