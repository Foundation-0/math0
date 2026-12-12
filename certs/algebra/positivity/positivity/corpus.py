"""Generate portable integer records and an exact, machine-readable results table."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import chain
from math import lcm, prod

from .algebra import determinant, ldl, rational
from .classics import classics
from .dispersion import check_moments, hankel
from .polynomial import (gram, lift, moment_matrix, multiply, norm, pairing,
                         separator, square_gram)
from .spectra import spectra
from .wire import verify_line


def scale(values):
    return lcm(*(rational(x).denominator for x in values))


def flatten(rows):
    return list(chain.from_iterable(rows))


def encode(p, multiplier=1):
    out = [len(p)]
    for e, c in sorted(p.items()):
        value = rational(c) * multiplier
        if value.denominator != 1 or value == 0:
            raise ValueError("expected a nonzero integer after scaling")
        out.extend([int(value), *e])
    return out


def record(*words):
    return " ".join(map(str, words))


def gram_record(n, p, basis, a):
    left = scale(p.values())
    entries = flatten(a)
    right = scale(entries)
    return record("G", n, right, *encode(p, left), len(basis), *flatten(basis),
                  *(x * left * right for x in entries))


def _weighted_record(n, p, constraints, terms, exponent):
    left = scale(p.values())
    gs = [scale(g.values()) for g in constraints]
    normalized = []
    for w, mask, q in terms:
        root_scale = scale(q.values())
        products = prod(t for j, t in enumerate(gs) if mask & (1 << j))
        weight = rational(w) * left / (root_scale**2 * products)
        normalized.append((weight, mask, encode(q, root_scale)))
    right = scale(w for w, _, _ in normalized)
    lifting = exponent is not None
    prefix = ["L", n, exponent] if lifting else ["P", n]
    tokens = [*prefix, right, *encode(p, left)]
    if not lifting:
        tokens.append(len(gs))
        for g, t in zip(constraints, gs, strict=True):
            tokens.extend(encode(g, t))
    tokens.append(len(normalized))
    for w, mask, q in normalized:
        tokens.append(w * right)
        if not lifting:
            tokens.append(mask)
        tokens.extend(q)
    return record(*tokens)


def lift_record(n, p, r, squares):
    return _weighted_record(n, p, (), [(w, 0, q) for w, q in squares], r)


def preordering_record(n, p, constraints, terms):
    return _weighted_record(n, p, tuple(constraints), terms, None)


def separator_record(n, d, p, y):
    return record("S", n, d, *encode(p, scale(p.values())), *encode(y, scale(y.values())))


def eft_record(grid, h, a):
    values = (*h, *a)
    m = scale(values)
    return record("E", m, grid, *(m * x for x in values))


def det_record(a):
    t = scale(flatten(a))
    rows = [[int(t * x) for x in row] for row in a]
    return record("D", len(a), determinant(rows), *flatten(rows))


@dataclass(frozen=True)
class Case:
    name: str
    line: str
    expected: str
    details: dict


def _case(name, line, expected=True, **details):
    verdict = "PASS" if expected else "FAIL"
    if verify_line(line) != verdict:
        raise ArithmeticError(f"unexpected result for {name}")
    return Case(name, line, verdict, details)


def cases():
    """Fixed test population. False statements are included with explicit labels."""
    # (1 + x/2 - y)^2 + 3(x + y)^2/2
    p = {(0, 0): 1, (1, 0): 1, (0, 1): -2, (2, 0): Q(7, 4),
         (1, 1): 2, (0, 2): Q(5, 2)}
    b = [(0, 0), (1, 0), (0, 1)]
    a = [[1, Q(1, 2), -1], [Q(1, 2), Q(7, 4), 1], [-1, 1, Q(5, 2)]]
    if not gram(2, p, b, a):
        raise ArithmeticError("rational Gram example")
    yield _case("rational-gram", gram_record(2, p, b, a))
    # x(1-x) + (1-2x)^2 on [0,1]. Both constraints occur in one product.
    gs = [{(1,): 1}, {(0,): 1, (1,): -1}]
    terms = [(1, 3, {(0,): 1}), (1, 0, {(0,): 1, (1,): -2})]
    target = {(0,): 1, (1,): -3, (2,): 3}
    yield _case("interval", preordering_record(1, target, gs, terms))
    yield _case("zero-pivot", "G 1 1 1 1 2 2 0 1 0 0 0 1")
    yield _case("indefinite", "G 1 1 1 2 1 2 0 1 0 1 1 0", False)
    for name, (p, y, r, squares) in classics().items():
        n = len(next(iter(p)))
        d = max(map(sum, p)) // 2
        if not separator(n, d, p, y) or not lift(n, p, r, squares):
            raise ArithmeticError(f"invalid paired proof for {name}")
        f = ldl(moment_matrix(n, d, y))
        yield _case(name + "-separator", separator_record(n, d, p, y),
                    pairing=pairing(p, y), rank=len(f.pivots), pivots=f.pivots)
        yield _case(name + "-lift", lift_record(n, p, r, squares), r=r, squares=len(squares))
        target = p
        for _ in range(r):
            target = multiply(target, norm(n))
        b, a = square_gram(n, squares)
        yield _case(name + "-gram", gram_record(n, target, b, a), rank=len(ldl(a).pivots))

    yield _case("row-exchange", det_record([[0, 2, 3], [1, 3, 4], [3, 4, -5]]))
    for name, (gap, grid, h, a) in spectra().items():
        result = check_moments(h, a, grid)
        if result.ok == name.startswith("bad-"):
            raise ArithmeticError(f"unexpected spectrum verdict for {name}")
        yield _case(name, eft_record(grid, h, a), result.ok, gap=gap, grid=grid,
                    h=h, crossed=a, determinants=result.determinants, facets=result.facet_count,
                    violations=[vars(w) for w in result.violations])
        if name == "continuum":
            for shift in (0, 1):
                yield _case(f"hankel-{shift}", det_record(hankel(h, shift)))


def corpus():
    rows = list(cases())
    if not rows or len(set(row.name for row in rows)) != len(rows):
        raise ArithmeticError("invalid population")
    return rows
