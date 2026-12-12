"""Exact signing census and common interlacing of conditional averages."""

from dataclasses import dataclass
from functools import cache

from .graphs import check_simple, edges, from_edges, validate
from .spectral import bounds, charpoly, divexact, gcd, real


def matching(g):
    """Matching polynomial by deletion of a vertex and its incident edges."""
    check_simple(g)

    @cache
    def visit(vertices):
        if not vertices:
            return (1,)
        bit = vertices & -vertices
        rest = vertices ^ bit
        # Unmatched vertex contributes a factor x. Each possible partner
        # contributes minus the polynomial after removing both vertices.
        result = [*visit(rest), 0]
        neighbors = g[bit.bit_length() - 1] & rest
        while neighbors:
            partner = neighbors & -neighbors
            neighbors ^= partner
            for j, c in enumerate(visit(rest ^ partner), 2):
                result[j] -= c
        return tuple(result)

    try:
        return visit((1 << len(g)) - 1)
    finally:
        visit.cache_clear()


def lift(g, mask):
    """Build the double cover, listing sheet zero before sheet one.

    Bit k set in mask means the kth edge in lexicographic order crosses sheets.
    """
    check_simple(g)
    n = len(g)
    if type(mask) is not int or mask < 0 or mask >> (sum(x.bit_count() for x in g) // 2):
        raise ValueError("invalid signing")
    return from_edges(2 * n, (
        (i + n * sheet, j + n * (sheet ^ ((mask >> k) & 1)))
        for k, (i, j) in enumerate(edges(g))
        for sheet in (0, 1)
    ))


def _greater(p, num, den):
    """Count roots strictly above num/den with multiplicity for real-rooted p."""
    # Descending coefficients of den^deg p((x + num) / den) by Horner.
    a = [p[0]]
    scale = 1
    for c in p[1:]:
        scale *= den
        a.append(0)
        for i in range(len(a) - 1, 0, -1):
            a[i] += num * a[i - 1]
        a[-1] += c * scale
    # Descartes is exact here. Apply it to both x and -x and use that
    # every nonzero root lies on one of the two open half-lines.
    last = changes = 0
    for x in a:
        if x:
            changes += (x * last < 0)
            last = x
    return changes


def interlace(p, q):
    """Test whether equal-degree monic integer polynomials share an interlacer."""
    if (not p or len(p) != len(q) or p[0] != 1 or q[0] != 1
            or not real(p) or not real(q)):
        return False
    # Removing a common factor preserves the difference of counting functions.
    # With no shared roots, bisection eventually separates the two root sets.
    h = gcd(p, q)
    p, q = divexact(p, h), divexact(q, h)
    n = len(p) - 1
    radius = 1 + max(map(abs, p + q))
    intervals = [(-radius, radius, 1, (n, n), (0, 0))]
    while intervals:
        a, b, den, left, right = intervals.pop()
        # The count functions are nonincreasing. If these two inequalities
        # hold, their difference cannot exceed one anywhere in this interval.
        if left[0] - right[1] <= 1 and left[1] - right[0] <= 1:
            continue
        mid = a + b
        den *= 2
        counts = _greater(p, mid, den), _greater(q, mid, den)
        if abs(counts[0] - counts[1]) > 1:
            return False
        intervals.append((2 * a, mid, den, left, counts))
        intervals.append((mid, 2 * b, den, counts, right))
    return True


def _chords(g):
    """Indices outside the greedy spanning forest in lexicographic order."""
    component = list(range(len(g)))
    for k, (i, j) in enumerate(edges(g)):
        a, b = component[i], component[j]
        if a == b:
            yield k
        else:
            component = [a if v == b else v for v in component]


def _average(p, q):
    coeffs = [a + b for a, b in zip(p, q, strict=True)]
    if any(c % 2 for c in coeffs):
        raise ArithmeticError("nonintegral conditional average")
    return tuple(c // 2 for c in coeffs)


@dataclass(frozen=True)
class Census:
    """Counts include every signing, even those with a trivial new eigenvalue."""

    matching: tuple[int, ...]
    total: int
    upper: int
    both: int
    mask: int
    signed: tuple[int, ...]
    path: tuple[tuple[int, ...], ...]


def census(g):
    """Enumerate switching classes, verify the interlacing tree, and find a lift.

    This is exponential in cycle rank. The returned path fixes the forest
    positive, then reveals chord signs in lexicographic order. Each node is a
    conditional mean with no root above the threshold. The selected leaf passes
    the lower bound too. Failure to find such a path raises ValueError.
    """
    d = validate(g)
    if d < 2:
        raise ValueError("expected degree at least two")
    m = sum(row.bit_count() for row in g) // 2
    # Conjugating by diagonal signs can prescribe all forest signs. Each
    # representative therefore accounts for exactly 2^(number of forest edges).
    masks = [0]
    for k in _chords(g):
        masks += [s | (1 << k) for s in masks]
    weight = (1 << m) // len(masks)
    leaves = [charpoly(g, s) for s in masks]
    levels = [leaves]
    compatible = cache(interlace)
    while len(levels[-1]) > 1:
        nodes = levels[-1]
        half = len(nodes) // 2
        parents = []
        for p, q in zip(nodes[:half], nodes[half:], strict=True):
            if not compatible(p, q):
                raise ArithmeticError("missing common interlacing")
            parents.append(_average(p, q))
        levels.append(parents)

    mu = matching(g)
    if levels[-1][0] != mu:
        raise ArithmeticError("signing mean differs from matching polynomial")
    classify = cache(bounds)
    low, _, _, high = classify(mu, d)
    if low or high:
        raise ArithmeticError("matching polynomial outside the tree bound")
    upper = both = 0
    selected = None
    for index, p in enumerate(leaves):
        low, _, _, high = classify(p, d)
        if high:
            continue
        upper += weight
        if low:
            continue
        both += weight
        if selected is None:
            path = tuple(level[index % len(level)] for level in reversed(levels))
            if all(classify(node, d)[3] == 0 for node in path):
                selected = masks[index], p, path
    if selected is None:
        raise ValueError("no upper-safe path with a two-sided leaf")
    return Census(mu, 1 << m, upper, both, *selected)
