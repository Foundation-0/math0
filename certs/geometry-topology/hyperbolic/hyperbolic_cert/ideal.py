"""Positive ideal tetrahedra, edge cycles and the full Euclidean cusp link."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd


@dataclass(frozen=True)
class _K:
    """a + b sqrt(-d), in the embedding with positive imaginary radical."""

    a: Fraction
    b: Fraction
    d: int

    def __add__(self, y):
        return _K(self.a + y.a, self.b + y.b, self.d)

    def __sub__(self, y):
        return _K(self.a - y.a, self.b - y.b, self.d)

    def __mul__(self, y):
        return _K(self.a * y.a - self.d * self.b * y.b, self.a * y.b + self.b * y.a, self.d)

    def __truediv__(self, y):
        norm = y.a**2 + self.d * y.b**2
        if not norm:
            raise ValueError("singular ideal shape")
        return self * _K(y.a / norm, -y.b / norm, self.d)

    def constant(self, n):
        return _K(Fraction(n), Fraction(0), self.d)


_VERTICES = range(4)


def _pairings():
    """Match lifted triangles by translation, closing via the bundle map."""
    first = ((0, 0), (1, 0), (1, 1), (0, -1))
    second = ((0, 0), (0, 1), (-1, -1), (1, 2))
    for f in _VERTICES:
        # Below the first flip, use M(x,y)=(x+y,x+2y) on the final level.
        source = first if f < 2 else tuple((x + y, x + 2 * y) for x, y in first)
        for g in (range(2, 4) if f < 2 else range(2)):
            target = {p: i for i, p in enumerate(second) if i != g}
            dx = min(target)[0] - min(x for i, (x, _) in enumerate(source) if i != f)
            dy = min(y for _, y in target) - min(y for i, (_, y) in enumerate(source) if i != f)
            p = tuple(g if i == f else target.get((x + dx, y + dy))
                      for i, (x, y) in enumerate(source))
            if None not in p and len(set(p)) == 4:
                yield p
                break
        else:
            raise ValueError("unpaired bundle face")


def _edge_equations(shapes, pairings):
    """Walk oriented edge ends. Require a single turn, not just product one."""
    one = shapes[0].constant(1)
    maps = {(0, f): p for f, p in enumerate(pairings)}
    for f, p in enumerate(pairings):
        maps[1, p[f]] = tuple(p.index(i) for i in _VERTICES)
    remaining = {(t, i, j) for t in range(2) for i, j in combinations(_VERTICES, 2)}
    # Opposite pairs 01/23, 02/13 and 03/12 have xor 1, 2 and 3.
    parameters = [(z, one / (one - z), (z - one) / z) for z in shapes]
    for _ in range(2):
        t, i, j = min(remaining)
        f, g = sorted(set(_VERTICES) - {i, j})
        start = t, i, j, f
        product, turns = one, 0
        for _ in range(6):
            key = t, min(i, j), max(i, j)
            if key not in remaining:
                raise ValueError("short edge cycle")
            remaining.remove(key)
            result = product * parameters[t][(i ^ j) - 1]
            # Each step turns by strictly between zero and pi.
            turns += product.b > 0 and result.b <= 0
            product = result
            p = maps[t, f]
            t, i, j, f, g = 1 - t, p[i], p[j], p[g], p[f]
        if (t, i, j, f) != start or product != one or turns != 1:
            raise ValueError("edge holonomy or winding")


def _chart(v, shape):
    # Klein four permutations preserve the ordered cross-ratio itself.
    return {v ^ 1: shape.constant(0), v ^ 2: shape.constant(1), v ^ 3: shape}


def _endpoints(chart, frame):
    scale, origin = frame
    return tuple(scale * point + origin for point in chart)


def _periods(shapes, pairings):
    """Develop eight link triangles. All five chords must act by translation."""
    sides = []
    for f, p in enumerate(pairings):
        for v in _VERTICES:
            if v != f:
                i, j = sorted(set(_VERTICES) - {v, f})
                left = _chart(v, shapes[0])
                right = _chart(p[v], shapes[1])
                sides.append((v, 4 + p[v], (left[i], left[j]), (right[p[i]], right[p[j]])))

    frames = {0: (shapes[0].constant(1), shapes[0].constant(0))}
    queue = deque([0])
    tree = set()
    while queue:
        node = queue.popleft()
        for k, (a, b, left, right) in enumerate(sides):
            if node == b:
                a, b, left, right = b, a, right, left
            if node == a and b not in frames:
                x, y = _endpoints(left, frames[a])
                scale = (y - x) / (right[1] - right[0])
                frames[b] = scale, x - scale * right[0]
                tree.add(k)
                queue.append(b)
    if len(frames) != 8:
        raise ValueError("disconnected cusp link")
    translations = []
    for k, (a, b, left, right) in enumerate(sides):
        if k in tree:
            continue
        x, y = _endpoints(left, frames[a])
        u, v = _endpoints(right, frames[b])
        if y - x != v - u:
            raise ValueError("nontrivial cusp linear holonomy")
        translations.append(x - u)
    periods = []
    for h in translations:
        # Integral basis 1 and (1+sqrt(-d))/2.
        m, n = h.a - h.b, 2 * h.b
        if m.denominator != 1 or n.denominator != 1:
            raise ValueError("nonintegral cusp translation")
        periods.append((int(m), int(n)))
    index = gcd(*(a*d - b*c for (a, b), (c, d) in combinations(periods, 2)))
    if index != 4:
        raise ValueError("wrong cusp lattice index")
    return tuple(x for pair in periods for x in pair)


def _check_edges(args):
    """Validate through the edge equations, leaving the cusp unchecked."""
    if (type(args) is not tuple or len(args) != 33
            or any(type(x) is not int or abs(x) > 8 for x in args)
            or args[32] not in (3, 7)):
        raise ValueError("invalid figure-eight record")
    shapes = []
    for a, b, c in args[:3], args[3:6]:
        if b <= 0 or c <= 0 or gcd(a, b, c) != 1:
            raise ValueError("expected a primitive positive shape")
        shapes.append(_K(Fraction(a, c), Fraction(b, c), args[32]))
    pairings = tuple(args[k:k + 4] for k in range(6, 22, 4))
    if pairings != tuple(_pairings()):
        raise ValueError("wrong punctured torus bundle")
    _edge_equations(shapes, pairings)
    return shapes, pairings


def witness() -> tuple[int, ...]:
    """Construct the F payload for the two regular tetrahedra."""
    head = (1, 1, 2) * 2 + tuple(v for p in _pairings() for v in p)
    shapes, pairings = _check_edges(head + (0,) * 10 + (3,))
    return head + _periods(shapes, pairings) + (3,)


def verify(args: tuple[int, ...]) -> None:
    """Check shapes, combinatorics, edge products and all framed translations."""
    shapes, pairings = _check_edges(args)
    if _periods(shapes, pairings) != args[22:32]:
        raise ValueError("wrong cusp translations")
