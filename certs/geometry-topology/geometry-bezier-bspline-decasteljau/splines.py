"""Build exact spline records by expanding the Cox–de Boor recurrence."""

from bisect import bisect_right
from fractions import Fraction as F
from math import factorial


def _exact(value):
    if type(value) not in (int, F):
        raise TypeError("expected an integer or Fraction")
    return F(value)


def _net(p, knots, controls):
    if type(p) is not int or p not in (1, 2, 3):
        raise ValueError("unsupported spline degree")
    u = tuple(map(_exact, knots))
    pts = [tuple(map(_exact, v)) for v in controls]
    if len(u) != len(pts) + p + 1 or len(pts) < p + 1:
        raise ValueError("inconsistent control and knot counts")
    if not pts[0] or any(len(v) != len(pts[0]) for v in pts):
        raise ValueError("inconsistent control dimension")
    if sorted(u) != list(u) or u[0] == u[-1]:
        raise ValueError("invalid domain")
    if u.count(u[0]) != p + 1 or u.count(u[-1]) != p + 1:
        raise ValueError("expected clamped ends")
    if any(u.count(k) > p + 1 for k in set(u)):
        raise ValueError("excessive knot multiplicity")
    return u, pts


def boehm(p, knots, controls, point):
    """Insert an interior rational knot once, allowing multiplicity up to p+1."""
    u, pts = _net(p, knots, controls)
    t = _exact(point)
    k = bisect_right(u, t) - 1
    m = u.count(t)
    if not u[0] < t < u[-1] or m > p:
        raise ValueError("knot outside the open domain or already saturated")
    out = pts[:k - p + 1]
    for i in range(k - p + 1, k - m + 1):
        alpha = (t - u[i]) / (u[i + p] - u[i])
        out.append(tuple(a + alpha * (b - a) for a, b in zip(pts[i - 1], pts[i])))
    return u[:k + 1] + (t,) + u[k + 1:], out + pts[k - m:]


def cox(p, u):
    """Return all basis polynomials on each nonempty span, low power first."""
    by_span = []
    for s in range(len(u) - 1):
        if u[s] == u[s + 1]:
            continue
        level = [[F(i == s)] for i in range(len(u) - 1)]
        for r in range(1, p + 1):
            nxt = []
            for i in range(len(level) - 1):
                row = [F()] * (r + 1)
                for j, sign in ((i, 1), (i + 1, -1)):
                    width = u[j + r] - u[j]
                    if width:
                        root = u[j] if j == i else u[j + r]
                        for h, v in enumerate(level[j]):
                            slope = sign * v / width
                            row[h] -= root * slope
                            row[h + 1] += slope
                nxt.append(row)
            level = nxt
        by_span.append(level)
    return by_span


def _vector_pieces(basis, pts):
    return [[[sum(w * x for w, x in zip(col, coords)) for col in zip(*span)]
             for coords in zip(*pts)] for span in basis]


def _jump(left, right, t, order):
    def difference(a, b):
        return sum((b[h] - a[h]) * (factorial(h) // factorial(h - order))
                   * t ** (h - order) for h in range(order, len(a)))
    return sum(difference(a, b) ** 2 for a, b in zip(left, right))


def _record(kind, p, u, pts, **fields):
    basis = cox(p, u)
    return dict(kind=kind, degree=p, knots=u, basis=basis,
                pieces=_vector_pieces(basis, pts), **fields)


def _insertion_cases():
    # Include negative and translated domains, outer spans, an interior span and existing knots.
    for p in (1, 2, 3):
        for m in range(1, p + 1):
            for a, l, c, r, b, t in (
                (0, F(1, 5), F(1, 2), F(7, 8), 1, F(1, 9)),
                (-2, F(-1, 3), 0, F(2, 7), F(7, 3), 0),
                (0, F(2, 9), F(3, 7), F(9, 13), 1, F(5, 8)),
                (F(1, 7), F(2, 7), F(11, 13), 1, F(13, 8), F(17, 11)),
            ):
                u = (a,) * (p + 1) + (l,) + (c,) * m + (r,) + (b,) * (p + 1)
                pts = [(F(i - 2, i + 1), F((-1) ** i * (i * i + 3), i + 2))
                       for i in range(len(u) - p - 1)]
                knots, controls = _net(p, u, pts)
                _, refined = boehm(p, knots, controls, t)
                row = _record("boehm", p, knots, controls, controls=controls,
                              insert=F(t), refined=refined)
                pieces = row["pieces"]
                row["jumps2"] = [_jump(pieces[i], pieces[i + 1], F(k),
                                       p - knots.count(k) + 1)
                                 for i, k in enumerate((l, c, r))]
                yield row


def _corners():
    t = F(2, 5)
    for p in (1, 2, 3):
        u = (F(0),) * (p + 1) + (t,) + (F(1),) * (p + 1)
        # Greville abscissae reproduce x(t)=t. Degree one starts with a line.
        pts = [(sum(u[i + 1:i + p + 1]) / p, F(i * i if p > 1 else 0))
               for i in range(p + 2)]
        v, smooth = u, pts
        for _ in range(p - 1):
            v, smooth = boehm(p, v, smooth, t)
        corner = smooth.copy()
        x, y = corner[p + 1]
        corner[p + 1] = (x, y + 1)
        left, right = _vector_pieces(cox(p, v), corner)
        yield _record("corner", p, u, pts, controls=pts, smooth=smooth,
                      corner=corner, jump2=_jump(left, right, t, 1))


def _circles():
    ring = [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0),
            (-1, -1), (0, -1), (1, -1), (1, 0)]
    for n, t in ((1, F(1, 3)), (2, F(4, 7)), (4, F(7, 11))):
        u = [F(0)] * 3 + [F(i, n) for i in range(1, n) for _ in range(2)] + [F(1)] * 3
        pts = [tuple(map(F, v)) for v in ring[:2 * n + 1]]
        weights = [F(2 if i % 4 == 2 else 1) for i in range(len(pts))]
        lifted = [(x * w, y * w, w) for (x, y), w in zip(pts, weights)]
        _, refined = boehm(2, u, lifted, t)
        yield _record("nurbs", 2, u, lifted, controls=pts, weights=weights,
                      quarters=n, insert=t, refined=refined)


def _encode(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, (list, tuple)):
        return [_encode(v) for v in x]
    return x


def records():
    for group in (_insertion_cases(), _corners(), _circles()):
        for row in group:
            yield {key: _encode(val) for key, val in row.items()}
