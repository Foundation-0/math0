"""Independent spline checks via de Boor evaluation and Lagrange interpolation."""

from collections import Counter, namedtuple
from copy import deepcopy
from fractions import Fraction as Q
from functools import partial
from math import prod


Span = namedtuple("Span", "a b basis curve evaluate")


def _require(test, message):
    if not test:
        raise ValueError(message)


def _number(text):
    _require(type(text) is str, "expected a rational string")
    q = Q(text)
    _require(str(q) == text, "noncanonical rational")
    return q


def _matrix(values, n, d):
    _require(type(values) is list and len(values) == n, "net size")
    _require(all(type(v) is list and len(v) == d for v in values), "net dimension")
    return [[_number(x) for x in v] for v in values]


def _mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def _de_boor(u, p, net, span, t):
    # The active span selects the side at a repeated knot, even for t at an end.
    v = net[span - p:span + 1]
    for width in range(p, 0, -1):
        level = []
        for j in range(width):
            i = span - width + j + 1
            a, b = u[i], u[i + width]
            _require(a <= t <= b and a < b, "de Boor blend outside its interval")
            level.append([((b - t) * x + (t - a) * y) / (b - a)
                          for x, y in zip(v[j], v[j + 1])])
        v = level
    return v[0]


def _interpolate(nodes, samples):
    # Each column is a distinct polynomial of degree at most len(nodes)-1.
    cardinal = []
    for t in nodes:
        roots = [s for s in nodes if s != t]
        poly = [Q(1, 1) / prod(t - s for s in roots)]
        for s in roots:
            poly = _mul(poly, [-s, Q(1)])
        cardinal.append(poly)
    return [[sum(x * y for x, y in zip(col, coeffs)) for coeffs in zip(*cardinal)]
            for col in zip(*samples)]


def _at(polys, t, derivative=0):
    out = []
    for c in polys:
        for _ in range(derivative):
            c = [i * x for i, x in enumerate(c) if i]
        y = Q(0)
        for x in reversed(c):
            y = t * y + x
        out.append(y)
    return out


def _jump(left, right, t, order):
    before = _at(left, t, order)
    after = _at(right, t, order)
    return sum((b - a) ** 2 for a, b in zip(before, after))


def _recover(p, u, net):
    n = len(net)
    _require(n > p and len(u) == n + p + 1, "inconsistent knot count")
    counts = Counter(u)
    _require(len(counts) >= 2 and u == sorted(u), "invalid knot domain")
    _require(counts[u[0]] == counts[u[-1]] == max(counts.values()) == p + 1,
             "invalid knot multiplicity")

    # Adjoin a unit matrix. One de Boor triangle now gives all basis values
    # and, independently in the final coordinates, the curve itself.
    augmented = [[Q(i == j) for j in range(n)] + point for i, point in enumerate(net)]
    spans = []
    jumps = []
    for i, (a, b) in enumerate(zip(u, u[1:])):
        if a == b:
            continue
        nodes = [a + (b - a) * j / (p + 2) for j in range(1, p + 2)]
        polys = _interpolate(nodes, [_de_boor(u, p, augmented, i, t) for t in nodes])
        basis, curve = polys[:n], polys[n:]
        _require(list(map(sum, zip(*basis))) == [1] + [0] * p, "partition")
        for j, poly in enumerate(basis):
            _require(any(poly) == (u[j] <= a and b <= u[j + p + 1]), "local support")
        for t in (a, (6 * a + b) / 7, (a + 6 * b) / 7, b):
            values = _de_boor(u, p, augmented, i, t)
            _require(_at(polys, t) == values and min(values[:n]) >= 0, "de Boor grid")
        if spans:
            prev = spans[-1]
            first = p + 1 - counts[a]
            for order in range(first):
                _require(_jump(prev.basis, basis, a, order) == 0, "basis continuity")
                _require(_jump(prev.curve, curve, a, order) == 0, "curve continuity")
            _require(_jump(prev.basis, basis, a, first) > 0, "sharp basis regularity")
            jumps.append(_jump(prev.curve, curve, a, first))
        spans.append(Span(a, b, basis, curve, partial(_de_boor, u, p, net, i)))
    _require(_at(spans[0].curve, u[0]) == net[0] and
             _at(spans[-1].curve, u[-1]) == net[-1], "clamped endpoints")
    return spans, jumps


def _same_curve(before, after):
    for span in after:
        enclosing = [s for s in before if s.a <= span.a and span.b <= s.b]
        _require(len(enclosing) == 1, "expected a refinement")
        source = enclosing[0]
        _require(source.curve == span.curve, "knot insertion changed a coefficient")
        for j in range(9):
            t = span.a + (span.b - span.a) * j / 8
            _require(source.evaluate(t) == span.evaluate(t) == _at(span.curve, t),
                     "knot insertion grid")


def _corner(row, u, p, before):
    _require(len(before) == 2 and u.count(before[0].b) == 1, "expected one simple knot")
    t = before[0].b
    refined = sorted(u + [t] * (p - 1))
    smooth = _matrix(row["smooth"], 2 * p + 1, 2)
    unchanged, jumps = _recover(p, refined, smooth)
    _same_curve(before, unchanged)
    _require(jumps == [0], "refinement introduced a kink")
    net = _matrix(row["corner"], len(smooth), 2)
    smooth[p + 1][1] += 1
    _require(smooth == net, "expected one unit ordinate perturbation")
    (left, right), jumps = _recover(p, refined, net)
    _require(_number(row["jump2"]) == jumps[0] > 0, "derivative jump")
    a, b = _at(left.curve, t, 1)
    c, d = _at(right.curve, t, 1)
    _require(a * d != b * c, "collinear tangents")


def _circle(row, spans, u):
    n = row["quarters"]
    _require(type(n) is int and n in (1, 2, 4) and len(spans) == n, "arc count")
    _require(u[0] == 0 and u[-1] == 1, "circle domain")
    for i, span in enumerate(spans):
        _require(span.a == Q(i, n) and (not i or u.count(span.a) == 2), "arc knots")
        x, y, w = span.curve
        residual = [a + b - c for a, b, c in zip(_mul(x, x), _mul(y, y), _mul(w, w))]
        _require(residual == [0] * 5, "nonzero circle polynomial")
        # Three distinct lift values determine each homogeneous quadratic.
        for local in (Q(0), Q(1, 2), Q(1)):
            z = 1 - local if i % 2 else local
            expected = [(-1) ** ((i + 1) // 2) * (1 - z * z),
                        (-1) ** (i // 2) * 2 * z, 1 + z * z]
            _require(_at(span.curve, (i + local) / n) == expected, "quarter arc lift")


def _check(row):
    kind = row["kind"]
    fields = {"kind", "degree", "knots", "controls", "basis", "pieces"}
    fields |= {
        "boehm": {"insert", "refined", "jumps2"},
        "nurbs": {"insert", "refined", "quarters", "weights"},
        "corner": {"smooth", "corner", "jump2"},
    }[kind]
    _require(set(row) == fields, "spline record schema")
    p = row["degree"]
    _require(type(p) is int and p in (1, 2, 3), "degree")
    _require(type(row["knots"]) is list, "knot vector")
    u = [_number(v) for v in row["knots"]]
    pts = _matrix(row["controls"], len(u) - p - 1, 2)
    if kind == "nurbs":
        weights = [_number(w) for w in row["weights"]]
        _require(p == 2 and len(weights) == len(pts) and min(weights) > 0, "arc weights")
        pts = [[x * w, y * w, w] for (x, y), w in zip(pts, weights)]

    spans, jumps = _recover(p, u, pts)
    if kind == "nurbs":
        _circle(row, spans, u)
    if kind == "boehm":
        _require(row["jumps2"] == list(map(str, jumps)) and all(jumps), "sharp curve jumps")
    for key, attr in (("pieces", "curve"), ("basis", "basis")):
        expected = [[list(map(str, c)) for c in getattr(s, attr)] for s in spans]
        _require(row[key] == expected, f"{key} coefficients")
    if kind == "corner":
        _corner(row, u, p, spans)
        return

    t = _number(row["insert"])
    _require(u[0] < t < u[-1], "interior insertion")
    refined = _matrix(row["refined"], len(pts) + 1, len(pts[0]))
    if kind == "nurbs":
        _require(all(w > 0 for _, _, w in refined), "positive refined weights")
    after, _ = _recover(p, sorted(u + [t]), refined)
    _same_curve(spans, after)


def check(row):
    try:
        _check(row)
    except (KeyError, TypeError, ZeroDivisionError, IndexError) as error:
        raise ValueError("malformed spline record") from error


def mutations(row):
    """Perturb selected records before any byte-level comparison."""
    if row["kind"] == "boehm" and row["degree"] == 3 and row["insert"] == "1/9" \
            and row["knots"].count("1/2") == 3:
        changes = [
            ("knot order", ("knots", 4), "3/4"),
            ("clamping", ("knots", 0), "-1"),
            ("local support", ("basis", 0, -1, 0), "1"),
            ("partition", ("basis", 0, 0, 0), "2"),
            ("span coefficient", ("pieces", 0, 0, 2), "1"),
            ("curve smoothness", ("jumps2", 1), "0"),
            ("Boehm parameter", ("insert",), "1/10"),
            ("Boehm control", ("refined", 2, 1), "-1"),
        ]
    elif row["kind"] == "corner" and row["degree"] == 3:
        changes = [
            ("unperturbed net", ("corner",), row["smooth"]),
            ("smooth insertion", ("smooth", 2, 1), "2"),
            ("squared jump", ("jump2",), "0"),
        ]
    elif row["kind"] == "nurbs" and row["quarters"] == 2:
        changes = [
            ("circle weight", ("weights", 2), "1"),
            ("weight positivity", ("weights", 1), "0"),
            ("arc control", ("controls", 1, 0), "0"),
            ("homogeneous insertion", ("refined", 3, 2), "2"),
        ]
    else:
        return
    for name, path, value in changes:
        bad = deepcopy(row)
        target = bad
        for index in path[:-1]:
            target = target[index]
        target[path[-1]] = deepcopy(value)
        yield name, bad
