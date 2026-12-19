"""Exact regular subdivisions and planar scalar ReLU networks.

A mask uses bit i for input i. Newton masks mark *all* maximizing
terms. Region masks refer to the distinct lines across which the
function's gradient changes, in order of first occurrence.
"""

from fractions import Fraction
from itertools import combinations
from math import comb, lcm

from .io import rational, require


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _difference(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def _det(rows):
    """Laplace expansion along the last column, order at most four."""
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        (a, b), (c, d) = rows
        return a * d - b * c
    total = 0
    for i, row in enumerate(rows):
        if row[-1]:
            minor = [r[:-1] for j, r in enumerate(rows) if j != i]
            term = row[-1] * _det(minor)
            total += term if (len(rows) - 1 - i) % 2 == 0 else -term
    return total


def _terms(rows):
    rows = [tuple(map(rational, row)) for row in rows]
    require(rows and len(rows[0]) in (3, 4), "expected two or three exponents")
    d = len(rows[0]) - 1
    require(d + 1 <= len(rows) <= 20, "invalid support size")
    terms = []
    for row in rows:
        require(len(row) == d + 1, "inconsistent dimension")
        require(all(x.denominator == 1 and 0 <= x <= 10**6 for x in row[:-1]),
                "invalid lattice exponent")
        terms.append((*map(int, row[:-1]), row[-1]))
    require(len({term[:-1] for term in terms}) == len(terms), "repeated exponent")
    return terms


def _ties(terms, point):
    values = [t[-1] + _dot(t[:-1], point) for t in terms]
    height = max(values)
    return sum(1 << i for i, value in enumerate(values) if value == height)


def _directions(terms, mask):
    exponents = [t[:-1] for i, t in enumerate(terms) if mask & (1 << i)]
    return [_difference(a, exponents[0]) for a in exponents[1:]]


def _rank_at_least(rows, k):
    if len(rows) < k:
        return False
    for block in combinations(rows, k):
        for cols in combinations(range(len(rows[0])), k):
            if _det([tuple(row[j] for j in cols) for row in block]):
                return True
    return False


def _dual_edges(terms, masks):
    # Two distinct supporting planes intersect in dimension at most
    # d - 1. Their cells share a facet exactly when this bound is met.
    k = len(terms[0]) - 2
    return [(i, j) for i, j in combinations(range(len(masks)), 2)
            if _rank_at_least(_directions(terms, masks[i] & masks[j]), k)]


def _upper_cells(terms, d):
    """Solve independent ties by Cramer's rule, then retain upper faces."""
    cells = {}
    for basis in combinations(range(len(terms)), d + 1):
        mask = sum(1 << i for i in basis)
        rows = _directions(terms, mask)
        det = _det(rows)
        if not det:
            continue
        rhs = [terms[basis[0]][-1] - terms[i][-1] for i in basis[1:]]
        point = []
        for j in range(d):
            replaced = [(*row[:j], value, *row[j + 1:])
                        for row, value in zip(rows, rhs, strict=True)]
            point.append(Fraction(_det(replaced), det))
        ties = _ties(terms, point)
        if ties & mask == mask:
            cells[ties] = (point, abs(det) if ties == mask else 0)
    require(cells, "support must span the ambient dimension")
    return cells


def newton(terms):
    """Certify the marked upper subdivision for terms (*exponent, height).

    The volume field is normalized lattice volume when the marked cell
    has d+1 terms. Zero denotes extra marks, including redundant points.
    """
    terms = _terms(terms)
    d = len(terms[0]) - 1
    cells = _upper_cells(terms, d)
    masks = sorted(cells)
    tokens = ["NEWTON", d, len(terms)]
    for term in terms:
        tokens.extend(term)
    tokens.extend(["CELLS", len(cells)])
    for mask in masks:
        point, volume = cells[mask]
        tokens.extend([mask, *point, volume])
    edges = _dual_edges(terms, masks)
    tokens.extend(["DUAL", len(edges)])
    for edge in edges:
        tokens.extend(edge)
    return tokens


def _cover_upper_bases(terms, d, masks):
    """Exclude missing supporting planes by oriented lifted determinants.

    Clear the heights by one positive scale. For a candidate basis with
    projected determinant D, appending a lifted difference row gives
    D times the signed excess height of that term above the plane.
    Every independent, uncovered basis needs a strictly higher term.
    """
    scale = lcm(*(t[-1].denominator for t in terms))
    lifted = [(*t[:-1], int(t[-1] * scale)) for t in terms]
    for basis in combinations(range(len(terms)), d + 1):
        bits = sum(1 << i for i in basis)
        if any(mask & bits == bits for mask in masks):
            continue
        anchor = lifted[basis[0]]
        rows = [_difference(lifted[i], anchor) for i in basis[1:]]
        det = _det([row[:-1] for row in rows])
        if det:
            require(any(det * _det([*rows, _difference(t, anchor)]) > 0
                        for i, t in enumerate(lifted) if i not in basis),
                    "missing upper cell")


def verify_newton(r):
    """Check all incidences, dimensions, simplex volumes and dual edges."""
    d = r.integer(2, 3)
    m = r.integer(d + 1, 20)
    terms = _terms([(*(r.integer(0, 10**6) for _ in range(d)), r.q())
                    for _ in range(m)])
    r.expect("CELLS")
    masks = []
    for _ in range(r.integer(1, comb(m, d + 1))):
        mask = r.integer(masks[-1] + 1 if masks else 1, (1 << m) - 1)
        point = tuple(r.q() for _ in range(d))
        volume = r.q()
        require(_ties(terms, point) == mask, "wrong maximizing set")
        rows = _directions(terms, mask)
        require(_rank_at_least(rows, d), "dependent ties")
        expected = abs(_det(rows)) if len(rows) == d else 0
        require(volume == expected, "wrong normalized volume")
        masks.append(mask)
    _cover_upper_bases(terms, d, masks)
    r.expect("DUAL")
    edges = _dual_edges(terms, masks)
    r.integer(len(edges), len(edges))
    for i, j in edges:
        r.integer(i, i)
        r.integer(j, j)


def _units(rows):
    units = [tuple(map(rational, row)) for row in rows]
    require(1 <= len(units) <= 10 and all(len(row) == 4 for row in units),
            "expected one to ten units (a, b, c, w)")
    return units


def _scaled(unit):
    return tuple(abs(unit[3]) * x for x in unit[:3])


def _sum_forms(forms):
    return tuple(sum((f[j] for f in forms), Fraction(0)) for j in range(3))


def _decompose(units):
    """Write the function as an affine part plus distinct nonzero hinges."""
    jumps = {}
    background = []
    for a, b, c, w in units:
        pivot = a or b
        if not pivot:
            background.append((0, 0, w * max(0, c)))
            continue
        line = (a / pivot, b / pivot, c / pivot)
        jumps[line] = jumps.get(line, 0) + w * abs(pivot)
        if pivot < 0:
            # max(0, -z) = max(0, z) - z
            background.append((w * a, w * b, w * c))
    lines = [(*line, jump) for line, jump in jumps.items() if jump]
    return lines, _sum_forms(background)


def _samples(breaks):
    """One rational in each complementary open interval of the line."""
    values = sorted(set(breaks))
    if not values:
        yield Fraction(0)
        return
    yield values[0] - 1
    for left, right in zip(values, values[1:]):
        yield (left + right) / 2
    yield values[-1] + 1


def _intersection(first, second):
    a, b, c, _ = first
    p, q, s, _ = second
    det = a * q - b * p
    if det:
        return ((b * s - c * q) / det, (c * p - a * s) / det)
    return None


def _signs(lines, x, y):
    mask = 0
    for i, (a, b, c, _) in enumerate(lines):
        value = a * x + b * y + c
        require(value != 0, "point on a bend")
        if value > 0:
            mask |= 1 << i
    return mask


def _interiors(units, lines):
    """Sweep open vertical strips, keeping one point per sign pattern.

    Between consecutive events the order of nonvertical lines is fixed.
    Every open chamber meets such a strip, including unbounded chambers.
    Use every original nonconstant unit to avoid incidental ties.
    """
    cuts = [unit for unit in units if unit[0] or unit[1]]
    events = {-c / a for a, b, c, _ in cuts if not b}
    for first, second in combinations(cuts, 2):
        point = _intersection(first, second)
        if point:
            events.add(point[0])
    points = {}
    for x in _samples(events):
        for y in _samples(-(a * x + c) / b for a, b, c, _ in cuts if b):
            points.setdefault(_signs(lines, x, y), (x, y))
    return points


def relu(units):
    """Certify sum w*max(0, a*x+b*y+c) over planar units (a,b,c,w)."""
    units = _units(units)
    tokens = ["RELU", len(units)]
    for unit in units:
        tokens.extend(unit)
    for name, sign in (("F", 1), ("G", -1)):
        forms = [(0, 0, 0)]
        for unit in units:
            if sign * unit[3] > 0:
                scaled = _scaled(unit)
                forms += [_sum_forms([form, scaled]) for form in forms]
        tokens.extend([name, len(forms)])
        for form in forms:
            tokens.extend(form)
    lines, background = _decompose(units)
    tokens.extend(["LINES", len(lines)])
    for line in lines:
        tokens.extend(line)
    points = _interiors(units, lines)
    tokens.extend(["REGIONS", len(points)])
    for mask, (x, y) in sorted(points.items()):
        active = [tuple(line[3] * z for z in line[:3])
                  for i, line in enumerate(lines) if mask & (1 << i)]
        tokens.extend([mask, x, y, *_sum_forms([background, *active])])
    return tokens


def _region_count(lines):
    """Each new line cuts one additional chamber per distinct old crossing."""
    count = 1
    for i, line in enumerate(lines):
        crossings = {_intersection(line, old) for old in lines[:i]}
        crossings.discard(None)
        count += 1 + len(crossings)
    return count


def _local_form(units, x, y):
    active = []
    for a, b, c, w in units:
        value = a * x + b * y + c
        # Resolve canceled-line ties by perturbing (+epsilon, +epsilon^2).
        if value > 0 or (value == 0 and (a or b) > 0):
            active.append((w * a, w * b, w * c))
    return _sum_forms(active)


def verify_relu(r):
    """Verify both subset expansions and a complete set of strict chambers."""
    units = _units([tuple(r.q() for _ in range(4)) for _ in range(r.integer(1, 10))])
    for name, sign in (("F", 1), ("G", -1)):
        r.expect(name)
        terms = [_scaled(unit) for unit in units if sign * unit[3] > 0]
        size = 1 << len(terms)
        r.integer(size, size)
        for mask in range(size):
            chosen = [term for i, term in enumerate(terms) if mask & (1 << i)]
            require(tuple(r.q() for _ in range(3)) == _sum_forms(chosen),
                    "wrong tropical expansion")
    lines, _ = _decompose(units)
    r.expect("LINES")
    r.integer(len(lines), len(lines))
    for line in lines:
        require(tuple(r.q() for _ in range(4)) == line, "wrong effective line")
    r.expect("REGIONS")
    count = _region_count(lines)
    r.integer(count, count)
    last = -1
    for _ in range(count):
        mask = r.integer(last + 1, (1 << len(lines)) - 1)
        x, y = r.q(), r.q()
        require(_signs(lines, x, y) == mask, "wrong strict sign pattern")
        require(tuple(r.q() for _ in range(3)) == _local_form(units, x, y),
                "wrong local affine form")
        last = mask
