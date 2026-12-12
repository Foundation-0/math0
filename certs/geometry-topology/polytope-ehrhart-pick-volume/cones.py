"""Independent lattice counts from simplices. No geometry or interpolation imports."""

from collections import Counter
from itertools import combinations, count
from math import comb


def check(test, message):
    if not test:
        raise ValueError(message)


def planar_counts(row):
    """Build tP by adding t (possibly repeated) vertices in each unit triangle."""
    cells = [tuple(map(tuple, triangle)) for triangle in row["triangles"]]
    edges = Counter()
    for a, b, c in cells:
        det = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
        check(det == 1, "nonpositive or nonunit triangle")
        edges.update(tuple(sorted(edge)) for edge in ((a, b), (b, c), (c, a)))
    check(len(cells) == row["area2"], "triangle count")
    check(set(edges.values()) <= {1, 2}, "edge multiplicity")
    rim = [edge for edge, n in edges.items() if n == 1]
    check(len(rim) == row["boundary"], "rim length")
    check(len(row["counts"]) == 8, "polygon dilation coverage")
    for t in range(1, 9):
        pts = set()
        for (x, y), (u, v), (w, z) in cells:
            for i in range(t + 1):
                for j in range(t + 1 - i):
                    k = t - i - j
                    pts.add((i*x + j*u + k*w, i*y + j*v + k*z))
        bd = {(i*x + (t-i)*u, i*y + (t-i)*v)
              for (x, y), (u, v) in rim for i in range(t + 1)}
        check(bd <= pts and len(bd) == t * len(rim), "scaled rim")
        check([len(pts), len(pts - bd)] == row["counts"][t-1], "triangle sumset")


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**i * a * det([r[:i] + r[i+1:] for r in matrix[1:]])
               for i, a in enumerate(matrix[0]) if a)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def dual(rays):
    """Return the index and linear forms taking values D delta_ij on the rays."""
    d = det(rays)
    check(d != 0, "flat cell")
    forms = []
    for i in range(4):
        others = rays[:i] + rays[i+1:]
        forms.append(tuple((1 if d > 0 else -1) * (-1)**(i+j) *
                           det([r[:j] + r[j+1:] for r in others]) for j in range(4)))
    return abs(d), forms


def check_intersection(a, b, forms_b, lifts):
    """Test vertices and edge/plane crossings of A against B, in homogeneous coordinates."""
    shared = set(a) & set(b)
    weights = {i: [dot(f, lifts[i]) for f in forms_b] for i in a}
    for i in set(a) - shared:
        check(min(weights[i]) < 0, "extra vertex in intersection")
    for i, j in combinations(a, 2):
        p, q = weights[i], weights[j]
        for u, v in zip(p, q):
            if u*v < 0:
                # At the crossing, the other weights must exclude this point from B.
                check(any(abs(v)*x + abs(u)*y < 0 for x, y in zip(p, q)),
                      "edges meet outside the common face")


def triangulation(row):
    """Certify a face-to-face complex with all exposed triangles on hull planes."""
    lifts = [tuple(v) + (1,) for v in row["vertices"]]
    cells = [tuple(sorted(cell)) for cell in row["tetrahedra"]]
    check(cells and len(set(cells)) == len(cells), "empty or duplicate cells")
    check(set().union(*cells) == set(range(len(lifts))), "vertex coverage")
    check(all(len(c) == 4 for c in cells), "tetrahedron arity")
    duals = [dual([lifts[i] for i in c]) for c in cells]
    for j, (b, (_, forms)) in enumerate(zip(cells, duals)):
        for i, a in enumerate(cells):
            if i != j:
                check_intersection(a, b, forms, lifts)
    supports = set()
    for x, y, z, b in row["planes"]:
        slack = [b - dot((x, y, z, 0), v) for v in lifts]
        face = frozenset(i for i, s in enumerate(slack) if s == 0)
        check(min(slack) == 0 and max(slack) > 0 and face not in supports, "support")
        supports.add(face)
    degree = Counter(frozenset(f) for c in cells for f in combinations(c, 3))
    used = set()
    for triangle, n in degree.items():
        hull = [f for f in supports if triangle <= f]
        check((n == 1 and len(hull) == 1) or (n == 2 and not hull), "facet incidence")
        used.update(hull)
    check(used == supports, "extraneous plane")
    return lifts, duals


def residues(index, forms):
    """Numerators of all fractional barycentric coordinates modulo the cell lattice."""
    zero = (0, 0, 0, 0)
    seen = {zero}
    todo = [zero]
    steps = list(zip(*forms))
    while todo:
        p = todo.pop()
        for step in steps:
            q = tuple((a+b) % index for a, b in zip(p, step))
            if q not in seen:
                seen.add(q)
                todo.append(q)
    check(len(seen) == index, "lattice index")
    return seen


def half_open(row):
    """Count disjoint half-open cones and their complements at all heights."""
    lifts, duals = triangulation(row)
    # Positive weights give a direction in the interior. Only finitely many
    # integers are roots of any one of the nonzero wall polynomials.
    for base in count(1):
        direction = [sum(base**i * x for i, x in enumerate(col)) for col in zip(*lifts)]
        if all(dot(f, direction) for _, forms in duals for f in forms):
            break
    closed = [0]*5
    strict = [0]*5
    for index, forms in duals:
        opened = [dot(f, direction) < 0 for f in forms]
        for r in residues(index, forms):
            for flip, histogram in ((False, closed), (True, strict)):
                # An open wall replaces coefficient 0 by 1 in the fundamental cell.
                height, rem = divmod(sum(a or index * (s != flip)
                                         for a, s in zip(r, opened)), index)
                check(rem == 0, "nonintegral height")
                histogram[height] += 1
    check(closed == row["h"] + [0] and strict == closed[::-1], "cone numerators")
    # Expand (t+1-k)(t+2-k)(t+3-k) about t+2-k, without interpolation.
    c6 = [0]*4
    for k, n in enumerate(closed):
        u = 2-k
        for j, coeff in enumerate((u**3-u, 3*u*u-1, 3*u, 1)):
            c6[j] += n*coeff
    check(c6 == row["c6"], "cone power coefficients")
    num, den = row["volume"]
    check(den > 0 and sum(closed)*den == 6*num, "cone volume")
    check(len(row["counts"]) == 7, "dilation coverage")
    for t, pair in enumerate(row["counts"], 1):
        calc = [sum(n * comb(t+3-k, 3) for k, n in enumerate(hist))
                for hist in (closed, strict)]
        check(calc == pair, "cone counts")
    return {"name": row["name"], "base": base, "indices": [d for d, _ in duals],
            "closed": closed, "strict": strict}
