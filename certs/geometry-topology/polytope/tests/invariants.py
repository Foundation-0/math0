"""Check transformations and negative controls outside the published examples."""

import ast
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from polytope import geometry as geo, lattice, lp, regular
from polytope.core import Invalid, require


def rejected(message, fn, *args):
    try:
        fn(*args)
    except Invalid as exc:
        require(str(exc) == message, f"wrong failure {exc}")
    else:
        raise RuntimeError(f"missing rejection {message}")


def rationals():
    # Changing the first pivot changes the remaining entries in the row.
    require(geo.rank([(1, 2, 3), (2, 4, 6), (0, 1, 1), (1, 3, 4)]) == 2, "rank")
    v = ((Q(1, 3), -2), (Q(7, 3), -2), (Q(1, 3), Q(-1, 2)))
    rows = geo.facets(v)
    require(rows == ((-3, 0, -1), (0, -1, 2), (3, 4, -1)), "rational support")
    scaled = [tuple(Q(a, 5) for a in row) for row in rows] + [(1, 0, 10), rows[0]]
    recovered = geo.vertices_from_halfspaces(scaled, (1, Q(-3, 2)))
    require(recovered == tuple(sorted(v)), "redundant halfspaces")
    rejected("center outside strict interior", geo.vertices_from_halfspaces, rows, (1, -1))
    rejected("unbounded intersection", geo.vertices_from_halfspaces,
             ((-1, 0, 0), (0, -1, 0), (-1, 1, 1)), (1, 1))
    rejected("lower dimensional hull", geo.facets, ((0, 0), (1, 1), (2, 2)))
    rejected("nonrational entry", geo.facets, ((False, 0), (1, 0), (0, 1)))
    rejected("invalid mask", list, geo.members(-1))


def polars():
    cases = dict(geo.cases())
    for name, dual, scale in (("cube", "octahedron", 1), ("icosahedron", "dodecahedron", 12),
                              ("cube4", "cross4", 1)):
        for source, target in ((name, dual), (dual, name)):
            polar = {tuple(Q(scale*x, b) for x in a) for *a, b in geo.facets(cases[source])}
            require(polar == set(cases[target]), "scaled polar")
    square = cases["square"]
    rows = geo.facets(square)
    active, masks = geo.incidence(square, rows)
    active[0] &= active[0]-1
    rejected("vertex rank", geo.face_lattice, square, rows, active, masks)
    require(geo.h_vector((5, 8, 5)) == (1, 2, 1, 1), "formal transform")
    require(regular.positive(-8, 5) and not regular.positive(-13, 8), "golden sign")
    # Swap the labels of adjacent moment-curve vertices. The f-vector is unchanged.
    pts = cases["cyclic7"]
    pts[0], pts[1] = pts[1], pts[0]
    rows = geo.facets(pts)
    faces = geo.face_lattice(pts, rows, *geo.incidence(pts, rows))
    rejected("Gale evenness", geo.gale, len(pts), faces)


def grids():
    for poly in lattice.POLYGONS.values():
        shear = [(x + 2*y - 3, y + 1) for x, y in poly]
        require(lattice.pick(poly) == lattice.pick(shear), "unimodular invariance")
    rejected("unsupported edge or orientation", lattice.pick, lattice.POLYGONS["box"][::-1])
    rejected("nonlattice polygon", lattice.pick, ((0, 0), (1, 0), (0, Q(1, 2))))
    for r in (1, 2, 3, 5, 7, 13):
        require(lattice.reeve_heights(r) == (0,) + (2,)*(r-1), "lift")
        for t in (1, 2, 6):
            total, interior = lattice.grid("reeve", 3, r, t)
            require(total == comb(t+3, 3) + (r-1)*comb(t+1, 3), "Reeve polynomial")
            require(interior == comb(t-1, 3) + (r-1)*comb(t+1, 3), "Reeve interior")
    # The first non-unimodular tetrahedron with a negative linear coefficient.
    counts = [1] + [lattice.grid("reeve", 3, 13, t)[0] for t in range(1, 4)]
    require(lattice.interpolate(counts)[1] == Q(-1, 6), "linear coefficient")


def walks():
    for d in range(3, 7):
        data = {}
        lp._walk(d, lambda key, *row: data.update({key: row}))
        key = f"lp.d{d}."
        order = []
        for step in range(1 << d):
            mask, *vertex = data[key + f"vertex.{step}"]
            order.append(vertex[d-1])
            costs = data[key + f"reduced.{step}"]
            for j in range(d):
                sign = (-1)**(mask >> j).bit_count()
                entering = j + d*((mask >> j) & 1)
                require(costs[entering] == sign * 2**(d-1-j), "suffix pricing")
                require(costs[(entering+d) % (2*d)] == 0, "basic cost")
        # Generate all vertices directly, without visiting bases or computing prices.
        values = []
        for bits in product((0, 1), repeat=d):
            x = 0
            for upper in bits:
                lower = Q(x, 4)
                x = 1-lower if upper else lower
            values.append(x * 8**(d-1))
        require(order == sorted(values) and len(set(order)) == len(values), "objective order")
        rows, cost = lp._standard_form(d)
        # In unscaled slack units, the final coordinate has the largest price.
        require(max(range(d), key=lambda i: cost[i]*8**i) == d-1, "scaling control")
        changed = [row[:] for row in rows]
        changed[0][-1] += 1
        rejected("dictionary reconstruction", lp._vertex, changed, list(range(d, 2*d)),
                 rows, cost)
        rejected("dual infeasibility", lp._dual, d, [0]*(d-1) + [1], [0]*d,
                 rows, cost, None, key)


def syntax():
    sources = [ROOT / "verify.py", *(ROOT / "polytope").glob("*.py"), *Path(__file__).parent.glob("*.py")]
    for path in sources:
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            require(not isinstance(node, ast.Assert), "optimization-dependent guard")
            if isinstance(node, ast.Constant):
                require(not isinstance(node.value, (float, complex)), "inexact literal")


if __name__ == "__main__":
    for test in (syntax, rationals, polars, grids, walks):
        test()
        print("OK", test.__name__)
