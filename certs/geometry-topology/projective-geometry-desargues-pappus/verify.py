"""Reconstruct incidences from integer lifts without using the generators."""

import json
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


class Invalid(ValueError):
    """The candidate does not certify the stated configuration."""


def require(condition, reason):
    if not condition:
        raise Invalid(reason)


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y*w-z*v, z*u-x*w, x*v-y*u


def join(a, b):
    line = cross(a, b)
    require(any(line), "coincident points or lines")
    require(dot(line, a) == dot(line, b) == 0, "incidence")
    return line


# In the dual plane the very same operation intersects two lines.
meet = join


def det(a, b, c):
    return dot(a, cross(b, c))


def equal(a, b):
    require(any(a) and any(b) and not any(cross(a, b)), "projective mismatch")


def transform(h, x):
    return tuple(dot(row, x) for row in h)


def triangle(a, b, c):
    require(det(a, b, c) != 0, "degenerate triangle")
    return join(b, c), join(c, a), join(a, b)


def axis(points):
    a, b, c = points
    line = join(a, b)
    require(det(a, b, c) == 0, "nonzero determinant")
    equal(line, join(b, c))
    equal(line, join(c, a))
    return line


def ratio(points):
    """Compute using all usable coordinate projections to the projective line."""
    a, b, c, d = points
    bc, ad = join(b, c), join(a, d)
    require(dot(bc, a) == dot(bc, d) == 0, "range not collinear")
    ac, bd = cross(a, c), cross(b, d)
    values = {Fraction(ac[i]*bd[i], bc[i]*ad[i]) for i in range(3) if bc[i]}
    require(len(values) == 1, "inconsistent minors")
    return values.pop()


def ranges(r):
    h = r["H"]
    dual = triangle(*h)
    u, v = r["basis"]
    support = join(u, v)
    src, dst = r["points"], r["images"]
    for (s, t), p, q in zip(r["parameters"], src, dst):
        equal(p, tuple(s*x + t*y for x, y in zip(u, v)))
        equal(q, transform(h, p))
    equal(join(*dst[:2]), transform(dual, support))

    num, den = r["ratio"]
    require(den != 0, "undefined ratio")
    value = ratio(src)
    require(value == Fraction(num, den) and value not in (0, 1), "ratio witness")
    # Project the range to a pencil through a point outside its support.
    vertex = next(e for e in ((1,0,0), (0,1,0), (0,0,1)) if dot(e, support))
    rays = [join(vertex, p) for p in src]
    images = [join(transform(h, vertex), q) for q in dst]
    for ray, image in zip(rays, images):
        equal(transform(dual, ray), image)
    require(ratio(rays) == ratio(images) == value, "pencil ratio")
    forms = [value, 1-value, 1/value, 1/(1-value), (value-1)/value, value/(value-1)]
    counts = Counter()
    for order in permutations(range(4)):
        original = ratio([src[i] for i in order])
        image = ratio([dst[i] for i in order])
        require(original - image == 0, "projectivity changed the ratio")
        counts[original] += 1
    require(counts == Counter(forms * 4), "permutation multiplicities")
    return len(counts)


def harmonic(r):
    a, b, c, d = r["range"]
    e, f, m, n = r["quadrangle"]
    for triple in combinations((e, f, m, n), 3):
        require(det(*triple) != 0, "incomplete quadrangle")
    ab = join(a, b)
    equal(c, meet(ab, join(e, f)))
    equal(m, meet(join(a, e), join(b, f)))
    equal(n, meet(join(a, f), join(b, e)))
    equal(d, meet(ab, join(m, n)))
    equal(a, meet(join(e, m), join(f, n)))
    equal(b, meet(join(e, n), join(f, m)))
    third = meet(join(e, f), join(m, n))
    require(det(a, b, third) != 0, "diagonal collinearity in characteristic zero")
    require(ratio(r["range"]) == -1, "nonharmonic range")


def perspective(r, converse):
    a, b = r["left"], r["right"]
    sides = triangle(*a), triangle(*b)
    # Verify both relations and reconstruct both the axis and center.
    # The witnesses in the two datasets are dual to one another.
    def from_center():
        rays = [join(p, q) for p, q in zip(a, b)]
        equal(axis(rays), r["center"])
        return rays

    def from_axis():
        meets = [meet(u, v) for u, v in zip(*sides)]
        equal(axis(meets), r["axis"])
        return meets

    if converse:
        from_axis()
        derived = from_center()
    else:
        from_center()
        derived = from_axis()
    for result, witness in zip(derived, r["witnesses"]):
        equal(result, witness)


def pappus(r):
    left, right = r["left"], r["right"]
    meet(axis(left), axis(right))
    points = []
    for i, j in ((0, 1), (1, 2), (2, 0)):
        points.append(meet(join(left[i], right[j]), join(right[i], left[j])))
    require(det(*points) == 0, "Pappus determinant")
    for result, witness in zip(points, r["points"]):
        equal(result, witness)


PERSPECTIVE = dict(left=(3, 3), right=(3, 3), axis=(3,), center=(3,), witnesses=(3, 3))
FAMILIES = {
    "ranges": (512, ranges, dict(H=(3, 3), basis=(2, 3), parameters=(4, 2),
                                points=(4, 3), images=(4, 3), ratio=(2,))),
    "harmonic": (512, harmonic, dict(range=(4, 3), quadrangle=(4, 3))),
    "desargues": (2048, lambda r: perspective(r, False), PERSPECTIVE),
    "converse": (2048, lambda r: perspective(r, True), PERSPECTIVE),
    "pappus": (2048, pappus, dict(left=(3, 3), right=(3, 3), points=(3, 3))),
}


def shape(item, dims):
    if not dims:
        return type(item) is int
    return (type(item) is list and len(item) == dims[0]
            and all(shape(x, dims[1:]) for x in item))


def certify(family, row):
    _, test, schema = FAMILIES[family]
    require(type(row) is dict and row.keys() == schema.keys(), "wrong fields")
    for key, dims in schema.items():
        require(shape(row[key], dims), "wrong shape or type for " + key)
    return test(row)


def reject(family, row):
    try:
        certify(family, row)
    except Invalid:
        return 1
    raise Invalid(f"{family} accepted a mutation: {row}")


def mutations(family, source):
    """Change each integer separately, then test malformed and degenerate inputs."""
    killed = 0
    for key, dims in FAMILIES[family][2].items():
        row = deepcopy(source)
        del row[key]
        killed += reject(family, row)
        for i in range(dims[0]):
            for j in range(dims[-1] if len(dims) > 1 else 1):
                row = deepcopy(source)
                target, index = (row[key][i], j) if len(dims) > 1 else (row[key], i)
                target[index] += 1
                killed += reject(family, row)
        row = deepcopy(source)
        row[key][0] = False
        killed += reject(family, row)
    if family == "ranges":
        for key in ("H", "basis", "parameters", "points", "images"):
            row = deepcopy(source)
            row[key][1] = row[key][0]
            killed += reject(family, row)
        row = deepcopy(source)
        row["ratio"][1] = 0
        killed += reject(family, row)
    else:
        key = "quadrangle" if family == "harmonic" else "left"
        row = deepcopy(source)
        row[key][2] = row[key][1]
        killed += reject(family, row)
    return killed


def boundary_cases():
    # The first vertex lies on both supports. X and Z coincide.
    row = dict(left=[[0,0,1], [1,0,0], [1,0,1]],
               right=[[0,1,0], [0,1,1], [0,1,2]],
               points=[[0,1,0], [1,1,2], [0,1,0]])
    certify("pappus", row)

    # The line at infinity, rational lifts, and a change of working chart.
    a, b, c, d = (1,0,0), (0,1,0), (1,1,0), (2,1,0)
    h = ((0,0,1), (0,Fraction(1,3),0), (Fraction(-7,2),0,0))
    for quad, value in (((a,b,c,d), 2), ((a,b,a,d), 0), ((a,b,c,c), 1)):
        image = [transform(h, p) for p in quad]
        require(ratio(quad) == ratio(image) == value, "boundary ratio")
    # Perturbing a representative by a nonzero factor preserves its point.
    equal((0, 0, 5), (0, 0, 6))


def main():
    boundary_cases()
    orbits = Counter()
    killed = 0
    for family, (expected, _, _) in FAMILIES.items():
        records = (DATA / (family + ".jsonl")).read_text(encoding="ascii").splitlines()
        require(len(records) == len(set(records)) == expected, "row count or duplicate")
        for line, raw in enumerate(records, 1):
            row = json.loads(raw)
            require(raw == json.dumps(row, sort_keys=True, separators=(",", ":")),
                    "noncanonical JSON or duplicate key")
            try:
                outcome = certify(family, row)
            except Invalid as exc:
                raise Invalid(f"{family}:{line}: {exc}") from exc
            if outcome:
                orbits[outcome] += 1
        killed += mutations(family, json.loads(records[2]))
        print(f"{family} rows={expected} residual=0")
    require(set(orbits) == {3, 6}, "missing generic or harmonic orbit")
    print(f"S4 permutations={24*sum(orbits.values())} orbit6={orbits[6]} "
          f"orbit3={orbits[3]} rejected_mutations={killed}")


if __name__ == "__main__":
    main()
