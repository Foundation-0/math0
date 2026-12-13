"""Check exact root, reflection, group and obstruction certificates from scratch."""

import argparse
from collections import Counter, deque
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
import json
from math import factorial, isqrt, prod
from pathlib import Path
import subprocess


DATA = Path(__file__).resolve().parent / "data"
FILES = ("angles.jsonl", "extensions.jsonl", "fivefold.jsonl", "systems.jsonl")
TYPES = [f"{family}{n}" for family, ranks in
         (("A", range(1, 6)), ("B", range(2, 5)), ("C", range(2, 5)),
          ("D", [4]), ("G", [2]), ("F", [4]), ("E", [6, 7, 8])) for n in ranks]
# Counts by squared length in doubled coordinates, determinant, h, |W|.
EXCEPTIONAL = {
    "G2": ({8: 6, 24: 6}, 1, 6, 12),
    "F4": ({4: 24, 8: 24}, 1, 12, 1152),
    "E6": ({8: 72}, 3, 12, 51840),
    "E7": ({8: 126}, 2, 18, 2903040),
    "E8": ({8: 240}, 1, 30, 696729600),
}


class Invalid(ValueError):
    """A certificate or witness failed an exact check."""


def require(test, detail):
    if not test:
        raise Invalid(detail)


def integer_array(value, depth):
    if depth == 0:
        return type(value) is int
    return isinstance(value, list) and all(integer_array(v, depth-1) for v in value)


def read_table(raw):
    rows = []
    depths = {
        "roots": 2, "simple": 2, "cartan": 2, "coxeter": 2, "traces": 2,
        "degrees": 1, "longest": 1, "marks": 1, "signature": 1, "ratios": 1,
    }
    for line in raw.splitlines(keepends=True):
        try:
            row = json.loads(line)
        except (ValueError, UnicodeError) as exc:
            raise Invalid("malformed JSON") from exc
        encoded = json.dumps(row, sort_keys=True, separators=(",", ":"))
        require(line == (encoded + "\n").encode("ascii"), "noncanonical JSON")
        require(type(row) is dict and type(row.get("type")) is str, "row type")
        depths["products"] = 2 if "traces" in row else 1
        for key, value in row.items():
            if key != "type":
                require(integer_array(value, depths.get(key, 0)), "invalid integer field")
        rows.append(row)
    return rows


def load(directory):
    require({p.name for p in directory.iterdir()} == set(FILES), "file inventory")
    raw = {name: (directory / name).read_bytes() for name in FILES}
    manifest = "".join(f"{sha256(blob).hexdigest()}  data/{name}\n"
                       for name, blob in raw.items())
    require((directory.parent / "SHA256SUMS").read_bytes() == manifest.encode("ascii"),
            "SHA256SUMS")
    angles, extensions, fivefold, systems = map(read_table, raw.values())
    for rows, names in ((angles, TYPES), (extensions, ["E9", "E10"]),
                        (fivefold, ["I2(5)", "H3"]), (systems, TYPES)):
        require([row["type"] for row in rows] == names, "type inventory")
    return systems, angles, extensions, fivefold


def invariants(name):
    family, rank = name[0], int(name[1:])
    if family == "A":
        return {8: rank * (rank + 1)}, rank + 1, rank + 1, factorial(rank + 1)
    if family in "BC":
        axial = 4 if family == "B" else 16
        lengths = {axial: 2 * rank, 8: 2 * rank * (rank - 1)}
        return lengths, 2, 2 * rank, 2**rank * factorial(rank)
    if family == "D":
        return {8: 2 * rank * (rank - 1)}, 4, 2 * rank - 2, 2**(rank-1) * factorial(rank)
    return EXCEPTIONAL[name]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def negate(v):
    return tuple(-x for x in v)


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    columns = list(zip(*b, strict=True))
    return [[dot(row, col) for col in columns] for row in a]


def determinant(matrix):
    """Rational elimination with row swaps. Singular inputs are allowed."""
    a = [list(map(Fraction, row)) for row in matrix]
    value = Fraction(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            value = -value
        value *= a[i][i]
        for j in range(i + 1, len(a)):
            scale = a[j][i] / a[i][i]
            if scale:
                a[j] = [x - scale * y for x, y in zip(a[j], a[i])]
    require(value.denominator == 1, "non-integral determinant")
    return value.numerator


def positive_definite(matrix):
    return (matrix == list(map(list, zip(*matrix, strict=True))) and
            all(determinant([row[:i] for row in matrix[:i]]) > 0
                for i in range(1, len(matrix) + 1)))


def diagram(name, n):
    """Expected numbered Dynkin diagram, with coroot in the column."""
    a = [[2 * x for x in row] for row in identity(n)]
    edges = [(i, i + 1) for i in range(n - 1)]
    if name[0] == "E":
        edges = [(0, 2), (1, 3)] + [(i, i + 1) for i in range(2, n - 1)]
    elif name == "D4":
        edges[-1] = (1, 3)
    for i, j in edges:
        a[i][j] = a[j][i] = -1
    if name[0] == "B" or name == "F4":
        i = 1 if name == "F4" else n - 2
        a[i][i + 1] = -2
    elif name[0] == "C":
        a[-1][-2] = -2
    elif name == "G2":
        a[1][0] = -3
    return a


def in_model(name, v):
    """Membership by coordinate patterns, without enumerating sign choices."""
    kind = name[0]
    shape = sorted(abs(x) for x in v if x)
    pair = shape == [2, 2]
    if kind == "A":
        return pair and sum(v) == 0
    if kind in "BCD":
        return pair or (kind == "B" and shape == [2]) or (kind == "C" and shape == [4])
    if kind == "G":
        return sum(v) == 0 and (pair or shape == [2, 2, 4])
    if kind == "F":
        return pair or shape in ([2], [1] * 4)
    spinor = shape == [1] * 8 and prod(v) == 1
    return ((pair or spinor) and (name == "E8" or v[6] == -v[7])
            and (name != "E6" or v[5] == v[6]))


def check_model(name, roots, simple, lengths):
    n = int(name[1:])
    dim = {"A": n + 1, "E": 8, "G": 3}.get(name[0], n)
    require(len(roots) == sum(lengths.values()), "cardinality")
    require(roots == sorted(set(roots)), "duplicate or unordered roots")
    require(all(len(v) == dim and in_model(name, v) for v in roots), "ambient model")
    norms = Counter(dot(v, v) for v in roots)
    require(norms == lengths and 0 not in norms, "length distribution")
    require(len(simple) == n and set(simple) <= set(roots), "simple roots")
    if name == "E8":
        require(sum(0 in v for v in roots) == 112 and
                sum(0 not in v for v in roots) == 128, "spinor split")


def check_cartan(name, simple, a, det, expected):
    require(a == diagram(name, len(simple)), "Dynkin diagram")
    grams = [[dot(u, v) for v in simple] for u in simple]
    norms = [dot(v, v) for v in simple]
    for i, row in enumerate(a):
        for j, x in enumerate(row):
            require(x == 2 if i == j else x <= 0, "Cartan sign")
            require((x == 0) == (a[j][i] == 0), "Cartan zero pattern")
            require(x * norms[j] == 2 * grams[i][j], "Cartan pairing")
    require(positive_definite(grams), "positive definite symmetrization")
    require(determinant(a) == det == expected, "Cartan determinant")
    if name == "E8":
        require(grams == [[4 * x for x in row] for row in a]
                and all(row[i] % 2 == 0 for i, row in enumerate(a)),
                "even unimodular Gram matrix")


def coordinates(simple, a, roots):
    """Grow the simple orbits, retaining both ambient and simple coordinates."""
    unit = list(map(tuple, identity(len(a))))
    basis = dict(zip(simple, unit))
    todo = deque(simple)
    while todo:
        v = todo.popleft()
        for j, alpha in enumerate(simple):
            coeff = list(basis[v])
            k = sum(x * row[j] for x, row in zip(coeff, a))
            coeff[j] -= k
            w = tuple(x - k*y for x, y in zip(v, alpha))
            require(w in roots, "incomplete simple orbit")
            if w in basis:
                require(basis[w] == tuple(coeff), "coordinate disagreement")
            else:
                basis[w] = tuple(coeff)
                todo.append(w)
    require(basis.keys() == roots, "simple orbits do not cover roots")
    require(all(min(v) >= 0 or max(v) <= 0 for v in basis.values()), "mixed root signs")
    if len(a) == 4 and a == diagram("D4", 4):
        coeffs = set(basis.values())
        for i, j, k in permutations((0, 2, 3)):
            require({(v[i], v[1], v[j], v[k]) for v in coeffs} == coeffs, "triality")
    return basis


def check_pairs(name, roots, simple, angles, dump=None):
    """Every ordered pair, including both orientations and both kinds of equality."""
    index = {v: i for i, v in enumerate(roots)}
    norms = [dot(v, v) for v in roots]
    products, ratios = [0] * 4, [0] * 3
    generators = {}
    for alpha, u in zip(roots, norms):
        opposite = negate(alpha)
        require(opposite in index and u > 0, "nonzero and opposite")
        dots = Counter()
        perm = []
        for beta, v in zip(roots, norms):
            d = dot(alpha, beta)
            dots[d] += 1
            disc = u*v - d*d
            require(disc >= 0 and (disc == 0) == (beta in (alpha, opposite)), "reducedness")
            p, r = divmod(2*d, u)
            q, s = divmod(2*d, v)
            require(r == s == 0, "crystallographic pairing")
            product = p*q
            require(product*u*v == 4*d*d, "angle identity")
            if disc:
                require(0 <= product < 4, "crystallographic bound")
                products[product] += 1
                ratio, rem = divmod(max(u, v), min(u, v))
                require(rem == 0 and 1 <= ratio <= 3, "squared-length ratio")
                if d:
                    require(min(abs(p), abs(q)) == 1 and ratio == product,
                            "nonorthogonal lengths")
                ratios[ratio-1] += 1
            else:
                require(product == 4, "parallel angle")
            image = tuple(b - p*a for a, b in zip(alpha, beta))
            require(image in index, "reflection closure")
            perm.append(index[image])
            if dump is not None:
                dump.extend(f"{d} {product} {index[image]}\n".encode("ascii"))
        require(all(perm[y] == x for x, y in enumerate(perm)), "reflection involution")
        if name == "E8":
            require(dots == {-8: 1, -4: 56, 0: 126, 4: 56, 8: 1}, "E8 dot distribution")
        if alpha in simple:
            generators[alpha] = tuple(perm)
    require(sum(products) == sum(ratios) == len(roots) * (len(roots)-2), "pair census")
    require(angles == {"type": name, "products": products, "ratios": ratios},
            "angle histogram")
    return [generators[v] for v in simple]


def compose(p, q):
    return tuple(p[x] for x in q)


def check_actions(row, roots, simple, coords, generators, dump=None):
    rank = len(simple)
    h = row["h"]
    require(len(roots) == rank * h, "Coxeter number")
    unit = tuple(range(len(roots)))
    positive = {i for i, v in enumerate(roots) if min(coords[v]) >= 0}
    negative = set(unit) - positive
    require(len(positive) == len(negative), "root partition")
    c = unit
    for alpha, s in zip(simple, generators, strict=True):
        require([i for i in positive if s[i] in negative] == [roots.index(alpha)],
                "simple reflection sign change")
        c = compose(c, s)
    # Read the images from the ambient root permutations, then power as integers.
    cols = [coords[roots[c[roots.index(v)]]] for v in simple]
    matrix = list(map(list, zip(*cols)))
    require(matrix == row["coxeter"], "Coxeter matrix")
    power = identity(rank)
    action = unit
    for k in range(1, h + 1):
        power = multiply(power, matrix)
        action = compose(c, action)
        require((power == identity(rank)) == (k == h), "matrix order")
        require((action == unit) == (k == h), "permutation order")
        if k < h:
            require(all(i != x for i, x in enumerate(action)), "short Coxeter orbit")
        if dump is not None:
            dump.extend("".join(f"{i}\n" for i in action).encode("ascii"))

    word = row["longest"]
    require(len(word) == len(positive), "longest length")
    w = unit
    for j in word:
        require(1 <= j <= rank, "reflection index")
        w = compose(w, generators[j-1])
    require({w[i] for i in positive} == negative, "longest inversion set")
    require({roots[w[roots.index(v)]] for v in simple} == set(map(negate, simple)),
            "opposite simple system")
    require(compose(w, w) == unit, "longest involution")


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def distances(start, neighbors):
    """Histogram of shortest word lengths on a finite orbit or group."""
    queue = deque([start])
    seen = {start: 0}
    while queue:
        v = queue.popleft()
        for w in neighbors(v):
            if w not in seen:
                queue.append(w)
                seen[w] = seen[v] + 1
    counts = Counter(seen.values())
    return [counts[k] for k in range(max(counts) + 1)]


def parabolic_series(a):
    """Factor the length polynomial along the chain of leading subdiagrams."""
    series = [1]
    for m in range(1, len(a) + 1):
        # Last fundamental weight. Pairings with the first m coroots are coordinates.
        start = (0,) * (m - 1) + (1,)

        def neighbors(y):
            for i, yi in enumerate(y):
                if yi:
                    yield tuple(y[j] - yi * a[i][j] for j in range(m))

        series = convolution(series, distances(start, neighbors))
    return series


def check_group(row, generators, order):
    degrees = row["degrees"]
    require(len(degrees) == len(generators) and degrees == sorted(degrees)
            and degrees[0] >= 2 and degrees[-1] == row["h"], "degree range")
    require(prod(degrees) == row["order"] == order, "group order")
    series = parabolic_series(row["cartan"])
    require(sum(series) == order, "parabolic indices")
    require(len(series) == 1 + len(row["longest"]) and series[-1] == 1,
            "longest coefficient")
    expected = [1]
    for degree in degrees:
        expected = convolution(expected, [1] * degree)
    require(series == expected, "fundamental degrees")
    if order <= 1152:
        unit = tuple(range(len(row["roots"])))
        full = distances(unit, lambda w: (compose(s, w) for s in generators))
        require(sum(full) == order and full == series, "Cayley graph")


def check_system(row, angles, dump=None):
    fields = "type roots simple cartan det degrees order h coxeter longest"
    require(set(row) == set(fields.split()), "system fields")
    name = row["type"]
    lengths, det, h, order = invariants(name)
    roots = list(map(tuple, row["roots"]))
    simple = list(map(tuple, row["simple"]))
    check_model(name, roots, simple, lengths)
    check_cartan(name, simple, row["cartan"], row["det"], det)
    coords = coordinates(simple, row["cartan"], set(roots))
    if dump is not None:
        for v in roots:
            dump.extend((" ".join(map(str, v)) + "\n").encode("ascii"))
    generators = check_pairs(name, roots, simple, angles, dump)
    require(row["h"] == h, "expected order of c")
    check_actions(row, roots, simple, coords, generators, dump)
    check_group(row, generators, order)
    return coords


def check_extensions(rows, coords):
    """Recover the affine node as minus the highest root of the checked E8."""
    affine, hyperbolic = rows
    for row in rows:
        require(set(row) == {"type", "cartan", "det", "marks", "signature"},
                "extension fields")
    highest = max(coords, key=lambda v: sum(coords[v]))
    require(all(all(a <= b for a, b in zip(v, coords[highest]))
                for v in coords.values()), "highest root")
    inverse = {v: root for root, v in coords.items()}
    order = (7, 6, 5, 4, 3, 2, 0, 1)
    units = list(map(tuple, identity(8)))
    vectors = [negate(highest)] + [inverse[units[j]] for j in order]
    marks = [1] + [coords[highest][j] for j in order]
    require(marks == affine["marks"] == [1, 2, 3, 4, 5, 6, 4, 2, 3]
            and sum(marks) == 30, "affine marks")
    a = affine["cartan"]
    require([[4*x for x in row] for row in a] ==
            [[dot(v, w) for v in vectors] for w in vectors], "affine diagram")
    require(all(dot(row, marks) == 0 for row in a), "affine null vector")
    require(determinant(a) == affine["det"] == 0, "affine determinant")
    require(positive_definite([row[1:] for row in a[1:]])
            and affine["signature"] == [8, 0, 1], "affine inertia")

    b = hyperbolic["cartan"]
    extra = [-1] + [0] * 8
    require(b == [row + [x] for row, x in zip(a, extra)] + [extra + [2]]
            and hyperbolic["marks"] == [], "overextension")
    require(determinant(b) == hyperbolic["det"] == -1, "hyperbolic determinant")
    # Deleting node 9 leaves E9. Every other deletion is positive definite.
    for j in range(9):
        minor = [row[:j] + row[j+1:] for i, row in enumerate(b) if i != j]
        require(positive_definite(minor), "hyperbolic deletion")
    # The lifted affine null vector acquires negative norm at last coordinate 1/2.
    witness = [2*x for x in marks] + [1]
    require(dot(witness, [dot(r, witness) for r in b]) == -2
            and hyperbolic["signature"] == [9, 1, 0], "Lorentzian inertia")


def check_fivefold(rows):
    """Exact obstruction in Z[t]/(t²+t−1), where t = 2 cos(2π/5)."""
    # z^2 (t^2 + t - 1) = Phi_5(z) for t=z+z^-1.
    laurent = Counter(i+j for i in (-1, 1) for j in (-1, 1))
    laurent.update((-1, 1))
    laurent[0] -= 1
    require([laurent[i-2] for i in range(5)] == [1]*5, "fifth cyclotomic")
    require(isqrt(5)**2 < 5 < (isqrt(5)+1)**2, "irrational discriminant")

    def times_t(pair):
        a, b = pair
        return b, a-b

    # In the basis (1,t), 4 cos²(π/5) = 2+t and 4 cos²(2π/5) = t².
    t = (0, 1)
    acute, other = (2, 1), times_t(t)
    for a, b in (acute, other):
        square = a*a + b*b, 2*a*b - b*b
        require(square == (3*a-1, 3*b) and b != 0, "pentagonal angle polynomial")
    require(other == (1, -1), "conjugate angles")

    # R is the reflection product, det R=1, tr R=t. Power by Cayley-Hamilton.
    # Track R^k = x I + y R. The fixed axis of H3 adds one to the trace.
    zero, one = (0, 0), (1, 0)
    x, y = one, zero
    planar = []
    for k in range(1, 6):
        x, y = negate(y), tuple(a + b for a, b in zip(x, times_t(y)))
        require(((x, y) == (one, zero)) == (k == 5), "dihedral order")
        planar.append(tuple(2*a + b for a, b in zip(x, times_t(y))))
    for fixed, row in enumerate(rows):
        require(set(row) == {"type", "dimension", "products", "traces"}
                and row["dimension"] == 2 + fixed, "reflection dimension")
        require(row["products"] == [list(acute), list(other)], "pentagonal products")
        traces = [[a + fixed, b] for a, b in planar]
        require(row["traces"] == traces and all(b != 0 for _, b in traces[:4])
                and traces[4] == [2 + fixed, 0], "rotation traces")


def verify(directory, native=None):
    systems, angles, extensions, fivefold = load(directory)
    dump = bytearray() if native else None
    for row, histogram in zip(systems, angles, strict=True):
        name = row["type"]
        try:
            coords = check_system(row, histogram, dump if name == "E8" else None)
        except Invalid as exc:
            raise Invalid(f"{name} failed {exc}") from exc
    check_extensions(extensions, coords)
    check_fivefold(fivefold)
    counts = [len(r["roots"]) for r in systems]
    products = [sum(values) for values in zip(*(r["products"] for r in angles))]
    require(all(products), "all four angle classes")
    bfs = [r["order"] for r in systems if r["order"] <= 1152]
    print(f"PASS {len(counts)} systems, {sum(counts)} roots, {sum(n*n for n in counts)} "
          f"ordered pairs, products 0..3 {products}")
    print(f"PASS {len(bfs)} Cayley graphs, {sum(bfs)} elements, {len(systems)} "
          "length polynomials, E9, E10, I2(5), H3")
    if native:
        actual = subprocess.check_output([str(native.resolve()), "--dump"])
        require(actual == dump, "native versus Python witness mismatch")
        print("PASS native versus Python, all E8 coordinates, pairs and 7200 orbit steps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="compare the complete native E8 stream")
    args = parser.parse_args()
    try:
        verify(DATA, args.native)
    except Invalid as error:
        raise SystemExit(f"FAIL {error}") from error
