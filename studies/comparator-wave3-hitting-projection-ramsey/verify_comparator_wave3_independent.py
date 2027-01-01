"""Independent exact checks for three uncompiled statements. Run with Python 3.

Reads only the three Lean inputs. The proofs of the quantified steps are in
the accompanying notes. Finite checks here are reproducible falsification tests.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path


def check(test, label):
    if not test:
        raise ValueError(label)


def sources():
    base = Path(__file__).resolve().parent / "refs" / "ComparatorChallenges"
    pins = (
        ("FormulaHitting", 57, 62,
         "23f279f5ed50b1a8a86df490c0157866e120a279b552489f1ae180e7dd3f01bd"),
        ("ProjectionVolume", 45, 55,
         "877aba27508a77a7654082a4f12a5ba15159b0ddfd69d3c9e8cfdd58d3bf5e40"),
        ("EuclideanRamseySpherical", 19, 22,
         "399d877ea645bc6eff835c592f970fa6432238f729f9131559a335c2a6fa41e2"),
    )
    if not base.exists():
        print("Source SKIP | refs/ absent, external Lean files not available")
        return
    for stem, lo, hi, pin in pins:
        data = (base / (stem + ".lean")).read_bytes()
        check(sha256(data).hexdigest() == pin, "Lean source drift " + stem)
        print(f"refs/ComparatorChallenges/{stem}.lean:{lo}–{hi} [uncompiled_source]")
        print("\n".join(data.decode().splitlines()[lo - 1:hi]))


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def eye(n):
    return tuple(unit(n, j) for j in range(n))


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def rowmul(u, rows):
    return tuple(dot(u, y) for y in zip(*rows))


def multiply(a, b):
    return tuple(rowmul(row, b) for row in a)


def det(rows):
    """Sparse Euclidean row operations. Every step preserves |det|."""
    n = len(rows)
    a = [{j: x for j, x in enumerate(row) if x} for row in rows]
    check(all(len(row) == n for row in rows), "integer determinant shape")
    sign = 1
    for k in range(n):
        for i in range(k+1, n):
            while k in a[i]:
                q = a[k].get(k, 0) // a[i][k]
                for j, x in a[i].items():
                    a[k][j] = a[k].get(j, 0) - q*x
                    if not a[k][j]:
                        del a[k][j]
                a[k], a[i] = a[i], a[k]
                sign = -sign
        if k not in a[k]:
            return 0
    return sign * prod(row[j] for j, row in enumerate(a))


def eliminate(rows):
    """Incremental row basis with a record of pivots and coordinate map."""
    basis, pivots = [], []

    def reduce_row(v):
        w = list(v)
        coord = []
        for e, j in zip(basis, pivots):
            a = w[j]
            coord.append(a)
            w = [x - a * y for x, y in zip(w, e, strict=True)]
        return tuple(coord), w

    for row in rows:
        _, w = reduce_row(row)
        if any(w):
            j = next(i for i, x in enumerate(w) if x)
            pivots.append(j)
            basis.append(tuple(Q(x, w[j]) for x in w))

    def coordinates(row):
        coef, rem = reduce_row(row)
        check(not any(rem), "row outside span")
        return coef
    return basis, pivots, coordinates


# Polynomials are increasing coefficient tuples, with () denoting zero.
def trim(values):
    a = list(values)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def plus(*args):
    v = [0] * max(map(len, args), default=0)
    for p in args:
        for k, x in enumerate(p):
            v[k] += x
    return trim(v)


def times(*args):
    v = (1,)
    for p in args:
        if not (p and v):
            return ()
        w = [0] * (len(v) + len(p) - 1)
        for j, x in enumerate(p):
            for k, y in enumerate(v):
                w[j + k] += x * y
        v = trim(w)
    return v


def deriv(p):
    return trim(k * p[k] for k in range(1, len(p)))


def order(p):
    return next(k for k, x in enumerate(p) if x)


def pdet(a):
    # Wedge one polynomial row at a time. A bit mask indexes the minor.
    minors = {0: (1,)}
    for row in a:
        higher = {}
        for mask, val in minors.items():
            for j, p in enumerate(row):
                if (mask >> j) & 1:
                    continue
                idx = mask | (1 << j)
                sign = (-1)**((mask >> (j+1)).bit_count())
                higher[idx] = plus(higher.get(idx, ()), times((sign,), val, p))
        minors = higher
    return minors[(1 << len(a))-1]


# FormulaHitting.lean:8–53. Trees have integer variables (one-based pole
# indices), Fraction scalars and binary operator nodes. Direct word recursion.
def size(tree):
    return 1 + sum(size(x) for x in tree[1:]) if isinstance(tree, tuple) else 1


def coeff(tree, w):
    if type(tree) is int:
        return int(w == (tree,))
    if type(tree) is Q:
        return tree if not w else 0
    op, x, y = tree
    if op == "+":
        return coeff(x, w) + coeff(y, w)
    check(op == "*", "unknown operator")
    return sum(coeff(x, w[:j]) * coeff(y, w[j:]) for j in range(len(w) + 1))


def generator(a, h, special=False):
    if special:
        check(h == a == 1, "singleton branch")
        return ((1,),)
    return tuple(tuple(Q((-1) ** (i - j - 1), i * a ** (i - j)) if j < i else 0
                       for j in range(h)) for i in range(h))


def eval_matrix(tree, gens):
    if type(tree) is int:
        return gens[tree - 1]
    if type(tree) is Q:
        return tuple(tuple(tree * x for x in row) for row in eye(len(gens[0])))
    op, left, right = tree
    a, b = eval_matrix(left, gens), eval_matrix(right, gens)
    if op == "*":
        return multiply(a, b)
    return tuple(tuple(x + y for x, y in zip(u, v)) for u, v in zip(a, b))


def integral(w, h, q=0):
    # Apply to t^q by solving (t+a)y'=z, y(0)=0. Inner letters act first.
    z = unit(h, q)
    for a in reversed(w):
        y = [0]
        for i in range(1, h):
            y.append(Q(z[i - 1] - (i - 1) * y[-1], i * a))
        z = tuple(y)
    return z


def words(n, m):
    for l in range(m + 1):
        yield from product(range(1, n + 1), repeat=l)


def residuals(n, tree, m):
    domain = list(words(n, m))
    rows = [tuple(coeff(tree, u + w) for w in domain) for u in domain]
    basis, _, coords = eliminate(rows)
    r = len(basis)
    check(0 < r <= size(tree) + 1, "left quotient bound")
    b, c = coords(rows[0]), tuple(v[0] for v in basis)
    matrices = {}
    for i in range(1, n + 1):
        shifted = []
        for v in basis:
            table = dict(zip(domain, v))
            shifted.append(coords(tuple(table.get((i,) + w, 0) for w in domain)))
        matrices[i] = tuple(shifted)
    reps, reachable = {}, []
    for w in words(n, m + 1):
        mat = eye(r) if not w else multiply(reps[w[:-1]], matrices[w[-1]])
        if len(w) > m:
            check(not any(map(any, mat)), "non-nilpotent shift product")
            continue
        reps[w] = mat
        reachable.append(rowmul(b, mat))
        check(dot(reachable[-1], c) == coeff(tree, w), "word order or coordinates")
    check(len(eliminate(reachable)[0]) == r and any(c), "lost span or evaluation")
    return b, c, matrices, reps


def residual_product():
    # Coefficientwise in the two independent word bases, with multiplicities.
    # The free product concatenates words. The shift deletes a matching head.
    basis = list(words(2, 3))
    for u, v, i in product(basis, basis, (1, 2)):
        uv = u + v
        actual = [uv[1:]] if uv[:1] == (i,) else []
        lhs = [u[1:] + v] if u[:1] == (i,) else []
        rhs = [v[1:]] if not u and v[:1] == (i,) else []
        check(actual == lhs + rhs, "product residual including empty first word")
    # In local z=t+a_i coordinates compute the numerator over z^(k+1)
    # of (U(z)/z^k)' on monomials. A term z^k would give a simple pole.
    for k in range(1, 10):
        for j in range(11):
            U = (0,)*j + (1,)
            num = plus(times((0, 1), deriv(U)), times((-k,), U))
            check(num == trim((0,)*j + (j-k,)), "principal part derivative")
            check(len(num) <= k or num[k] == 0, "rational derivative residue")
            if j == 0:
                check(num[0] == -k != 0, "pole order must increase")


def wronskian(n, tree, m, expected):
    b, c, matrices, reps = residuals(n, tree, m)
    r = len(b)
    L = comb(r, 2)
    degree = L * (n - 1)
    h = degree + r + 3
    ints = {w: integral(w, h) for w in reps}
    Y = [[plus(*(times((mat[i][j],), ints[w]) for w, mat in reps.items()))
          for j in range(r)] for i in range(r)]
    check(trim(pdet(Y)[:h]) == (1,), "nilpotent fundamental determinant")
    P = times(*((i, 1) for i in matrices))
    A = {i: times(*((k, 1) for k in matrices if k != i)) for i in matrices}
    for i in matrices:
        check(times((i, 1), A[i]) == P, "denominator clearing")
        for j in matrices:
            val = sum(x * (-j) ** k for k, x in enumerate(A[i]))
            check(bool(val) == (i == j), "simple pole separation")
    C = [[plus(*(times((mat[u][v],), A[i]) for i, mat in matrices.items()))
          for v in range(r)] for u in range(r)]
    for u, v in product(range(r), repeat=2):
        diff = plus(times(P, deriv(Y[u][v])),
                    *(times((-1,), C[u][j], Y[j][v]) for j in range(r)))
        check(not any(diff[:h - 1]), "formal system")
    # Exercise the exact column completion and all denominator-cleared rows.
    pivot = next(i for i, x in enumerate(c) if x)
    cols = [c] + [e for i, e in enumerate(eye(r)) if i != pivot]
    YC = [[plus(*(times((col[j],), row[j]) for j in range(r))) for col in cols]
          for row in Y]
    v = [(x,) for x in b]
    g = [plus(*(times((b[i],), YC[i][j]) for i in range(r))) for j in range(r)]
    check(order(g[0]) == expected, "first column valuation")
    V, W = [], []
    for k in range(r):
        V.append(v)
        W.append(g)
        check(all(len(x) <= 1 + k * (n - 1) for x in v), "numerator row degree")
        for j in range(r):
            lhs = times(g[j], *([P] * k))
            rhs = plus(*(times(v[i], YC[i][j]) for i in range(r)))
            check(trim(lhs[:h-k]) == trim(rhs[:h-k]), "Wronskian row equality")
        g = [deriv(x) for x in g]
        v = [plus(times(P, deriv(v[j])), times((-k,), deriv(P), v[j]),
                  *(times(v[i], C[i][j]) for i in range(r))) for j in range(r)]
    poly, wr = pdet(V), pdet(W)
    change = (-1) ** pivot * c[pivot]
    if n == 2 and r == 4 and m == 2 and expected == 3:
        # Completion in the computed basis puts the four functions in order
        # H, 1, I_X, -I_Y. The determinant sign depends on this ordering.
        check(times((change,), poly) == times((-1,), P, P) == (-4, -12, -13, -6, -1),
              "signed commutator polynomial")
    check(poly and len(poly) <= degree + 1, "determinant degree and nonvanishing")
    check(trim(times(wr, *([P] * L))[:h-r+1]) == times((change,), poly),
          "Wronskian determinant identity")
    _, leading, _ = eliminate([v + (0,) * (h - len(v)) for v in W[0]])
    check(len(leading) == r and order(wr) == sum(leading) - L == order(poly),
          "Wronskian order after basis reduction")
    F = [[prod(j - t for t in range(i)) for j in leading] for i in range(r)]
    check(det(F) == prod(y - x for x, y in combinations(leading, 2)) != 0,
          "falling factorial determinant")
    check(expected <= order(wr) + r - 1 <= degree + r - 1 <= n * size(tree)**2,
          "order bound")
    return r


def formula_checks():
    residual_product()
    x, y = 1, 2
    linear = ("+", x, ("*", Q(-2), y))
    comm = ("+", ("*", x, y), ("*", Q(-1), ("*", y, x)))
    cubic = ("*", ("*", x, y), x)
    mixed = ("*", ("+", Q(2, 3), x), ("+", y, Q(-3, 7)))
    cases = [
        (1, Q(3), 0, 0, 3), (1, x, 1, 1, 1), (2, y, 1, 1, Q(1, 2)),
        (1, ("*", x, x), 2, 2, Q(1, 2)), (2, linear, 1, 2, Q(-1, 4)),
        (2, comm, 2, 3, Q(-1, 24)), (2, cubic, 3, 3, Q(1, 12)),
        (2, mixed, 2, 0, Q(-2, 7)),
    ]
    ranks = []
    for n, f, m, v, a in cases:
        s = size(f)
        ranks.append(wronskian(n, f, m, v))
        d = 1 if (n, s) == (1, 1) else 2 * n * s**2
        if d == 1:
            single = generator(1, 1, True)
            check(eval_matrix(f, [single]) == ((a,),), "special evaluation")
            check(generator(1, 1) == ((0,),), "special branch necessary for variable")
            continue
        # Exact leading square, and the entire first column by ODE recurrence.
        h = min(8, d)
        gens = [generator(i + 1, h) for i in range(n)]
        mat = eval_matrix(f, gens)
        support = {w: coeff(f, w) for w in words(n, m) if coeff(f, w)}
        for j in range(h):
            column = plus(*(times((z,), integral(w, h, j)) for w, z in support.items()))
            check(column == trim(row[j] for row in mat), "matrix multiplication order")
        full = plus(*(times((z,), integral(w, d)) for w, z in support.items()))
        check(order(full) == v and full[v] == a and mat[v][0] == a, "exact witness")
        if f in (comm, linear):
            check(not any(any(row[:v]) for row in mat[:v]), "short truncation control")
            check(any(any(row[:v+1]) for row in mat[:v+1]), "minimal working square")
    check(ranks[4:6] == [2, 4], "cancellation ranks")
    check((integral((1, 2), 4)[3], integral((2, 1), 4)[3]) == (Q(-5, 24), Q(-1, 6)),
          "oriented cubic coefficients")
    check((size(linear), size(comm)) == (5, 9), "actual expression sizes")
    for pole in (1, 2):
        shared = [generator(pole, 8)] * 2
        check(not any(map(any, eval_matrix(comm, shared))), "coincident pole commutator")
        check(not any(map(any, eval_matrix(("+", x, ("*", Q(-1), y)), shared))),
              "coincident pole difference")
        check(eval_matrix(("*", y, x), shared) == eval_matrix(("*", x, y), shared),
              "collapsed products")
    # The top degree in the order bound is sharp for rank two. Use the
    # simple-pole partial fractions of t^(n-1) / product(t+i).
    for n in range(1, 13):
        terms = [(Q((-i)**(n-1), prod(j-i for j in range(1, n+1) if j != i)), i)
                 for i in range(1, n+1)]
        interpolant = plus(*(times((a,), *((j, 1) for _, j in terms if i != j))
                             for a, i in terms))
        check(interpolant == (0,)*(n-1)+(1,), "partial fractions as polynomials")
        f = ("*", *terms[0])
        for a, i in terms[1:]:
            f = ("+", f, ("*", a, i))
        check(wronskian(n, f, 1, n) == 2, "sharp linear family")
        series = plus(*(times((a,), integral((i,), n+1)) for a, i in terms))
        check(series == (0,) * n + (Q(1, n * factorial(n)),), "sharp coefficient")
    # Both polynomial slack identities, including s=1 and n=1.
    for n, s in product(range(1, 15), range(1, 26)):
        for r in range(1, s + 2):
            slack = n*s*s - ((n-1)*comb(r, 2) + r-1)
            check(2*slack == (n+1)*s*(s-1) + (s+1-r)*((n-1)*(s+r)+2)
                  and slack >= 0, "dimension slack")
    print("FormulaHitting PASS | X-2Y: -1/4 at 2 | XY-YX: -1/24 at 3 | "
          "rank-2 equality n=1..12 | pole, branch and truncation controls")


# ProjectionVolume.lean:12–43. Cofactors of an actual product facet
# parametrization encode its projected Jacobian as a linear form in u.
def oriented_facet(vertices, omitted):
    points = [v for j, v in enumerate(vertices) if j != omitted]
    return [tuple(x-y for x, y in zip(w, points[0])) for w in points[1:]]


def facet_normals(d):
    n = d * 2
    blocks = [((0,) * n,) + eye(n)[j:j+d] for j in (0, d)]
    normals = []
    for block, missing in product(range(2), range(d+1)):
        facet = oriented_facet(blocks[block], missing)
        edges = facet + list(blocks[1-block][1:])
        cof = tuple((-1)**j * det([v[:j]+v[j+1:] for v in edges]) for j in range(n))
        vertex = blocks[block][missing]
        if dot(cof, vertex) > dot(cof, blocks[block][int(missing == 0)]):
            cof = tuple(-x for x in cof)
        check(all(dot(cof, e) == 0 for e in edges), "facet tangent")
        check(dot(cof, cof) == det(multiply(edges, tuple(zip(*edges)))),
              "Gram determinant")
        expected = tuple(int(i//d == block) * (1 if missing == 0 else -int(i%d+1 == missing))
                         for i in range(n))
        check(cof == expected, "outward area covector")
        normals.append(cof)
    check(tuple(map(sum, zip(*normals))) == (0,) * n, "balanced normals")
    for p, q in combinations(normals, 2):
        check(dot(p, q)**2 < dot(p, p)*dot(q, q), "facet intersection codimension")
    return normals


def projection(d):
    n = 2*d
    normals = facet_normals(d)
    # The product support is a sum of segment supports. Compute all minors
    # including those with a deficient block, without using the claimed ratio.
    shape = [tuple(-x for x in v) for v in normals]
    minors = [abs(det(rows)) for rows in combinations(shape, n)]
    check(set(minors) == {0, 1} and sum(minors) == (d+1)**2,
          "volume by product zonotope minors")
    check(len(minors) - sum(minors) == d*(d+1), "singular subfamilies")
    # Reflecting the generators preserves the body (their sum is zero).
    # One cube cell plus d cells swept out at a positive maximum.
    for j in range(d):
        sweep = [(1,)*d] + [v for i, v in enumerate(eye(d)) if i != j]
        check(abs(det(sweep)) == 1, "sweep cell volume")
    # Points in a half-integer grid, up to permutation and repetition. Only
    # extremal coordinates affect the shift or the box and difference tests.
    for x, y in product(range(-3, 4), repeat=2):
        p = (Q(x, 2), Q(y, 2)) + (Q(x, 2),) * (d-2)
        inside = (min(p) >= -1 and max(p) <= 1 and max(p)-min(p) <= 1)
        t = max(0, max(p))
        recovered = t <= 1 and all(-1 <= w-t <= 0 for w in p)
        cube = min(p) >= -1 and max(p) <= 0
        hits = [z for z in p if 0 <= z <= 1 and z-1 <= min(p) and max(p) <= z]
        check(inside == recovered == (cube or bool(hits)), "cell cover and inverse")
        check(not (cube and hits) or t == 0, "overlap with the cube")
        check(all(z == t for z in hits), "overlap only at tied maxima")
    weight = Q(1, factorial(d-1) * factorial(d))
    base_volume = Q(1, factorial(d)**2)
    projected = sum(minors) * weight**n
    center = Q(1, 2*d)
    radius = Q(1, 4*d)
    check(0 < center-radius and d*(center+radius) < 1, "open product box")
    # +/- axes and ordered differences generate every signed chamber
    # of each block. Also test ties and non-unit mixed directions.
    tests = [(0,)*n, (1,)*n, (-1,)*n, tuple(range(-d, d))]
    for e in eye(n):
        tests.extend([e, tuple(-x for x in e)])
        tests.extend(tuple(x-y for x, y in zip(e, v)) for v in eye(n))
    for u in tests:
        exit_sum = sum(max(0, dot(u, z)) for z in normals)
        segment = sum(max(0, dot(u, z)) for z in shape)
        both = sum(abs(x) for x in u) + abs(sum(u[:d])) + abs(sum(u[d:]))
        check(exit_sum == segment and 2*exit_sum == both, "brightness and support")
        check(sum(abs(dot(u, z)) for z in normals) == both, "opposite directions")
        for w in (u[:d], u[d:]):
            t = int(sum(w) > 0)
            maximizer = tuple(t-int(a < 0) for a in w)
            check(dot(maximizer, w) == sum(max(0, -a) for a in w) + max(0, sum(w)),
                  "support attained with common shift")
    check(sum(max(0, dot((1,)*n, z)) for z in normals if sum(z) < 0) == 0 < n,
          "missing oblique facets")
    comparison = Q((n+1)*n**n, factorial(n))
    normalized = projected / base_volume**(n-1)
    check(normalized == Q((d+1)*d**d, factorial(d))**2, "block powers")
    ratio = normalized / comparison
    without_cube = d**2 * weight**n
    check(without_cube < comparison * base_volume**(n-1), "missing cube per block")
    num, den = (d+1)**2 * comb(n, d), (n+1) * 2**n
    check(ratio == Q(num, den), "factorial cancellation")
    check((projected > comparison * base_volume**(n-1)) == (num > den),
          "uncancelled strict inequality")
    return num, den


def projection_checks():
    check((comb(20, 10), 2**20, 22355476-22020096) == (184756, 1048576, 335380),
          "target arithmetic")
    check(projection(10) == (22355476, 22020096) and 22355476 > 22020096,
          "product target")
    check(projection(9) == (4862000, 4980736) and 4862000 < 4980736,
          "neighboring dimension control")
    print("ProjectionVolume PASS | d=10: 22355476/22020096 > 1 | "
          "d=9: 4862000/4980736 < 1 | 121 of 231 maximal minors nonzero")


# EuclideanRamseySpherical.lean:9–22. Carry the row operation matrix
# through elimination, so the dependence is recovered from the points.
def obstruction(points):
    if not points:
        return None
    n = len(points)
    rows = [(1, *p, dot(p, p), *e) for p, e in zip(points, eye(n))]
    basis, _, _ = eliminate(rows)
    k = len(points[0]) + 1
    return next((w[-n:] for w in basis if not any(w[:k]) and w[k]), None)


def distances(points):
    def sq(a, b):
        delta = tuple(x-y for x, y in zip(a, b, strict=True))
        return dot(delta, delta)
    return tuple(tuple(sq(p, q) for p in points) for q in points)


def bins(p, weights, m, divisor=2):
    res = []
    color = 0
    for w in weights:
        z = Q(w * dot(p, p), divisor)
        whole = z // 1
        digit = (m * (z-whole)) // 1
        check(0 <= digit < m, "half-open digit")
        color = m * color + digit
        res.append(digit)
    check(0 <= color < m**len(weights), "color range")
    for digit in reversed(res):
        color, tail = divmod(color, m)
        check(tail == digit, "color encoding")
    return tuple(res)


def check_copy(points, copy, lam):
    n = len(points)
    m = 2*n+1
    dist = distances(copy)
    check(dist == distances(points), "congruence")
    check(sum(lam) == 0 and rowmul(lam, dist) == (1,)*n, "affine stress")
    norm = [dot(v, v) for v in copy]
    y = rowmul(lam, copy)
    check(dot(rowmul(lam, dist), lam) == -2*dot(y, y) == 0, "distance energy")
    check(not any(y) and dot(lam, norm) == 1, "norm transfer")
    for j, p in enumerate(copy):
        check(dot(lam, norm) - 2*dot(p, y) == dot(lam, dist[j]), "fixed anchor")
    colors = [bins(p, lam, m) for p in copy]
    check(len(set(colors)) > 1, "monochromatic copy")
    # Compute the actual integer and fractional parts at every anchor.
    for j in range(n):
        integer = error = 0
        for i in range(n):
            u, v = Q(lam[i]*norm[i], 2), Q(lam[i]*norm[j], 2)
            integer += u//1 - v//1
            diff = u%1 - v%1
            error += diff
            if colors[i][i] == colors[j][i]:
                check(-1 < m*diff < 1, "same bin estimate")
        check(integer + error == Q(1, 2) and abs(error) >= Q(1, 2) > Q(n, m),
              "half-integer obstruction")
    check(len({bins(p, lam, 1) for p in copy}) == 1, "coarse control")


def ramsey_checks():
    a = ((0,), (1,), (2,))
    lam = obstruction(a)
    check(lam == (Q(1, 2), -1, Q(1, 2)), "normalized second difference")
    check_copy(a, a, lam)
    moved = tuple((2+Q(3*i, 5), -3+Q(4*i, 5)) for i in range(3))
    check_copy(a, moved, lam)
    for shift in product(range(-3, 4), repeat=2):
        for step in ((Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5)), (Q(5, 13), Q(-12, 13))):
            rotated = tuple(tuple(x+i*y for x, y in zip(shift, step)) for i in range(3))
            check_copy(a, rotated, lam)
    wrong = ((Q(1, 2),), (Q(3, 2),), (Q(5, 2),))
    check_copy(a, wrong, lam)
    check(len({bins(p, lam, 7, 1) for p in wrong}) == 1, "missing half factor")
    check(len({dot(p, p) % 1 for p in a}) == 1, "raw norm control")
    count = 0
    for u, v, den in ((1, 0, 1), (3, 4, 5), (5, 12, 13)):
        for x, y, sign in product(range(-5, 6), range(-5, 6), (-1, 1)):
            b = tuple((Q(x, 3)+Q(i*u, den), Q(y, 7)+sign*Q(i*v, den)) for i in range(3))
            check_copy(a, b, lam)
            count += 1
    # A nonspherical planar example placed in three dimensions.
    quad = ((0, 0), (1, 0), (0, 1), (2, 2))
    embed = tuple((Q(3*x, 5)+2, y-7, Q(4*x, 5)) for x, y in quad)
    check_copy(quad, embed, obstruction(quad))
    for good in ((), ((),), ((0,), (2,)), ((1, 0), (0, 1), (0, -1), (-1, 0))):
        check(obstruction(good) is None, "spherical control")
    print(f"EuclideanRamseySpherical PASS | rotated example and {count} grid triples "
          "| planar lift | spherical, coarse, raw and unscaled controls")


if __name__ == "__main__":
    sources()
    formula_checks()
    projection_checks()
    ramsey_checks()
