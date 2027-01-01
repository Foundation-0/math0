"""Exact finite tests for graded rings, positive adjoints and allowed images."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import re


counts = {}


def check(group, condition, detail=None):
    if not condition:
        raise ArithmeticError((group, detail))
    counts[group] = counts.get(group, 0) + 1


def tr(a):
    return tuple(zip(*a, strict=True))


def mat(*rows):
    return tuple(tuple(Q(x) for x in row) for row in rows)


def diag(values):
    v = tuple(values)
    return mat(*([x if i == j else 0 for i in range(len(v))] for j, x in enumerate(v)))


def eye(d):
    return diag([1] * d)


def scale(k, a):
    return tuple(tuple(k * x for x in row) for row in a)


def add(a, b, k=1):
    return tuple(tuple(x + k * y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def dot(x, y):
    return sum((u * v for u, v in zip(x, y, strict=True)), Q(0))


def mul(a, *args):
    for b in args:
        cols = tr(b)
        a = tuple(tuple(dot(u, v) for v in cols) for u in a)
    return a


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def power(a, k):
    b = eye(len(a))
    for _ in range(k):
        b = mul(b, a)
    return b


def trace(a):
    return sum((row[i] for i, row in enumerate(a)), Q(0))


def flat(a):
    return tuple(x for row in a for x in row)


def block(a, rows, cols):
    return tuple(tuple(a[i][j] for j in cols) for i in rows)


def reduce_rows(a):
    m = [list(map(Q, row)) for row in a]
    piv = []
    for j in range(len(a[0]) if a else 0):
        k = len(piv)
        pos = next((i for i in range(k, len(m)) if m[i][j]), None)
        if pos is None:
            continue
        m[k], m[pos] = m[pos], m[k]
        m[k] = [x / m[k][j] for x in m[k]]
        for i, row in enumerate(m):
            if i != k and row[j]:
                m[i] = [x - row[j] * y for x, y in zip(row, m[k], strict=True)]
        piv.append(j)
    return tuple(tuple(row) for row in m), tuple(piv)


def rank(a):
    return len(reduce_rows(a)[1])


def kernel(a):
    """Return a list of basis vectors, including for a zero map."""
    m, piv = reduce_rows(a)
    vectors = []
    for j, unit in enumerate(eye(len(a[0]))):
        if j not in piv:
            v = list(unit)
            for i, k in enumerate(piv):
                v[k] = -m[i][j]
            vectors.append(tuple(v))
    return vectors


def inverse(a):
    d = len(a)
    m, piv = reduce_rows(tuple(u + v for u, v in zip(a, eye(d), strict=True)))
    if piv != tuple(range(d)):
        raise ArithmeticError("singular")
    return tuple(row[d:] for row in m)


def positive(g):
    """Symmetric elimination by congruence."""
    if tr(g) != g:
        return False
    while g:
        c = g[0][0]
        if c <= 0:
            return False
        g = tuple(tuple(x - row[0] * y / c for x, y in zip(row[1:], g[0][1:], strict=True))
                  for row in g[1:])
    return True


def adj(a, g):
    return mul(inverse(g), tr(a), g)


def gram(vectors, g):
    return mul(vectors, g, tr(vectors))


def remains(a, chosen):
    return all(not a[i][j] for i in range(len(a)) if i not in chosen for j in chosen)


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def squarefree(coeff):
    a = list(coeff)
    b = [j * coeff[j] for j in range(1, len(coeff))]
    while b:
        while len(a) >= len(b):
            c = a[-1] / b[-1]
            for j in range(1, len(b) + 1):
                a[-j] -= c * b[-j]
            trim(a)
        a, b = b, a
    return len(a) == 1


def generated(a):
    powers = [eye(len(a))]
    for _ in range(len(a)):
        powers.append(mul(powers[-1], a))
        rel = kernel(tr(tuple(map(flat, powers))))
        if rel:
            return powers[:-1], tuple(c / rel[0][-1] for c in rel[0])
    raise ArithmeticError("missing polynomial relation")


def trace_matrix(basis):
    return tuple(tuple(dot(flat(x), flat(tr(y))) for y in basis) for x in basis)


def semisimple(a, expected=None):
    basis, coeff = generated(a)
    if expected is not None:
        check("minimal polynomial", coeff == expected, (coeff, expected))
    value = squarefree(coeff)
    check("cyclic trace", value == (rank(trace_matrix(basis)) == len(basis)), coeff)
    return value


def table(d, entries):
    """entries[i,j]=(k,c) means b_i b_j=c b_k, with b_0 the unit."""
    basis = eye(d)
    out = [[(Q(0),) * d for _ in basis] for _ in basis]
    for i, v in enumerate(basis):
        out[0][i] = out[i][0] = v
    for (i, j), (k, c) in entries.items():
        out[i][j] = out[j][i] = tuple(c * x for x in basis[k])
    return tuple(tr(row) for row in out)


def multiply(ring, x, y):
    return tuple(sum((x[i] * dot(ring[i][k], y) for i in range(len(ring)) if x[i]), Q(0))
                 for k in range(len(ring)))


def ring_map(ring, a):
    cols = tr(a)
    return cols[0] == eye(len(a))[0] and all(
        mv(a, tr(ring[i])[j]) == multiply(ring, x, y)
        for i, x in enumerate(cols) for j, y in enumerate(cols))


def strings(degrees, ring, h, expected, definite=True):
    """Construct the primitive bases, reversal, lowering and adjoint metric."""
    d, n = len(ring), degrees[-1]
    ids = range(d)
    unit = eye(d)
    layers = [tuple(i for i in ids if degrees[i] == r) for r in range(n + 1)]
    b = tuple(x[-1] for x in ring)
    check("duality", b == tr(b) and rank(b) == d)
    for i, j in product(ids, repeat=2):
        v = tr(ring[i])[j]
        check("ring", v == tr(ring[j])[i] and
              all(not c or degrees[k] == degrees[i] + degrees[j] for k, c in enumerate(v)))
        check("ring", mul(ring[i], ring[j]) == tr(tuple(multiply(ring, v, z) for z in unit)))
    l = tr(tuple(multiply(ring, h, v) for v in unit))
    check("duality", mul(tr(l), b) == mul(b, l))
    basis, down, rev, qs = [], [], [], []
    for r in range(n // 2 + 1):
        m = n - 2 * r
        idx = layers[r]
        a = power(l, m)
        check("HL", rank(block(a, layers[n-r], idx)) == len(idx) == len(layers[n-r]))
        prim = kernel(block(mul(l, a), ids, idx))
        vectors = [tuple(z[idx.index(i)] if i in idx else Q(0) for i in ids) for z in prim]
        q = scale((-1)**r, gram(vectors, mul(b, a))) if vectors else ()
        qs.append(q)
        check("primitive dimensions", len(prim) == len(idx) - (len(layers[r-1]) if r else 0))
        for v in vectors:
            chain = [mv(power(l, j), v) for j in range(m + 1)]
            check("primitive kernel", not any(mv(l, chain[-1])) and any(chain[-1]))
            w = 1
            for j, u in enumerate(chain):
                factor = j * (m - j + 1)
                if j:
                    w *= factor
                basis.append(u)
                down.append(tuple(factor * x for x in chain[max(0, j-1)]))
                rev.append(tuple((-1)**r * w * x for x in chain[m-j]))
    check("primitive forms", tuple(qs) == expected, qs)
    check("HR", all(positive(q) for q in qs) == definite)
    check("decomposition", len(basis) == rank(basis) == d)
    to_basis = inverse(tr(basis))
    low = mul(tr(down), to_basis)
    star = mul(tr(rev), to_basis)
    g = mul(b, star)
    check("HR", positive(g) == definite)
    check("lowering", low == adj(l, g))
    check("lowering", add(mul(low, l), mul(l, low), -1) == diag(n-2*r for r in degrees))
    check("lowering", low == mul(inverse(star), adj(l, b), star))
    frob = diag(3**r for r in degrees)
    check("Frobenius", ring_map(ring, frob) and mul(frob, l) == scale(3, mul(l, frob)))
    for r, idx in enumerate(layers):
        p = diag(int(i in idx) for i in ids)
        check("projectors", mul(p, p) == p == adj(p, g))
        check("Frobenius", mul(adj(frob, g), frob, p) == scale(3**(2*r), p))
    return b, l, low, g


def cycle_test(ring, degrees, data, chosen, radical, gap):
    b, l, low, _ = data
    n = degrees[-1]
    check("cycles", 0 in chosen and remains(l, chosen) and all(remains(ring[i], chosen) for i in chosen))
    null = kernel(block(b, chosen, chosen))
    check("cycles", null == [eye(len(chosen))[chosen.index(i)] for i in radical])
    fixed = sum(len(kernel(add(diag(3**r for r in degrees), scale(3**s, eye(len(b))), -1)))
                for s in range(n + 1))
    check("fixed gap", fixed == len(b) and fixed - len(chosen) == gap)
    dims = [sum(degrees[i] == r for i in chosen) for r in range(n+1)]
    internal = all(rank(block(power(l, n-2*r), [i for i in chosen if degrees[i] == n-r],
                              [i for i in chosen if degrees[i] == r])) == dims[r] == dims[n-r]
                   for r in range(n//2 + 1))
    check("cycle criterion", (not null) == (dims == dims[::-1]) == internal == remains(low, chosen))


def surfaces():
    r4 = table(4, {(1, 1): (3, 1), (2, 2): (3, -1)})
    deg = (0, 1, 1, 2)
    data = strings(deg, r4, eye(4)[1], (eye(1), eye(1)))
    cycle_test(r4, deg, data, (0, 1, 3), (), 1)
    cycle_test(r4, deg, data, tuple(range(4)), (), 0)
    s = diag((1, 1, -1, 1))
    check("tensor rule", ring_map(r4, s) and mul(s, s) == eye(4))
    check("tensor rule", kernel(add(s, eye(4), -1)) == [eye(4)[i] for i in (0, 1, 3)])
    check("tensor rule", all(mul(s, a) == mul(a, s) for a in data))
    deg = (0, 1, 1, 1, 2)
    common = {(1, 1): (4, 1)}
    r5 = table(5, {**common, (2, 2): (4, -1), (3, 3): (4, -2)})
    hyp = table(5, {**common, (2, 3): (4, -1)})
    pos = diag((1, 2))
    split = mat((0, 1), (1, 0))
    _, l, _, g = strings(deg, r5, eye(5)[1], (eye(1), pos))
    _, _, _, g0 = strings(deg, hyp, eye(5)[1], (eye(1), split), False)
    check("matched forms", block(g, (2, 3), (2, 3)) == pos and
          block(g0, (2, 3), (2, 3)) == split)
    return r5, l, pos, split


def threefold():
    ring = table(6, {(1, 1): (3, 1), (1, 2): (4, 1), (2, 2): (3, -1),
                     (1, 3): (5, 1), (2, 4): (5, -1)})
    deg = (0, 1, 1, 2, 2, 3)
    data = strings(deg, ring, eye(6)[1], (eye(1), eye(1)))
    cycle_test(ring, deg, data, (0, 1, 3, 4, 5), (4,), 1)
    cycle_test(ring, deg, data, tuple(range(6)), (), 0)
    b, _, low, _ = data
    check("missing test", b[2][4] == -1 and mv(low, eye(6)[4]) == eye(6)[2])
    weights = (0, 0, -1, 0, 1, 0)
    for i, j in product(range(6), repeat=2):
        check("tensor rule", not b[i][j] or weights[i] + weights[j] == 0)
        check("tensor rule", all(not c or weights[k] >= weights[i]+weights[j]
                                 for k, c in enumerate(tr(ring[i])[j])))


def product_ring():
    # A non-coordinate primitive kernel in every positive start, up to degree two.
    mons = sorted(product(range(3), repeat=2), key=lambda p: (sum(p), p))
    entries = {}
    for i, (a, b) in enumerate(mons[1:], 1):
        for j, (c, d) in enumerate(mons[i:], i):
            if (a+c, b+d) in mons:
                entries[i, j] = (mons.index((a+c, b+d)), 1)
    ring = table(9, entries)
    degrees = tuple(map(sum, mons))
    strings(degrees, ring, (0, 1, 1, 0, 0, 0, 0, 0, 0),
            (diag((6,)), diag((2,)), diag((3,))))

    # Keep the algebra and replace x+y by x. The two lower Lefschetz maps fail.
    x = ring[mons.index((1, 0))]
    ranks = tuple(rank(block(power(x, 4-2*r), [j for j, d in enumerate(degrees) if d == 4-r],
                             [j for j, d in enumerate(degrees) if d == r])) for r in range(3))
    check("HL control", ranks == (0, 1, 3))


def split_maps():
    # Invert a=f^dagger f on the nonzero primary part using its polynomial.
    source, target = diag((1, 2)), diag((3, 2, 1))
    for ix, f in enumerate((mat((0, 0), (0, 0), (0, 0)),
                            mat((1, 2), (2, 4), (-1, -2)),
                            mat((1, 2), (0, 1), (1, 1)))):
        dual = mul(inverse(source), tr(f), target)
        a = mul(dual, f)
        _, coeff = generated(a)
        check("splitting", squarefree(coeff) and rank(a) == rank(f) == ix)
        # m=t^e h, h(0) nonzero. On h, -(h(t)-h(0))/(t h(0)) inverts t.
        h = coeff if coeff[0] else coeff[1:]
        p = scale(0, eye(2))
        for j, value in enumerate(h[1:]):
            p = add(p, power(a, j), -value / h[0])
        if not coeff[0]:
            # Multiply by a*p to impose the zero value on the zero summand.
            p = mul(p, a, p)
        g = mul(p, dual)
        check("splitting", mul(f, g, f) == f and mul(g, f, g) == g)
        for u, metric in ((mul(f, g), target), (mul(g, f), source)):
            check("splitting", u == mul(u, u) == adj(u, metric) and rank(u) == ix)


def commutant_dim(*actions):
    d = len(actions[0])
    units = [mat(*(v[i:i+d] for i in range(0, d*d, d))) for v in eye(d*d)]
    return d*d - rank(tuple(tuple(c for a in actions for c in flat(add(mul(x, a), mul(a, x), -1)))
                            for x in units))


def tensor(a, b):
    return tuple(tuple(x*y for x in row for y in line) for row in a for line in b)


def extend(p):
    return mat((1, 0, 0, 0, 0), (0, 3, 0, 0, 0),
               (0, 0, *p[0], 0), (0, 0, *p[1], 0), (0, 0, 0, 0, 9))


def operators():
    ring, l, g, split = surfaces()
    i = eye(2)
    e = mat((0, 1), (0, 0))
    good = mat((1, -4), (2, 1))
    sa = mat((0, 2), (1, 0))
    scalar, bad = scale(3, i), scale(3, add(i, e))
    check("self-adjoint", adj(sa, g) == sa and semisimple(sa, (-2, 0, 1)))
    check("similitude", mul(tr(good), g, good) == scale(9, g) and semisimple(good, (9, -2, 1)))
    check("scalar", semisimple(scalar, (-3, 1)))
    check("Jordan", not semisimple(bad, (9, -6, 1)))
    check("Jordan", mul(adj(bad, g), bad) != mul(bad, adj(bad, g)))
    for p, valid in ((good, True), (scalar, True), (bad, False)):
        a = extend(p)
        check("linear covariance", mul(a, l) == scale(3, mul(l, a)))
        check("multiplicative", ring_map(ring, a) == valid)
        check("similitude", (mul(tr(p), g, p) == scale(9, g)) == valid)
        check("full action", semisimple(a) == valid)
    check("indefinite", adj(e, split) == e and not any(flat(mul(e, e))) and
          not semisimple(e, (0, 0, 1)) and trace(mul(e, adj(e, split))) == 0)
    small = (i, e)
    dual = adj(e, g)
    check("trace defect", dual == scale(Q(1, 2), tr(e)) and
          trace_matrix(small) == diag((2, 0)) and kernel(trace_matrix(small)) == [i[1]])
    check("closure", rank(tuple(map(flat, (i, e, dual)))) == 3)
    full = (i, e, dual, mul(e, dual))
    check("closure", rank(tuple(map(flat, full))) == rank(trace_matrix(full)) == 4)
    check("positive trace", positive(tuple(tuple(trace(mul(x, adj(y, g))) for y in full) for x in full)))
    for x, y in product(full, repeat=2):
        check("adjoint law", adj(mul(x, y), g) == mul(adj(y, g), adj(x, g)))
    check("fullness", rank(trace_matrix((i,))) == 1 and commutant_dim(scalar) == 4
          and commutant_dim(bad) == 2 and commutant_dim(bad, adj(bad, g)) == 1)
    proj = diag((1, 0))
    check("fullness", mul(proj, proj) == proj and mul(scalar, proj) == mul(proj, scalar)
          and rank((flat(i), flat(proj))) == 2)

    # Congruence changes the metric and similarity changes operators.
    s = mat((1, Q(1, 2)), (0, 1))
    gs = mul(tr(s), g, s)
    si = inverse(s)
    check("basis change", positive(gs) and gs != g)
    normal_count = defective = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        x = mat((a, b), (c, d))
        y = adj(x, g)
        z = mul(si, x, s)
        check("adjoint law", adj(y, g) == x and adj(z, gs) == mul(si, y, s))
        norm = trace(mul(x, y))
        check("Rosati", norm == a*a + Q(b*b, 2) + 2*c*c + d*d and
              (norm > 0) == any((a, b, c, d)))
        check("basis change", trace(mul(z, adj(z, gs))) == norm)
        ss = semisimple(x)
        check("discriminant", ss == ((a-d)**2 + 4*b*c != 0 or (a == d and b == c == 0)))
        if mul(x, y) == mul(y, x):
            normal_count += 1
            check("normal", ss)
        defective += int(not ss)
    check("controls exercised", normal_count > 0 and defective > 0)
    print(f"plane operators=625 normal={normal_count} defective={defective} trace ranks=1,4")


def manuscripts():
    e, i = mat((0, 1), (0, 0)), eye(2)
    m = tensor(e, i)
    d = diag((3, 1))
    check("monodromy", rank(m) == 2 and not any(flat(mul(m, m))))
    fixed = kernel(m)
    check("monodromy", fixed == list(eye(4)[:2]))
    for jordan in (0, 1):
        u = add(i, e, jordan)
        r = tensor(d, u)
        check("V", mul(r, m, inverse(r)) == scale(3, m))
        check("V", semisimple(r) == (jordan == 0) and rank(add(u, i, -1)) == jordan)
        for a in range(1, 10):
            check("V", power(u, a) == add(i, e, a*jordan) and
                  trace(power(r, a)) == 2*(3**a+1))
        geo = inverse(r)
        restriction = mul(fixed, geo, tr(fixed))
        check("XII", mul(geo, tr(fixed)) == mul(tr(fixed), restriction))
        check("XII", restriction == scale(Q(1, 3), inverse(u)))
        det = restriction[0][0]*restriction[1][1] - restriction[0][1]*restriction[1][0]
        check("XII", (1, -trace(restriction), det) == (1, Q(-2, 3), Q(1, 9)))
        check("XXIX", commutant_dim(u) == 4-2*jordan)
    for ix, b in enumerate((mat((1, 0), (1, 0)), i)):
        check("XIII", all(rank((row,)) == 1 for row in b))
        check("XIII", (len(kernel(b)), len(kernel(tr(b)))) == (1-ix, 1-ix))
        check("XIII", rank(block(b, (0, 1), (1,))) == ix)
    print("V power traces agree | XII denominator=(1-t/3)^2 | XIII ranks=1,2 | XXIX dims=4,2")


def excerpts():
    root = Path(__file__).resolve().parent
    text = (root / "GROTHENDIECK_HODGE_MOTIVES_RAZOR.md").read_bytes()
    pattern = rb"^`(refs/[^`\n]+):(\d+)(?:-(\d+))?`\n```\n(.*?)^```$"
    hits = re.findall(pattern, text, flags=re.M | re.S)
    check("excerpt count", len(hits) == 17)
    if not (root / "refs").is_dir():
        return
    for path, start, end, quote in hits:
        source = (root / path.decode()).read_bytes().splitlines(keepends=True)
        check("verbatim", quote == b"".join(source[int(start)-1:int(end or start)]), (path, start))


def main():
    excerpts()
    threefold()
    product_ring()
    split_maps()
    operators()
    manuscripts()
    print("ambient ranks=4,5,6,9 | minimal fixed gap=1 at 4 | numerical defect=1 at 6")
    print(f"PASS checks={sum(counts.values())} excerpts={counts.get('verbatim', 0)} failures=0")
    print("NO_FORCED_LINK to global algebraicity or higher globular surjectivity")


if __name__ == "__main__":
    main()
