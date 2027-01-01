"""Replay exact source, algebra, geometry and coloring certificates using the standard library.

The proofs over arbitrary fields and real spaces are in COMPARATOR_WAVE3_FULL_SOLVES.md.
All finite arithmetic here uses integers and fractions.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from json import loads
from math import comb, factorial, prod
from pathlib import Path


ROOT = Path(__file__).resolve().parent
REF = ROOT / "refs" / "ComparatorChallenges"
TARGETS = {
    "FormulaHitting": (57, 62, "23f279f5ed50b1a8a86df490c0157866e120a279b552489f1ae180e7dd3f01bd"),
    "ProjectionVolume": (45, 55, "877aba27508a77a7654082a4f12a5ba15159b0ddfd69d3c9e8cfdd58d3bf5e40"),
    "EuclideanRamseySpherical": (19, 22, "399d877ea645bc6eff835c592f970fa6432238f729f9131559a335c2a6fa41e2"),
}


def check(condition, label):
    if not condition:
        raise ValueError(label)


def sources():
    scan = (ROOT / "COMPARATOR_WAVE3_SCAN.tsv").read_bytes()
    check(sha256(scan).hexdigest() == "7a758c6524d85e4083b1064d0d2a82b0cde7693261ca2b639b82f8d94030e6d5",
          "index integrity")
    entries = scan.decode().splitlines()[1:]
    grouped = {}
    for entry in entries:
        module, start, stop, name, digest = entry.split("\t")
        grouped.setdefault(module, []).append((int(start), int(stop), name, digest))
    check((len(grouped), len(entries)) == (497, 679), "scan coverage")
    doc = (ROOT / "COMPARATOR_WAVE3_FULL_SOLVES.md").read_bytes()
    check(set(TARGETS) <= grouped.keys(), "indexed targets")
    if REF.exists():
        for module, rows in grouped.items():
            src = (REF / (module + ".lean")).read_bytes()
            names = loads((REF / (module + ".json")).read_bytes())["theorem_names"]
            check([row[2] for row in rows] == names, module + " names")
            lines = src.splitlines(keepends=True)
            for start, stop, name, digest in rows:
                block = b"".join(lines[start - 1:stop])
                check(1 <= start <= stop <= len(lines) and sha256(block).hexdigest() == digest,
                      name + " declaration")
                check(name.split(".")[-1].encode() in block and b"sorry" in block, name)
                if module in TARGETS:
                    check((start, stop, sha256(src).hexdigest()) == TARGETS[module], name + " definitions")
                    citation = f"refs/ComparatorChallenges/{module}.lean:{start}–{stop}".encode()
                    check(citation in doc and b"```lean\n" + block + b"```" in doc, name + " quotation")
        print("Source PASS | 497 modules, 679 declarations, 3 complete source hashes and quotations")
    else:
        print("Source SKIP | refs/ absent, scan index verified (497 modules, 679 declarations)")


# A polynomial is a tuple in increasing degree order. The zero polynomial is ().
def trim(coeffs):
    c = list(coeffs)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def add(*polys):
    c = [0] * max((len(p) for p in polys), default=0)
    for p in polys:
        for j, a in enumerate(p):
            c[j] += a
    return trim(c)


def scale(k, p):
    return trim(k * a for a in p)


def mul(*polys):
    c = (1,)
    for p in polys:
        if not c or not p:
            return ()
        out = [0] * (len(c) + len(p) - 1)
        for i, a in enumerate(c):
            if a:
                for j, b in enumerate(p):
                    if b:
                        out[i + j] += a * b
        c = trim(out)
    return c


def derivative(p):
    return trim(i * p[i] for i in range(1, len(p)))


def expand_det(rows, polynomial):
    """Laplace expansion on the first row, skipping zero entries of sparse charts."""
    if len(rows) == 1:
        return rows[0][0]
    terms = []
    for j, z in enumerate(rows[0]):
        if not z or (polynomial and not any(z)):
            continue
        submatrix = [row[:j] + row[j+1:] for row in rows[1:]]
        minor = expand_det(submatrix, polynomial)
        sign = 1 if j % 2 == 0 else -1
        terms.append(scale(sign, mul(z, minor)) if polynomial else sign*z*minor)
    return add(*terms) if polynomial else sum(terms)


def poly_det(rows):
    return expand_det(rows, True)


def letter(a, h):
    """Apply a source generator, then test (t+a)y'=h coefficient by coefficient."""
    y = [Q(0)]
    for r in range(1, len(h)):
        y.append(sum(h[q] * Q((-1)**(r-q-1), r * a**(r-q)) for q in range(r)))
        check(a*r*y[r] + (r-1)*y[r-1] == h[r-1], "formal integration")
    return tuple(y)


def unit(d, j):
    return tuple(int(i == j) for i in range(d))


def word_action(word, h):
    for a in reversed(word):
        h = letter(a, h)
    return h


def dot(u, v):
    check(len(u) == len(v), "dot dimensions")
    return sum(x*y for x, y in zip(u, v))


def matmul(a, b):
    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def commutator_certificate():
    # Rows represent residuals of [XY-YX, X, Y, 1] under the two letters.
    zero = (0,) * 4
    mx = (unit(4, 2), unit(4, 3), zero, zero)
    my = ((0, -1, 0, 0), zero, unit(4, 3), zero)
    matrices = {1: mx, 2: my}
    identity = tuple(unit(4, i) for i in range(4))
    depth = 14
    first_rows = {}
    series = [()] * 4
    for length in range(4):
        for word in product((1, 2), repeat=length):
            m = identity
            for a in word:
                m = matmul(m, matrices[a])
            check(m[0][3] == {(1, 2): 1, (2, 1): -1}.get(word, 0), "word orientation")
            if length == 3:
                check(m == (zero,)*4, "finite word support")
            first_rows[word] = m[0]
            iw = word_action(word, unit(depth, 0))
            series = [add(g, scale(x, iw)) for g, x in zip(series, m[0])]
    basis = [first_rows[w] for w in ((), (1,), (2,), (1, 2))]
    check(poly_det([[(x,) for x in row] for row in basis]) == (1,), "full residual span")
    check(series[3][:4] == (0, 0, 0, Q(-1, 24)), "commutator leading coefficient")

    # Compute V over Z[t]. Its determinant is compared with the Wronskian over Q[[t]].
    p = mul((1, 1), (2, 1))
    u = [[add(scale(mx[i][k], (2, 1)), scale(my[i][k], (1, 1)))
          for k in range(4)] for i in range(4)]
    rows = [[(1,), (), (), ()]]
    for j in range(3):
        v = rows[-1]
        rows.append([add(mul(p, derivative(v[k])), scale(-j, mul(derivative(p), v[k])),
                         *(mul(v[i], u[i][k]) for i in range(4))) for k in range(4)])
    check(all(len(h) <= j+1 for j, row in enumerate(rows) for h in row), "V degree")
    # Lower-row additions can preserve the determinant. Test each row separately.
    # These closed forms use a=t+1, b=t+2 and P=ab in the chosen residual basis.
    a, b = (1, 1), (2, 1)
    check(rows[1:] == [[(), scale(-1, a), b, ()],
                       [(), mul(a, a), scale(-1, mul(b, b)), ()],
                       [(), scale(-2, mul(a, a, a)), scale(2, mul(b, b, b)), scale(-1, p)]],
          "individual cleared rows")
    determinant = poly_det(rows)
    check(determinant and len(determinant) <= 7, "polynomial determinant")
    # Reversing all four columns has positive sign and puts the target first.
    w = [series[::-1]]
    for _ in range(3):
        w.append([derivative(h) for h in w[-1]])
    x, y = trim(letter(1, unit(depth, 0))), trim(letter(2, unit(depth, 0)))
    # For V=(a,b,c,d), its product with Y has coordinates
    # (a, b-a*I_Y, c+a*I_X, d+b*I_X+c*I_Y+a*H).
    for j, (a0, b0, c0, d0) in enumerate(rows):
        vy = [a0, add(b0, scale(-1, mul(a0, y))), add(c0, mul(a0, x)),
              add(d0, mul(b0, x), mul(c0, y), mul(a0, series[3]))]
        for k, entry in enumerate(vy):
            cleared = mul(w[j][3-k], *(p,)*j)
            check(trim(entry[:depth-j]) == trim(cleared[:depth-j]), "individual derivative identity")
    # Y is upper unitriangular here. Differentiating three times costs three terms.
    check(trim(mul(*(p,)*6, poly_det(w))[:depth-3]) == determinant, "Wronskian clearing")
    check(determinant == scale(-1, mul(p, p)), "exact commutator determinant")
    return determinant


def generator_column(n, s, pole, j):
    d = 1 if n == s == 1 else 2*n*s*s
    if d == 1:
        return (1,)
    return letter(pole, unit(d, j))


def hitting():
    # n=s=1 is a separate branch. Strictly lower triangular size one would fail.
    check(generator_column(1, 1, 1, 0) == (1,) and letter(1, (1,)) == (0,), "special generator")
    for a in range(1, 10):
        check(generator_column(9, 1, a, 0)[1] == Q(1, a), "ordinary one-letter formula")
    for n in range(1, 13):
        poles = range(1, n+1)
        weights = [Q((-a)**(n-1), prod(b-a for b in poles if b != a)) for a in poles]
        numer = add(*(scale(k, mul(*((b, 1) for b in poles if b != a)))
                      for a, k in zip(poles, weights)))
        check(numer == (0,)*(n-1) + (1,), "pole interpolation")
        h = add(*(scale(k, letter(a, unit(n+2, 0))) for a, k in zip(poles, weights)))
        check(h[:n+1] == (0,)*n + (Q(1, n*factorial(n)),), "rank two sharpness")
        for s in range(1, 25):
            for r in range(1, s+2):
                slack = n*s*s - ((n-1)*comb(r, 2) + r-1)
                check(2*slack == (n+1)*s*(s-1) + (s+1-r)*((n-1)*(s+r)+2)
                      and slack >= 0 and n*s*s < 2*n*s*s, "truncation inequality")
    for d in (2, 3):
        for j in range(d):
            col = unit(d, j)
            small = (add(letter(1, col), scale(-2, letter(2, col))) if d == 2 else
                     add(word_action((1, 2), col), scale(-1, word_action((2, 1), col))))
            check(not small, "undersized generator should miss")
    col = unit(6, 0)
    check(add(letter(1, col), scale(-2, letter(2, col)))[2] == Q(-1, 4), "linear cancellation")
    for a in (1, 2):
        # With merged poles the commutator image vanishes, but its word coefficients differ.
        images = {1: a, 2: a}
        merged = [word_action(tuple(images[x] for x in w), col) for w in ((1, 2), (2, 1))]
        check(merged[0] == merged[1], "pole collision")
    det = commutator_certificate()
    print(f"FormulaHitting PASS | det V = {det} (low degree first), rank two n=1..12")
    print("  Controls PASS | exceptional leaf, short matrices, pole collision, word order")


def int_det(matrix):
    check(matrix and all(len(row) == len(matrix) for row in matrix), "square chart")
    return expand_det(matrix, False)


def sub(x, y):
    check(len(x) == len(y), "subtraction dimensions")
    return tuple(a-b for a, b in zip(x, y))


def support(w):
    # Enumerate vertices of the parameter cube including both shift endpoints.
    return max(dot(w, z) + shift*sum(w)
               for z in product((-1, 0), repeat=len(w)) for shift in (0, 1))


def cells(d):
    basis = [unit(d, i) for i in range(d)]
    check(int_det(basis) == 1, "cube")
    count = 1
    for i in range(d):
        transform = basis.copy()
        transform[i] = (1,)*d
        check(abs(int_det(transform)) == 1, "cell shear")
        count += 1
    return count


def facets(d):
    n = 2*d
    basis = [unit(n, i) for i in range(n)]
    zero = (0,)*n
    tests = [zero, (1,)*n, (-1,)*n, (1, -1)*d,
             tuple((k*k+2*k) % 13 - 6 for k in range(n))]
    charts = []
    for first in (0, d):
        indices = list(range(first, first+d))
        other = [e for i, e in enumerate(basis) if i not in indices]
        for i in indices:
            tangents = [e for k, e in enumerate(basis) if k != i]
            charts.append((tuple(-x for x in basis[i]), tangents))
        last = basis[indices[-1]]
        columns = [sub(basis[i], last) for i in indices[:-1]] + other
        charts.append((tuple(int(i in indices) for i in range(n)), columns))
    # Every cofactor of each chart, computed on a full basis of directions.
    for normal, columns in charts:
        cofactor = tuple(int_det(columns + [e]) for e in basis)
        check(cofactor in (normal, tuple(-x for x in normal)), "oriented chart minors")
    for u in tests:
        total = sum(abs(int_det(cols+[u])) for normal, cols in charts if dot(u, normal) > 0)
        check(total == support(u[:d]) + support(u[d:]), "terminal facets versus support")
        if u == (1,)*n:
            check(total > 0 and sum(abs(int_det(cols+[u])) for _, cols in charts) == 2*total,
                  "including both ends should double brightness")
    return len(charts)*n


def volume_ratio(d):
    simplex = Q(1, factorial(d))
    factor = Q(1, factorial(d-1)) * simplex
    body = (cells(d)*factor**d)**2
    original = simplex**2
    normalized = body / original**(2*d-1)
    baseline = Q((2*d+1)*(2*d)**(2*d), factorial(2*d))
    ratio = normalized / baseline
    check(normalized == Q((d+1)**2 * d**(2*d), factorial(d)**2), "volume normalization")
    check(ratio == Q((d+1)**2*comb(2*d, d), (2*d+1)*2**(2*d)), "binomial expression")
    check((body > baseline*original**(2*d-1)) == (d == 10), "strict volume test at 9 and 10")
    return ratio


def projection():
    minors = facets(10)
    low, target = volume_ratio(9), volume_ratio(10)
    check(low == Q(4862000, 4980736) < 1, "dimension 18 control")
    check(comb(20, 10) == 184756 and 121*comb(20, 10) == 22355476, "numerator")
    check(21*2**20 == 22020096 and 22355476-22020096 == 335380, "strict gap")
    check(target == Q(22355476, 22020096) > 1, "dimension 20")
    check(target*Q(10, 11)**2 < 1, "dropping one cell per block loses strictness")
    print(f"ProjectionVolume PASS | {minors} chart minors, ratio {target}, gap 335380/22020096")
    print(f"  Controls PASS | dimension 18 ratio {low}, omitted cells, both fiber endpoints")


def frac(x):
    return x - x//1


def color(point, weights, bins, divisor=2):
    entries = tuple((bins * frac(k*dot(point, point)/divisor))//1 for k in weights)
    check(all(0 <= j < bins for j in entries), "bin range")
    return entries


def obstruction(points, weights):
    s = len(points)
    norms = tuple(dot(x, x) for x in points)
    check(sum(weights) == 0 and dot(weights, norms) == 1, "weight normalization")
    check(all(dot(weights, coord) == 0 for coord in zip(*points)), "affine dependence")
    for j, y in enumerate(points):
        dsq = tuple(dot(sub(x, y), sub(x, y)) for x in points)
        check(dsq == tuple((i-j)**2 for i in range(s)), "congruence")
        check(dot(weights, dsq) == 1, "weighted distances")
    bins = 2*s+1
    check(Q(s, bins) < Q(1, 2), "strict bin bound")
    t = tuple(k*n/2 for k, n in zip(weights, norms))
    ref = tuple(k*norms[0]/2 for k in weights)
    integer = sum(x//1-y//1 for x, y in zip(t, ref))
    errors = [frac(x)-frac(y) for x, y in zip(t, ref)]
    check(sum(t)-sum(ref) == Q(1, 2) == integer+sum(errors), "floor decomposition")
    check(Q(1, 2) <= abs(Q(1, 2)-integer) <= sum(map(abs, errors)), "integer gap")
    check(any(abs(e)*bins >= 1 for e in errors), "distinguishing coordinate")
    check(len({color(x, weights, bins) for x in points}) > 1, "monochromatic obstruction")
    check(len({color(x, weights, 1) for x in points}) == 1, "one-bin control")


def spherical():
    weights = (Q(1, 2), Q(-1), Q(1, 2))
    line = tuple((i,) for i in range(3))
    obstruction(line, weights)
    check({frac(dot(x, x)) for x in line} == {0}, "unweighted squared norms")
    half = tuple((Q(2*i+1, 2),) for i in range(3))
    obstruction(half, weights)
    check(len({color(x, weights, 7, 1) for x in half}) == 1, "missing divisor two")
    check(frac(Q(-1, 4)) == Q(3, 4), "negative floor")
    count = 2
    for p, q, r in [(3, 4, 5), (-4, 3, 5), (5, -12, 13)]:
        for a, b in product(range(-3, 4), repeat=2):
            points = tuple((a + Q(i*p, r), b + Q(i*q, r)) for i in range(3))
            obstruction(points, weights)
            count += 1
    print(f"EuclideanRamseySpherical PASS | {count} congruent triples, 343 colors, gap 1/2 > 3/7")
    print("  Controls PASS | raw squared norms, one bin, missing divisor two")


if __name__ == "__main__":
    sources()
    hitting()
    projection()
    spherical()
    print("PASS | finite certificates and controls only")
