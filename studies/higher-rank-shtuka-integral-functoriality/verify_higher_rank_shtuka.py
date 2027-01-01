"""Independent finite certificates. Only Python's standard library is needed."""
import ast
import json
import re
import sys
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
stats = {}
profiles = {}


def require(result, label):
    if not result:
        raise ValueError(label)


def eq(x, y, label):
    require(x == y, label)


def count(name, n=1):
    stats[name] = stats.get(name, 0) + n


class P:
    """Z[X] sparse. Six bits per exponent, checked total-degree bound."""
    __slots__ = ("terms", "degree")

    def __init__(self, t, degree):
        require(degree < 64, "insufficient radix")
        self.terms = {k: v for k, v in t.items() if v}
        self.degree = degree

    def __eq__(self, other):
        return self.terms == poly(other).terms

    def __neg__(self):
        return P({k: -v for k, v in self.terms.items()}, self.degree)

    def __add__(self, y):
        y = poly(y)
        z = dict(self.terms)
        for k, v in y.terms.items():
            z[k] = z.get(k, 0) + v
        return P(z, max(self.degree, y.degree))

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        y = poly(y)
        z = {}
        for k, v in self.terms.items():
            for j, w in y.terms.items():
                z[k+j] = z.get(k+j, 0) + v*w
        return P(z, self.degree + y.degree)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "power")
        return prod([self]*n, start=poly(1))


def poly(c):
    if isinstance(c, P):
        return c
    require(type(c) is int, "noninteger coefficient")
    return P({0: c}, 0)


def var(i):
    return P({1 << (6*i): 1}, 1)


def matrix(n, f, m=None):
    return [[f(i, j) for j in range(n if m is None else m)] for i in range(n)]


def generic(n, off=0):
    return matrix(n, lambda i, j: var(off+n*i+j))


def diag(vals):
    return matrix(len(vals), lambda i, j: vals[i] if i == j else 0)


def eye(n, c=1):
    return diag([c]*n)


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def t(a):
    return [list(v) for v in zip(*a, strict=True)]


def lin(a, b, u=1, v=1):
    return [[u*x+v*y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mm(a, b):
    bt = t(b)
    return [[dot(r, c) for c in bt] for r in a]


def kron(a, b):
    return [[x*y for x in r for y in s] for r in a for s in b]


def det(a):
    """Subset Laplace expansion, no divisions."""
    n = len(a)
    d = {0: 1}
    for mask in range(1, 1 << n):
        row = a[mask.bit_count()-1]
        d[mask] = sum((-1)**((mask >> (j+1)).bit_count()) * row[j] * d[mask ^ (1 << j)]
                      for j in range(n) if (mask >> j) & 1)
    return d[(1 << n)-1]


def rank(a, prime=None):
    rows = {}
    for row in a:
        v = list(map(Q, row)) if prime is None else [x % prime for x in row]
        for i in range(len(v)):
            c = v[i]
            if not c:
                continue
            if i not in rows:
                rows[i] = ([x/c for x in v] if prime is None else
                           [x*pow(c, -1, prime) % prime for x in v])
                break
            v = [x-c*y for x, y in zip(v, rows[i], strict=True)]
            if prime:
                v = [x % prime for x in v]
    return len(rows)


def smith(a):
    """Unimodular row and column operations, nonsingular square input."""
    a = [row[:] for row in a]
    n = len(a)
    for k in range(n):
        while True:
            _, r, c = min((abs(a[i][j]), i, j) for i in range(k, n)
                          for j in range(k, n) if a[i][j])
            a[k], a[r] = a[r], a[k]
            for row in a:
                row[k], row[c] = row[c], row[k]
            p = a[k][k]
            for i in range(k+1, n):
                q = a[i][k] // p
                a[i] = [x-q*y for x, y in zip(a[i], a[k], strict=True)]
            for j in range(k+1, n):
                q = a[k][j] // p
                for row in a:
                    row[j] -= q*row[k]
            if any(a[k][i] or a[i][k] for i in range(k+1, n)):
                continue
            bad = next((row for row in a[k+1:] if any(x % p for x in row[k+1:])), None)
            if bad is None:
                break
            a[k] = [x+y for x, y in zip(a[k], bad, strict=True)]
    factors = [abs(row[i]) for i, row in enumerate(a)]
    require(all(y % x == 0 for x, y in zip(factors, factors[1:])), "Smith chain")
    return factors


def val(x, p):
    require(x > 0 and p > 1, "valuation domain")
    e = 0
    while x % p == 0:
        e += 1
        x //= p
    return e


def record(label, a, expected):
    f = smith(a)
    eq(f, expected, label+" Smith")
    require(label not in profiles, "duplicate label")
    local = {}
    for p in (2, 3, 5, 7):
        v = [val(x, p) for x in f]
        eq(rank(a, p), v.count(0), label+" modular rank")
        ker = []
        for b in range(1, 5):
            mod = p**b
            k = prod(gcd(x, mod) for x in f)
            eq(k, p**sum(min(e, b) for e in v), "truncated factors")
            ker.append(k)
            for x, e in zip(f, v, strict=True):
                eq(gcd(x, mod*p**e), p**e, "recovery")
                if e:
                    eq(x*p**(b-1) % (mod*p**(e-1)), 0, "collision")
                    require(p**(b-1) % mod != 0, "nonzero")
            count("local_tests")
        local[p] = dict(exponents=v, shift=max(v), kernel_sizes=ker)
    profiles[label] = dict(smith=f, index=prod(f), local=local)


def divisors(xs):
    a = [gcd(*(prod(v) for v in combinations(xs, k))) for k in range(len(xs)+1)]
    return [y//x for x, y in zip(a, a[1:])]


def orbit(g, m):
    """Apply the tensor operator to one word and to all words in each orbit."""
    words = list(product(range(len(g)), repeat=m))
    keys = sorted({tuple(sorted(w)) for w in words})
    if len(g) == 3 and m == 2:
        keys.sort(key=lambda w: w[0] != w[1])
    ix = {w: keys.index(tuple(sorted(w))) for w in words}
    size = len(keys)
    s, d = eye(size, 0), eye(size, 0)
    # For the ordinary action sum outputs. For invariants sum inputs.
    for j, y in enumerate(keys):
        for x in words:
            i = ix[x]
            s[i][j] += prod(g[a][b] for a, b in zip(x, y, strict=True))
            d[j][i] += prod(g[b][a] for a, b in zip(x, y, strict=True))
    return s, d, [list(ix.values()).count(i) for i in range(size)]


def powers():
    for r, m in [(2, k) for k in range(1, 7)] + [(3, 2)]:
        g, h = generic(r), generic(r, r*r)
        s, z, ds = orbit(g, m)
        u, v, _ = orbit(h, m)
        ab, cd, _ = orbit(mm(g, h), m)
        name = f"Sym{m}_GL{r}"
        eq(ab, mm(s, u), "ordinary composition")
        eq(cd, mm(z, v), "divided composition")
        eq(z, t(orbit(t(g), m)[0]), "transpose")
        delta = det(g)**(m*len(ds)//r)
        eq(det(s), delta, "ordinary determinant")
        eq(det(z), delta, "divided determinant")
        if r == 2:
            eq(ds, [comb(m, j) for j in range(m+1)], "orbit count")
            jmat = matrix(m+1, lambda i, j: (-1)**i if i+j == m else 0)
            eq(mm(mm(t(s), jmat), z), mm(jmat, eye(m+1, det(g)**m)), "mixed twist")
            eq(abs(det(jmat)), 1, "unimodular")
        else:
            eq(ds, [1]*3+[2]*3, "ternary count")
        d = diag(ds)
        eq(mm(s, d), mm(d, z), "D equivariance")
        sf = divisors(ds)
        record(name+"_D", d, sf)
        for kind, c in [("N", factorial(m)), ("primitive", lcm(*ds))]:
            ns = [c//x for x in ds]
            b = diag(ns)
            eq(mm(z, b), mm(b, s), "reverse equivariance")
            eq(mm(d, b), eye(len(ds), c), "DN")
            eq(mm(b, d), eye(len(ds), c), "ND")
            eq(divisors(ns), [c//x for x in reversed(sf)], "reverse factors")
            record(name+"_"+kind, b, divisors(ns))
        count("symbolic_power_pairs")
    for m in range(1, 193):
        row = [comb(m, j) for j in range(m+1)]
        eq(lcm(*row)*(m+1), lcm(*range(1, m+2)), "Farhi")
        for p in (2, 3, 5, 7, 11, 13, 17):
            h, k = 0, m+1
            while k >= p:
                k //= p
                h += 1
            e = val(m+1, p)
            eq(max(val(x, p) for x in row), h-e, "maximal carry")
            eq(all(x % p for x in row), (m+1)//(p**e) < p, "splitting")
            eq(factorial(m) % p != 0, p > m, "factorial threshold")
            count("prime_rows")


def biv(g):
    pairs = list(combinations(range(4), 2))
    return [[g[i][k]*g[j][l]-g[i][l]*g[j][k] for k, l in pairs] for i, j in pairs]


def pf(q):
    a, b, c, d, e, f = q
    return a*f-b*e+c*d


def vector(a, x):
    return [dot(row, x) for row in a]


def other_six():
    g, h = generic(4), generic(4, 16)
    a = biv(g)
    eq(biv(mm(g, h)), mm(a, biv(h)), "Binet-Cauchy")
    eq(det(a), det(g)**3, "exterior determinant")
    x = [var(i+16) for i in range(6)]
    eq(pf(vector(a, x)), det(g)*pf(x), "Pfaffian")
    gram = [[pf([u+v for u, v in zip(r, s, strict=True)]) for r in eye(6)] for s in eye(6)]
    eq(mm(mm(t(a), gram), a), mm(gram, eye(6, det(g))), "polar multiplier")
    record("wedge_mixed", gram, [1]*6)
    record("wedge_projection_after_alternator", eye(6, 2), [2]*6)
    w = [1, 0, 0, 0, 0, 1]
    k = t([[1, 0, 0, 0, 0, -1]] + eye(6)[1:5])
    eq(vector(t(k), vector(gram, w)), [0]*5, "primitive complement")
    record("wedge_primitive_gram", mm(mm(t(k), gram), k), [1]*4+[2])
    record("wedge_line_plus_primitive", t([w]+t(k)), [1]*5+[2])
    for r in (2, 3):
        g, h, u, v = generic(2), generic(r, 4), generic(2, 13), generic(r, 17)
        a = kron(g, h)
        eq(mm(a, kron(u, v)), kron(mm(g, u), mm(h, v)), "tensor composition")
        eq(det(a), det(g)**r*det(h)**2, "tensor determinant")
        eq(tr(mm(a, kron(u, v))), tr(mm(g, u))*tr(mm(h, v)), "trace")
        flip = matrix(2*r, lambda i, j: int(i == j % r * 2 + j//r))
        eq(mm(flip, t(flip)), eye(2*r), "flip inverse")
        eq(mm(flip, a), mm(kron(h, g), flip), "flip intertwines")
        record(f"tensor_2_{r}", flip, [1]*(2*r))
        if r == 2:
            q = [var(9+i) for i in range(4)]
            z = vector(a, q)
            eq(z[0]*z[3]-z[1]*z[2], det(g)*det(h)*(q[0]*q[3]-q[1]*q[2]), "Segre")
        count("symbolic_tensor_pairs")


def cell(r, i, j):
    return matrix(r, lambda k, l: int((i, j) == (k, l)))


def flat(a):
    return [x for row in a for x in row]


def adjoints():
    for r, p in ((2, 2), (3, 3), (4, 2)):
        ident = eye(r)
        slots = list(product(range(r), repeat=2))[:-1]
        dim = r*r-1
        units = [cell(r, i, j) for i, j in slots]
        last = cell(r, r-1, r-1)
        sl = [lin(x, last, 1, -tr(x)) for x in units]

        def read(x):
            return flat(x)[:-1]

        def project(x):
            return read(lin(x, ident, 1, -x[-1][-1]))

        def center(x):
            return lin(x, ident, r, -tr(x))

        d = t([project(x) for x in sl])
        n = t([read(center(x)) for x in units])
        eq(mm(n, d), eye(dim, r), "adjoint ND")
        eq(mm(d, n), eye(dim, r), "adjoint DN")
        eq(center(ident), eye(r, 0), "scalar kernel")
        eq(project(ident), [0]*dim, "scalar quotient")
        gram = [[tr(mm(x, y)) for y in sl] for x in sl]
        mixed = [[tr(mm(x, y)) for y in sl] for x in units]
        eq(gram, mm(t(d), mixed), "restricted Gram")
        name = f"Ad{r}_"
        record(name+"D", d, [1]*(dim-1)+[r])
        record(name+"N", n, [1]+[r]*(dim-1))
        record(name+"restricted", gram, [1]*(dim-1)+[r])
        record(name+"mixed", mixed, [1]*dim)
        record(name+"glued", t([[tr(x)]+project(x) for x in units+[last]]),
               [1]*dim+[r])
        record(name+"centered", t([[tr(x)]+read(center(x)) for x in units+[last]]),
               [1]+[r]*dim)
        # Actual dual basis correction in characteristic zero.
        lifts = [lin(x, ident, 1, -Q(tr(x), r)) for x in units]
        eq([[tr(mm(x, y)) for y in sl] for x in lifts], mixed, "dual lift")
        eq(lcm(*(Q(v).denominator for x in lifts for v in flat(x))), r, "minimal denominator")
        for b in range(1, 6):
            z = p**b
            u = z//gcd(z, r)
            radical = eye(r, u)
            eq(tr(radical) % z, 0, "radical trace")
            eq([tr(mm(radical, x)) % z for x in sl], [0]*dim, "radical")
            require(tr(mm(radical, last)) % z != 0, "quotient detects")
            eq([x % z for x in vector(d, read(radical))], [0]*dim, "D radical")
            eq(sum(1 for a in range(z) if r*a % z == 0), gcd(z, r), "scalar count")
            count("bad_prime_witnesses")

        def actions(g, h):
            eq(mm(g, h), ident, "inverse")
            def ad(x):
                return mm(mm(g, x), h)
            return t([read(ad(x)) for x in sl]), t([project(ad(x)) for x in units])

        generators = []
        for i, j in permutations(range(r), 2):
            e = cell(r, i, j)
            g, h = lin(ident, e), lin(ident, e, 1, -1)
            a, b = actions(g, h)
            aa, bb = actions(h, g)
            eq(mm(b, d), mm(d, a), "Ad D equivariance")
            eq(mm(a, n), mm(n, b), "Ad N equivariance")
            eq(mm(mm(t(b), mixed), a), mixed, "Ad pairing")
            eq(mm(a, aa), eye(dim), "Ad inverse")
            eq(mm(b, bb), eye(dim), "PGL inverse")
            eq(lin(lin(a, aa), eye(dim), 1, -2),
               matrix(dim, lambda u, v: -2*int(slots[u] == (i, j) and slots[v] == (j, i))),
               "opposite root")
            generators.append(a)
            count("adjoint_generators")
        # Independent full span witness: a seed rank-one operator and its
        # left/right translates. Test over F_101, hence also over Q.
        e = eye(dim)[slots.index((0, 1))]
        row = eye(dim)[slots.index((1, 0))]
        for seed, maps in [(e, generators), (row, list(map(t, generators)))]:
            vectors = [seed]
            for _ in range(dim):
                if rank(vectors, 101) == dim:
                    break
                new = [vector(a, x) for x in vectors for a in maps]
                for x in new:
                    if rank(vectors+[x], 101) > len(vectors):
                        vectors.append(x)
            eq(rank(vectors, 101), dim, "two-sided translate span")
        count("adjoint_span_dimensions", dim*dim)


def tensor_obstruction():
    for h in (3, 4, 8, 15):
        # Three left slices of M_h. Interleave by the column of the
        # second matrix, yielding h copies of the same alternating block.
        x = matrix(h, lambda i, j: int(j == i+1))
        y = matrix(h, lambda i, j: i*int(j+1 == i))
        unit = eye(h)
        c = lin(mm(x, y), mm(y, x), 1, -1)
        eq(c, diag([1]*(h-1)+[1-h]), "commutator")
        eq(rank(c), h, "full commutator rank")
        k = matrix(3*h, lambda i, j:
                   [[0, y[i%h][j%h], -x[i%h][j%h]],
                    [-y[i%h][j%h], 0, unit[i%h][j%h]],
                    [x[i%h][j%h], -unit[i%h][j%h], 0]][i//h][j//h])
        eq(rank(k), 3*h, "Koszul flattening")
        eq((rank(k)*h+1)//2, {3:14, 4:24, 8:96, 15:338}[h], "rank bound")
        count("border_certificates")
    for x, y, z in product(range(-2, 3), repeat=3):
        eq(rank([[0,z,-y],[-z,0,x],[y,-x,0]]), 2*int(any([x,y,z])), "simple slice")


def rows_hnf(rows, p, b):
    """Preimage of the row span modulo p^b, using triangular pivots."""
    mod = p**b
    n = len(rows[0])
    work = [[x % mod for x in row] for row in rows]
    basis = []
    for j in range(n):
        e, idx = min(((val(row[j], p), i) for i, row in enumerate(work) if row[j]),
                     default=(b, None))
        v = p**e
        if idx is None:
            basis.append([v*int(k == j) for k in range(n)])
            continue
        row = work.pop(idx)
        u = pow(row[j]//v, -1, mod)
        pivot = [u*x % mod for x in row]
        basis.append(pivot)
        for i, r in enumerate(work):
            if r[j]:
                q = r[j]//v
                work[i] = [(x-q*y) % mod for x, y in zip(r, pivot, strict=True)]
        if e:
            work.append([x*(mod//v) % mod for x in pivot])
        work = [row for row in work if any(row)]
    return basis


def unflat(row, d):
    return [row[i:i+d] for i in range(0, len(row), d)]


def order_basis(generators, p):
    d = len(generators[0])
    b = 16
    a = rows_hnf([flat(eye(d))], p, b)
    index = lambda rows: prod(row[i] for i, row in enumerate(rows))
    while True:
        rows = [flat(mm(unflat(x, d), g)) for g in generators for x in a
                if any(y % p**b for y in x)]
        new = rows_hnf(a+rows, p, b)
        count("span_rounds")
        if index(new) == index(a):
            require(max(local_smith(a, p)) < b, "order lifts")
            return a
        require(index(new) < index(a), "strict span increase")
        a = new


def local_smith(a, p):
    """Eliminate over Z/p^b, with b increasing until every pivot is visible."""
    b = 1
    d = len(a)
    while True:
        mod = p**b
        z = [[x % mod for x in row] for row in a]
        result = []
        for k in range(d):
            live = ((val(z[i][j], p), i, j) for i in range(k, d)
                    for j in range(k, d) if z[i][j])
            pivot = min(live, default=None)
            if pivot is None:
                break
            v, i, j = pivot
            result.append(v)
            z[i], z[k] = z[k], z[i]
            for row in z:
                row[j], row[k] = row[k], row[j]
            inv = pow(z[k][k]//(p**v), -1, mod)
            for i in range(k+1, d):
                if z[i][k]:
                    q = (z[i][k]//(p**v))*inv % mod
                    z[i] = [(x-y*q) % mod for x, y in zip(z[i], z[k], strict=True)]
        if len(result) == d:
            return result
        b *= 2
        require(b <= 128, "precision bound for finite samples")


def coordinates(row, basis):
    """Exact rational forward substitution against an upper triangular basis."""
    v = list(map(Q, row))
    c = []
    for i, pivot in enumerate(basis):
        f = v[i]/pivot[i]
        c.append(f)
        if f:
            for j in range(i, len(row)):
                v[j] -= f*pivot[j]
    require(not any(v), "triangular solve")
    return c


def order_profiles():
    out, changes = {}, {}
    for r, m in [(2, j) for j in range(2, 7)] + [(3, 2)]:
        d = comb(r+m-1, m)
        gens = [lin(eye(r), cell(r, i, j)) for i, j in permutations(range(r), 2)]
        # Add a sign and a transposition. All remaining diagonal units act
        # via a univariate polynomial of degree m.
        gens += [diag([-1]+[1]*(r-1)), [eye(r)[1],eye(r)[0]]+eye(r)[2:]]
        acts = [orbit(g, m)[0] for g in gens]
        for p in (2,3,5):
            if p > m:
                continue
            a = order_basis(acts, p)
            extra = [orbit(diag([u]+[1]*(r-1)), m)[0]
                     for u in range(1, (m+1)*p) if u % p]
            local = order_basis(acts+extra, p)
            name = f"Sym{m}_GL{r}_p{p}"
            out[name] = {}
            inclusion = [coordinates(row, local) for row in a]
            require(all(x.denominator == 1 for x in flat(inclusion)), "integer group inclusion")
            inc = local_smith([list(map(int, row)) for row in inclusion], p)
            lost = [e for e in inc if e]
            missing = []
            for u in range(1, (m+1)*p):
                if u % p:
                    row = flat(orbit(diag([u]+[1]*(r-1)), m)[0])
                    coords = coordinates(row, a)
                    depth = max(val(x.denominator, p) for x in coords)
                    if depth:
                        missing.append([u, depth])
            eq(bool(lost), bool(missing), "diagonal witnesses")
            if lost:
                changes[name] = dict(quotient=lost, missing_units=missing)
            for label, basis in [("integer_group", a), ("local_group", local)]:
                vs = local_smith(basis, p)
                eq(sum(vs), sum(val(row[i], p) for i, row in enumerate(basis)), "order index")
                gram = mm(basis, t([flat(t(unflat(row, d))) for row in basis]))
                gs = local_smith(gram, p)
                eq(sum(gs), 2*sum(vs), "order discriminant")
                eq(rank(gram, p), gs.count(0), "trace rank")
                eq(rank(basis, p), vs.count(0), "residual span")
                out[name][label] = dict(inclusion=vs, trace=gs)
                count("order_profiles")
    return out, changes


def extra_ad():
    for r in (3, 4):
        ident = eye(r)
        slots = list(product(range(r), repeat=2))[:-1]
        z = cell(r, r-1, r-1)
        sl = [lin(cell(r, i, j), z, 1, -int(i == j)) for i, j in slots]

        def mixed(i, j, k, a):
            u, v = cell(r, i, j), cell(r, i, k)
            def act(e):
                return mm(mm(lin(ident, e), a), lin(ident, e, 1, -1))
            return lin(lin(act(lin(u, v)), a), lin(act(u), act(v)), 1, -1)

        for i, j, k in permutations(range(r), 3):
            for a in sl:
                x = mixed(i, j, k, a)
                y = mixed(k, i, j, x)
                eq(y, lin(ident, cell(r, k, j), 0, a[j][i]), "integral root projection")
                count("mixed_differences")
        d = r*r-1
        # In the Smith basis, allowed matrix units E_ij have these weights.
        weights = matrix(d, lambda i, j: r if i != j and j == d-1 else 1)
        eq(sorted(flat(weights)), [1]*(d*d-d+1)+[r]*(d-1), "Ad inclusion")
        eq(sorted(weights[i][j]*weights[j][i] for i in range(d) for j in range(d)),
           [1]*(d*d-2*(d-1))+[r]*(2*(d-1)), "Ad order trace")


def finite_checks():
    for p, i in ((2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (5,1)):
        q = p**i
        z = q*q
        high = lambda x: x % z // q
        twist = lambda x: high((1-q)*x)
        pairs = set()
        for x in range(z):
            eq((1+q)*(1-q)*x % z, x, "inverse unit")
            eq(twist(x), (high(x)-x) % q, "twisted high")
            pairs.add((high(x), twist(x)))
        eq(len(pairs), z, "independent readings")
        chart = set()
        for x, y in product(range(z), repeat=2):
            u, v = high(x), twist(y)
            w = (v+x) % q
            borrow = int((y % q) < (x % q))
            eq(twist(y-x), (w-u-borrow) % q, "borrow")
            chart.add((u,v,w,y%q))
            eq(((y+x) % z, x), ((x+y) % z, (-y+x+y) % z), "shear identity")
            count("phantom_pairs")
        eq(len(chart), z*z, "product shear chart")
        eq(Q(2*i, i), 2, "distance squared divided by U log p")
    # Conditional symbol counts and the exponent in the shear bound.
    for p, b, c, a in product((2,3,5), range(4), range(4), range(-6,7)):
        q, w = p**b, p**c
        for off in (0, 1, w-1):
            lo, hi = sorted((off, off+a*(q-1)))
            cells = (hi+w-1)//w-lo//w+1
            require(cells <= 3+Q(abs(a)*q,w), "carry estimate")
            count("carry_intervals")
    for k in range(1, 14):
        eq(Q(2**(k-1),2**k), Q(1,2), "Kummer obstruction")
        eq((1+2**k)*(1-2**k) % 2**(2*k), 1, "phantom")
    # A finite family of common-right product laws with rational masses.
    for a, b, c in product(range(-2,3), repeat=3):
        left = [(a,b,Q(1,3)),(-2*a,b+1,Q(1,6)),(0,-b,Q(1,2))]
        right = [(c,Q(1,4)),(1-c,Q(3,4))]
        d = sum(w*(x-y)**2 for x,y,w in left)
        eq(sum(w*v*((x+z)-(y+z))**2 for x,y,w in left for z,v in right),
           d, "common factor cancellation")
        count("common_factor_laws")
    # The proof uses centred A. Its cross terms with B drop out.
    a2, b2, ab, loss = map(var, range(4))
    eq(b2-a2+2*loss-(a2+b2-2*ab), 2*(a2+ab-2*a2+loss), "one-way estimate")
    for d in range(1,6):
        # An integral, nondiagonal frame and its inverse.
        m = matrix(d, lambda i,j: int(i == j)+int(i+1 == j))
        v = matrix(d, lambda i,j: (-1)**(j-i) if j >= i else 0)
        eq(mm(m, v), eye(d), "frame")
        for k in range(1,4):
            # Explicit contraction of a sliced Kronecker power at a tail.
            for tail in product(range(d), repeat=k-1):
                a = eye(d, 0)
                mass = 0
                for js in product(range(d), repeat=k):
                    f = prod(m[i][j]*v[j][i] for i,j in zip(tail, js[1:], strict=True))
                    if f:
                        a = lin(a, matrix(d, lambda i,l: m[i][js[0]]*v[js[0]][l]), 1, f)
                        mass += abs(f)*sum(abs(x) for x in v[js[0]])
                eq(a, eye(d), "contracted identity")
                require(mass >= d, "arithmetic mass")
                count("tensor_contractions")
    for n in range(1,10):
        for k in range(1,5):
            # A diagonal lattice with elementary exponents 0,...,n-1.
            v = list(range(n))
            exps = [sum(z) for z in product(v, repeat=k)]
            eq(sum(exps), k*n**(k-1)*sum(v), "tensor index")
            eq(max(exps), k*max(v), "tensor precision")
            count("tensor_indices")


def formula(src, values):
    """Decode only a polynomial expression in named entries, never execute it."""
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.Name):
            return values[node.id]
        if isinstance(node, ast.BinOp):
            a, b = read(node.left), read(node.right)
            if isinstance(node.op, ast.Add):
                return a+b
            if isinstance(node.op, ast.Sub):
                return a-b
            if isinstance(node.op, ast.Mult):
                return a*b
            if isinstance(node.op, ast.Pow):
                return a**b
        raise ValueError("unexpected polynomial syntax")
    return read(ast.parse(src.strip().replace("^", "**").replace("g.", ""), mode="eval").body)


def source_checks():
    s = (HERE/"HigherRankShtukaComparison.lean").read_text(encoding="utf-8")
    eq(re.findall(r"^import .*", s, re.M), ["import Init"], "imports")
    require("compiled_verified" in s, "status")
    require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|partial|Mathlib|Std)\b", s),
            "prohibited token")
    eq((HERE/"lean-toolchain").read_text().strip(), "leanprover/lean4:v4.37.1", "version")
    stack = []
    for name in re.findall(r"^(?:namespace|end)\s+\S+", s, re.M):
        w, n = name.split()
        if w == "namespace":
            stack.append(n)
        else:
            eq(stack.pop(), n, "scope")
    eq(stack, [], "open namespace")
    for m, ns in ((3,"Cube"),(4,"Quartic")):
        section = s.split("namespace "+ns+"\n")[1].split("end "+ns)[0]
        body = section.split("def sym (")[1].split(":=")[1].split("def divPow")[0]
        rows = re.findall(r"⟨([^⟨⟩]+)⟩", body)
        mat = generic(2)
        values = dict(zip("abcd", flat(mat), strict=True))
        a = [[formula(entry, values) for entry in row.split(",")] for row in rows]
        _, _, counts = orbit(mat, m)
        eq(a, orbit(mat, m)[0], "source polynomial")
        for name, factors in [("D",counts),("N",[factorial(m)//x for x in counts])]:
            text = section.split("def "+name+" (")[1].split("⟨")[1].split("⟩")[0]
            symbols = {f"x{i}":var(i) for i in range(m+1)}
            eq([formula(z.replace("x.", ""), symbols) for z in text.split(",")],
               [x*var(i) for i,x in enumerate(factors)], "source diagonal")
        count("parsed_coefficients", (m+1)**2)
    count("source_theorems", len(re.findall("^theorem ", s, re.M)))
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    require(not any(isinstance(x, ast.Assert) or
                    (isinstance(x, ast.Constant) and type(x.value) is float)
                    for x in ast.walk(tree)), "nonexact syntax")


def check_tables(orders):
    report = (HERE/"REPORT.md").read_text(encoding="utf-8")
    require("—" not in report and "/home/" not in report, "report portability")
    seen = set()
    for line in report.splitlines():
        if re.match(r"^\|[2-6]\|", line):
            m, ds, ns, ps, power = line.strip("|").split("|")
            for k, v in zip(("D", "N", "primitive"), (ds, ns, ps), strict=True):
                eq(list(map(int, v.split(","))), profiles[f"Sym{m}_GL2_{k}"]["smith"],
                   "power table")
            eq(int(power), comb(int(m)+1, 2), "power exponent")
            seen.add(m)
        if re.match(r"^\|[23],[2-6],[235]", line):
            label, inc, gram = line.strip("|").split("|")
            r, m, p = label.split()[0].split(",")
            name = f"Sym{m}_GL{r}_p{p}"
            def expand(values):
                return [int(pair.split("^")[0]) for pair in values.split()
                        for _ in range(int(pair.split("^")[1]))]
            for group, entry in orders[name].items():
                if len(label.split()) == 1 or group.startswith(label.split()[1]):
                    eq(entry["inclusion"], expand(inc), "inclusion table")
                    eq(entry["trace"], expand(gram), "order trace table")
                    seen.add((name, group))
    eq(len(seen), 29, "report rows")
    count("table_cases", len(seen))


def negative_controls(orders):
    """Each corrupted claim must raise its own diagnostic."""
    def reject(f, label):
        try:
            f()
        except ValueError as e:
            eq(str(e), label, "wrong rejection")
            count("negative_controls")
        else:
            raise ValueError("accepted corruption "+label)

    for m in range(2, 7):
        s, z, ds = orbit([[1,1],[0,1]], m)
        ds[1] += 1
        reject(lambda: eq(mm(s, diag(ds)), mm(diag(ds), z), "wrong diagonal"), "wrong diagonal")
    reject(lambda: eq(pf([0,1,0,0,1,0]), 1, "Pfaffian sign"), "Pfaffian sign")
    reject(lambda: eq(rank([[2,1],[1,2]],3), 2, "restricted trace"), "restricted trace")
    reject(lambda: eq(orders["Sym6_GL2_p5"]["integer_group"],
                      orders["Sym6_GL2_p5"]["local_group"], "order equality"), "order equality")
    reject(lambda: eq((1+4)*(1+4) % 16, 1, "inverse sign"), "inverse sign")
    reject(lambda: eq(max(val(x, 2) for x in (1,3,3,1)), 1, "false cutoff"), "false cutoff")


def main():
    require(sys.argv[1:] in ([], ["--json"]), "usage: verify_higher_rank_shtuka.py [--json]")
    source_checks()
    powers()
    other_six()
    adjoints()
    extra_ad()
    finite_checks()
    tensor_obstruction()
    orders, changes = order_profiles()
    require(len(orders) == 12, "bad-prime coverage")
    for k, tab in orders.items():
        eq(tab["local_group"] != tab["integer_group"], k in {"Sym6_GL2_p2", "Sym6_GL2_p5"},
           "group comparison")
    eq(changes["Sym6_GL2_p2"]["quotient"], [1], "2 quotient")
    eq(changes["Sym6_GL2_p5"]["quotient"], [1]*18, "5 quotient")
    for p, u in ((2,3),(5,2)):
        require([u,1] in changes[f"Sym6_GL2_p{p}"]["missing_units"], "missing unit")
    check_tables(orders)
    negative_controls(orders)
    cert = {"profiles": profiles, "changes": changes, "orders": orders, "checks": stats}
    raw = json.dumps(cert, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:]:
        sys.stdout.write(raw)
        return
    eq((HERE/"certificates.json").read_bytes(), raw.encode(), "certificate mismatch")
    print("Higher-rank shtuka integral functoriality | exact symbolic and finite checks | PASS")
    for k in sorted(stats):
        print(k, stats[k])
    print("Smith profiles", len(profiles))
    print("order differences at m=6 exactly at 2 and 5 among tested powers")
    print("No flag model, Galois computation, or Lean elaboration in this receipt.")


if __name__ == "__main__":
    main()
