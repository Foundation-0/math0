"""Exact finite checks for Integral spectral geometry on a finite square.

No source tree or network needed. All polynomial tuples are low degree first.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod


def check(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, where):
    if actual != expected:
        raise ValueError(f"{where}: got {actual!r}, wanted {expected!r}")


def function_field(p):
    """Small F_p(t), using polynomial long division and monic gcd."""
    def trim(seq):
        a = [x % p for x in seq]
        while a and a[-1] == 0:
            a.pop()
        return tuple(a)

    def add(a, b):
        return trim((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
                    for i in range(max(len(a), len(b))))

    def scale(a, c):
        return trim(c * x for x in a)

    def mul(a, b):
        if not a or not b:
            return ()
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                out[i+j] += x * y
        return trim(out)

    def divide(a, b):
        check(b, "polynomial division by zero")
        quotient = [0] * max(0, len(a) - len(b) + 1)
        inv = pow(b[-1], -1, p)
        while a and len(a) >= len(b):
            shift = len(a) - len(b)
            c = a[-1] * inv % p
            quotient[shift] = c
            a = trim(x - (c * b[i-shift] if i >= shift else 0)
                     for i, x in enumerate(a))
        return tuple(quotient), a

    def exact(a, b):
        q, r = divide(a, b)
        check(not r, "inexact division")
        return q

    def gcd(a, b):
        while b:
            a, b = b, divide(a, b)[1]
        return scale(a, pow(a[-1], -1, p)) if a else ()

    @lru_cache(maxsize=None)
    def factor(a):
        check(a, "zero has no factor multiset")
        out = []
        degree = 1
        while 2 * degree <= len(a)-1:
            for low in product(range(p), repeat=degree):
                q = low + (1,)
                while not divide(a, q)[1]:
                    out.append(q)
                    a = exact(a, q)
            degree += 1
        if len(a) > 1:
            out.append(scale(a, pow(a[-1], -1, p)))
        return tuple(out)

    class F:
        __slots__ = ("num", "den")

        def __init__(self, a, b=(1,)):
            a = trim((a,)) if isinstance(a, int) else trim(a)
            b = trim(b)
            check(b, "zero denominator")
            if b != (1,):
                g = gcd(a, b)
                a, b = exact(a, g), exact(b, g)
                unit = pow(b[-1], -1, p)
                a, b = scale(a, unit), scale(b, unit)
            self.num, self.den = a, b

        def __repr__(self):
            return f"F{p}({self.num}/{self.den})"

        def __bool__(self):
            return bool(self.num)

        def __eq__(self, other):
            if isinstance(other, int):
                other = F(other)
            return isinstance(other, F) and (self.num, self.den) == (other.num, other.den)

        def __add__(self, other):
            if isinstance(other, int):
                other = F(other)
            return F(add(mul(self.num, other.den), mul(other.num, self.den)),
                     mul(self.den, other.den))

        __radd__ = __add__

        def __neg__(self):
            return F(scale(self.num, -1), self.den)

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return -self + other

        def __mul__(self, other):
            if isinstance(other, int):
                return F(scale(self.num, other), self.den)
            return F(mul(self.num, other.num), mul(self.den, other.den))

        __rmul__ = __mul__

        def __pow__(self, n):
            if n < 0:
                return F(self.den, self.num) ** (-n)
            return prod((self for _ in range(n)), start=F(1))

        def polynomial(self):
            same(self.den, (1,), "expected polynomial")
            return self.num

        def degree(self):
            check(self, "degree of zero")
            return len(self.polynomial()) - 1

        def derivative(self):
            return F(tuple(i*x for i, x in enumerate(self.polynomial()) if i))

        def factors(self):
            return factor(self.polynomial())

        def coprime(self, other):
            return gcd(self.polynomial(), other.polynomial()) == (1,)

        def order(self, q):
            check(self, "order of zero")
            return factor(self.num).count(q) - factor(self.den).count(q)

        def residue_vector(self, modulus):
            rem = divide(self.polynomial(), modulus.polynomial())[1]
            return rem + (0,) * (modulus.degree()-len(rem))

    return F


def tr(a):
    return tuple(zip(*a))


def mm(a, b):
    check(len(a[0]) == len(b), "matrix shape")
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in tr(b)) for row in a)


def smul(s, a):
    return tuple(tuple(s*x for x in row) for row in a)


def diag(labels):
    return tuple(tuple(x if i == j else 0 for j in range(len(labels)))
                 for i, x in enumerate(labels))


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def hs(a, b):
    return sum(x*y for r, s in zip(a, b) for x, y in zip(r, s))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def rank(rows, p=None):
    """Eliminate over Q or a prime field, skipping all zero columns."""
    pivots = {}
    for row in rows:
        r = [Q(x) if p is None else x % p for x in row]
        for j in range(len(r)):
            if not r[j]:
                continue
            if j not in pivots:
                inv = Q(1) / r[j] if p is None else pow(r[j], -1, p)
                pivots[j] = [inv*x if p is None else inv*x % p for x in r]
                break
            r = [x - r[j]*y for x, y in zip(r, pivots[j])]
            if p is not None:
                r = [x % p for x in r]
    return len(pivots)


def smith(a, order):
    least = min(order(x) for row in a for x in row if x)
    return least, order(det(a)) - least


def leg(a, x, y, z):
    return ((x, a-z-x*y), (1, -y))


def face(wr, flat=True):
    x = 0*wr
    z = x+2
    y, w, r = wr**-1, x, -wr if flat else x
    return (leg(1, x, y, z), leg(0, y, r, z),
            leg(0, x, w, z), leg(1, w, r, z))


def check_transport(wr, order, depth, uniformizer):
    l, m, n, t = face(wr)
    same(mm(m, l), mm(t, n), "H1 flatness")
    same(mm(m, l), ((-1+0*wr, 0), (wr, 0*wr-2)), "endpoint")
    for a in (l, m, n, t):
        same(order(det(a)), 0, "unit determinant")
    same(smith(l, order), (-depth, depth), "first edge")
    same(smith(mm(m, l), order), (0, 0), "regular endpoint")
    if depth:
        l1, m1, n1, t1 = face(wr, False)
        check(mm(m1, l1) != mm(t1, n1), "nonflat control")
        same(smith(l1, order), (-depth, depth), "nonflat balance")
        same(smith(mm(m1, l1), order), (-depth, depth), "unresolved pole")
        drift = mm(diag((uniformizer, 1)), l)
        check(mm(m, drift) != mm(t, n), "drift breaks flatness")
        same(smith(drift, order), (-depth, depth+1), "drift")


def check_wave(wr, q, depth):
    """Darboux identities as rational functions of t over F_5, at k=2."""
    k = 0*wr + 2
    z = 1 - k*k
    h = -wr * (1+wr)**-1
    c = wr * (1+wr)**-2
    u = (0*wr, wr**-1, 0*wr, -wr)
    base = (h, h, h+1, h+1)
    dress = tuple(leg(c, x, y, z) for x, y in zip(base, u))
    check(z != c, "singular dressing")
    vacuum = tuple(smul(k**(j % 2)*(k-1)**(j // 2), ((x+k,), (1,)))
                   for j, x in enumerate(base))
    psi = tuple(smul(k**-1, mm(d, b)) for d, b in zip(dress, vacuum))
    for i, j, a in ((0, 1, 1), (1, 3, 0), (0, 2, 0), (2, 3, 1)):
        v, edge = leg(a, base[i], base[j], z), leg(a, u[i], u[j], z)
        same((base[i]-u[j])*(base[j]-u[i]), a-c, "side face")
        same(mm(v, vacuum[i]), vacuum[j], "vacuum multiplier")
        same(mm(edge, dress[i]), mm(dress[j], v), "intertwiner")
        same(mm(edge, psi[i]), psi[j], "dressed wave")
    same(psi[1][1][0].order(q), -depth, "wave pole")
    for i in (0, 3):
        check(all(not x or x.order(q) >= 0 for (x,) in psi[i]), "wave endpoints")


def image_layers(F, p, wr, q, e):
    """Compute in (R/q^(2e))^2, after multiplying the comparison by W."""
    if not e:
        return ()
    t, pi = F((0, 1)), F(q)
    f = pi.degree()
    modulus = pi**(2*e)
    width = modulus.degree()
    l = ((F(0), F(-1)), (F(1), -wr**-1))

    def span(columns):
        return [tuple(a for x in col for a in (x*t**j).residue_vector(modulus))
                for col in columns for j in range(width)]

    relations = span(tr(smul(wr, l)))
    base_rank = rank(relations, p)
    same(2*width-base_rank, 2*e*f, "target dimension")
    dims = []
    for j in range(e+1):
        scalar = wr*pi**j
        lifts = span(((scalar, F(0)), (F(0), scalar)))
        dims.append(rank(relations+lifts, p) - base_rank)
    same(dims[0], e*f, "image dimension")
    same(dims[-1], 0, "nilpotent truncation")
    return tuple(x-y for x, y in zip(dims, dims[1:]))



def measure(labels):
    """Check the same measured matrix as a slice, a trace and a flow."""
    d = diag(labels)
    r = rank(d)
    h2 = hs(d, d)
    gram = mm(tr(d), d)
    h4 = hs(gram, gram)
    same(r, sum(x != 0 for x in labels), "diagonal support")
    check(h2 >= r and h2*h2 <= r*h4, "rank bounds")
    # Flatten the order-three tensor in its first index.
    flat = tuple(row + square for row, square in zip(d, gram))
    same(rank(flat), r, "three-slot rank by flattening")
    for s in sorted(set(labels)):
        same(labels.count(s), labels.count(-s), "reflection")
    parts = [mm(diag(tuple(int(x == s) for x in labels)), d) for s in sorted(set(labels))]
    same(sum(hs(a, a) for a in parts), h2, "orthogonal sum")
    same(sum(labels), 0, "degree zero")
    energy = Q(0)
    j = ((0, -1), (1, 0))
    for x, y in zip(labels[::2], labels[1::2]):
        same((x, y), (-y, y), "paired jump")
        k = smul(y, j)
        same(tr(k), smul(-1, k), "skew")
        block = diag((x, y))
        same(mm(tr(k), k), mm(block, block), "skew energy")
        for u, s in ((1, 0), (2, 3), (-1, 1)):
            same(det(((s, u*y), (-u*y, s))), s*s+u*u*y*y, "pencil")
        # Real and imaginary parts of each conjugate projection on the block.
        re = smul(Q(1, 2), block)
        im = mm(j, re)
        share = hs(re, re) + hs(im, im)
        same(share, y*y, "conjugate share")
        energy += 2*share
    same(energy, h2, "branch sum")
    for a, b, c in ((1, 2, -3), (0, -1, 1)):
        g = diag(tuple(a+b*x+c*x*x for x in labels))
        moments = [sum(x**j for x in labels) for j in range(5)]
        v = ((a, b, c),)
        mat = tuple(tuple(moments[i+j] for i in range(3)) for j in range(3))
        same(mm(mm(v, mat), tr(v))[0][0], hs(g, g), "moment form")
    return r, h2, h4


def residue_rows(F, first, step, count, modulus):
    """Coordinates of first * step**j in the monomial basis modulo modulus."""
    block = []
    for _ in range(count):
        row = first.residue_vector(modulus)
        block.append(row)
        first = F(row) * step
    return block


def check_nilradical(F, p, g, w, rho, defect, surplus):
    """Check R/(W) -> R/(ABC) -> R/(ABC) over F_p."""
    n, m = g.degree(), w.degree()
    t = F((0, 1))
    power = 1
    while power < n:
        power *= p

    # The nullity calculation uses G alone, with no factorization.
    frobenius = residue_rows(F, F(1), t**power, n, g)
    nullity = n - rank(frobenius, p)
    same(nullity, defect, "Frobenius kernel dimension")
    h = g * rho**-1
    same((rho*w).residue_vector(g), (0,)*n, "map descends modulo W")
    projection = residue_rows(F, rho, t, m, g)
    kernel = residue_rows(F, h, t, m, w)
    same(rank(projection, p), nullity, "map onto nilradical")
    same(rank(kernel, p), surplus, "surplus submodule")
    same(nullity + surplus, m, "comparison exactness")
    if m:
        for left, right in ((kernel, projection), (projection, frobenius)):
            check(all(x % p == 0 for row in mm(left, right) for x in row),
                  "nonzero composite in nilradical sequence")


def check_infinity(F, p, a, b, c, w, h, rad, excess, infinity, detailed):
    """Reverse at common degree h. Differentiate again in the new chart."""
    def reverse(x, bound):
        check(x.degree() <= bound, "insufficient degree for reversal")
        return F(tuple(reversed(x.polynomial() + (0,)*(bound-x.degree()))))

    aa, bb, cc = (reverse(x, h) for x in (a, b, c))
    same(aa+bb, cc, "sum in second chart")
    check(aa.coprime(bb), "common zero after reversal")
    new = aa.derivative()*bb - aa*bb.derivative()
    same(new, -reverse(w, 2*h-2), "Wronskian reversal")
    q = (0, 1)
    m = sum(x.order(q) for x in (aa, bb, cc))
    e = new.order(q)
    d = max(m-1, 0)
    same(m, 3*h - sum(x.degree() for x in (a, b, c)), "missing multiplicity")
    same(e+w.degree(), 2*h-2, "projective length")
    check(e >= d, "short leg at infinity")
    if m:
        same(e == d, m % p != 0, "tameness at infinity")
    same(infinity, e-d+int(m == 0), "affine correction")
    same(h+excess+e-d, rad+int(m > 0)-2, "projective slack")
    if not detailed:
        return

    u = F(q)
    old = reverse(w, w.degree()) * u**(-w.degree())
    alpha = -u**(2*h-2)
    same(new, alpha*old, "change of frame factor")
    d0, d1 = diag((F(1), alpha)), diag((alpha, F(1)))
    at01 = d1 if p != 2 else d0

    def square(x):
        if p != 2:
            return face(x)
        identity = diag((F(1), F(1)))
        return (face(x)[0], ((-x**-1, F(1)), (F(-1), F(0))), identity, identity)

    source, target = square(old), square(new)
    frames = ((d0, d1), (d1, d0), (d0, at01), (at01, d0))
    for before, after, (left, right) in zip(source, target, frames):
        same(mm(right, before), mm(after, left), "edge in second chart")
    if h > 1:
        check(source[0] != target[0], "omitting the frame change")

    def order(x):
        return (F(x) if isinstance(x, int) else x).order(q)

    same(smith(target[0], order), (-e, e), "infinite leg")
    same(image_layers(F, p, new, q, e), (1,)*e, "infinite image layers")


def triple(F, p, a, b, detailed=False):
    c = a+b
    check(a and b and c and a.coprime(b), "invalid triple")
    w = a.derivative()*b - a*b.derivative()
    same(w, a.derivative()*c - a*c.derivative(), "AC orientation")
    same(w, c.derivative()*b - c*b.derivative(), "CB orientation")
    check(w, "inseparable triple")
    factors = a.factors() + b.factors() + c.factors()
    roots = w.factors()
    places = sorted(set(factors+roots))
    h = max(x.degree() for x in (a, b, c))
    total = sum(x.degree() for x in (a, b, c))
    rad = sum(len(q)-1 for q in set(factors))
    excess = cropped = length = weighted_energy = 0
    labels = []
    for q in places:
        m, e, f = factors.count(q), roots.count(q), len(q)-1
        d = max(0, m-1)
        check(e >= d, "lost required layers")
        if m:
            same(e == d, m % p != 0, "tameness criterion")
        layers = (f,)*e
        if detailed:
            def order(x):
                return (F(x) if isinstance(x, int) else x).order(q)
            if p == 2:
                l = ((F(0), F(-1)), (F(1), -w**-1))
                inv = ((-w**-1, F(1)), (F(-1), F(0)))
                same(mm(inv, l), diag((1, 1)), "binary completion")
                same(smith(l, order), (-e, e), "binary leg")
                same(det(face(w)[2]), 0, "binary spectral degeneration")
            else:
                check_transport(w, order, e, F(q))
            if p == 5 and e:
                check_wave(w, q, e)
            actual = image_layers(F, p, w, q, e)
            same(actual, layers, "direct image filtration")
            layers = actual
        length += sum(layers)
        cropped += sum(layers[:d])
        excess += sum(layers[d:])
        weighted_energy += sum((2*i+1)*x for i, x in enumerate(layers))
        labels.extend((-e, e)*f)
    same(cropped, total-rad, "radical defect")
    same(length, w.degree(), "total length")
    rho = prod((F(q) for q in sorted(set(factors))), start=F(1))
    check_nilradical(F, p, a*b*c, w, rho, cropped, excess)
    infinity = total-h-1-length
    check(infinity >= 0, "degree cap")
    same(h+excess+infinity, rad-1, "Mason equality with slack")
    check_infinity(F, p, a, b, c, w, h, rad, excess, infinity, detailed)
    if detailed:
        r, h2, h4 = measure(tuple(labels))
        same(h2, 2*weighted_energy, "layer energy")
        same(r, 2*sum(len(q)-1 for q in set(roots)), "radical rank")
        check(4*length*length <= r*h2, "positive length bound")
        return (h, rad, excess, infinity, r, h2, h4)
    return h, rad


def check_markings():
    """Enumerate determinant-one bases and read both slacks from the polynomials."""
    for p in (3, 5, 7):
        F = function_field(p)
        counts = {(0, 0): 0, (0, 2): 0, (1, 0): 0, (1, 2): 0}
        for i, j, k, l in product(range(p), repeat=4):
            if (i*l-j*k) % p != 1:
                continue
            a, b = F((k, 0, i)), F((l, 0, j))
            same(a.derivative()*b-a*b.derivative(), F((0, 2)), "fixed W")
            h, rad = triple(F, p, a, b)
            same(h, 2, "quadratic marking")
            total = a.degree()+b.degree()+(a+b).degree()
            pair = 1-total+rad, total-4
            same(pair, (int(k*l*(k+l) % p != 0), 2*int(i*j*(i+j) % p != 0)),
                 "mark directions")
            counts[pair] += 1
        expected = (6, 3*(p-2), 3*(p-2), (p-2)*(p-3))
        same(tuple(counts.values()), tuple((p-1)*x for x in expected), "slack counts")


def check_polynomials():
    F = function_field(5)
    t, one = F((0, 1)), F(1)
    cases = (
        (t**2, one, 2*t, (2, 3, 0, 0, 2, 2, 2)),
        (t**3, one, 3*t**2, (3, 4, 0, 0, 2, 8, 32)),
        ((t**2+2)**2, one, 4*t*(t**2+2), (4, 5, 0, 0, 6, 6, 6)),
        (t**5, t+1, -t**5, (5, 7, 1, 0, 2, 50, 1250)),
        (t**2+1, one, 2*t, (2, 4, 1, 0, 2, 2, 2)),
        (t**5+t, one, one, (5, 10, 0, 4, 0, 0, 0)),
    )
    for a, b, w, expected in cases:
        same(a.derivative()*b-a*b.derivative(), w, "Wronskian")
        result = triple(F, 5, a, b, True)
        same(result, expected, "shared ledger")
        print("F5 h,rad,finite,infinity,rank,H2,H4 =", result)
    # Another marking of the wild row's affine square. One Frobenius misses a layer.
    a = -t**6
    same(a.derivative(), -t**5, "unchanged W at depth five")
    same(triple(F, 5, a, one, True), (6, 7, 0, 0, 2, 50, 1250), "new marking")
    g = a * (a+one)
    nullities = tuple(g.degree() - rank(residue_rows(F, one, t**power, g.degree(), g), 5)
                      for power in (5, 25))
    same(nullities, (4, 5), "one Frobenius is insufficient")
    for a, b, w, coprime, gap in ((t**5, one, F(0), True, 4), (t**2, t, t**2, False, 1)):
        same(a.derivative()*b-a*b.derivative(), w, "excluded W")
        same(a.coprime(b), coprime, "excluded coprimality")
        rad = sum(len(q)-1 for q in set((a*b*(a+b)).factors()))
        same(max(x.degree() for x in (a, b, a+b)) - (rad-1), gap, "excluded Mason")
    binary = function_field(2)
    u = binary((0, 1))
    same(triple(binary, 2, u**3, binary(1), True), (3, 4, 0, 0, 2, 8, 32),
         "characteristic two")
    check_markings()
    counts = []
    for p in (2, 3, 5):
        field = function_field(p)
        choices = [field(low+(1,)) for degree in range(3)
                   for low in product(range(p), repeat=degree)]
        count = 0
        for a, b in product(choices, repeat=2):
            if a+b and a.coprime(b) and a.derivative()*b != a*b.derivative():
                triple(field, p, a, b)
                count += 1
        counts.append(count)
    check(all(counts), "empty polynomial sweep")
    print("monic ordered pairs through degree two, p=2,3,5 =", tuple(counts))


def jets(a, b):
    def d(i, j):
        return sum(x >= i and y >= j for x, y in zip(a, b))
    out = []
    for i in range(max(a)+1):
        for j in range(max(b)+1):
            m = d(i, j) - d(i+1, j) - d(i, j+1) + d(i+1, j+1)
            check(m >= 0, "negative mixed difference")
            out.extend([j-i]*m)
    return tuple(sorted(out))


def check_jets():
    flags = ((0, 0), (1, 1), (0, 2), (0, 0))
    cuts = (1, 2, 4)
    types = ((1, 1), (-1, 1), (-2, 0))

    def flag(x):
        return flags[sum(x > c for c in cuts)]

    for t in (Q(5, 4), Q(3, 2), Q(19, 10)):
        ends = sorted({Q(0), Q(12), *(Q(x) for x in cuts), *(t*x for x in cuts)})
        for lo, hi in zip(ends, ends[1:]):
            for x in ((lo+hi)/2, hi):
                crossed = [i for i, c in enumerate(cuts) if c < x <= t*c]
                check(len(crossed) <= 1, "overlapping legs")
                prev, now = flag(x/t), flag(x)
                if crossed:
                    same(jets(prev, now), types[crossed[0]], "leg type")
                else:
                    same(prev, now, "off-leg invariance")
    for e in range(6):
        same(jets((e, e), (0, 2*e)), (-e, e), "Rees orientation")
    same((rank(((1, 0), (1, 0))), rank(((1, 0), (0, 1)))), (1, 2),
         "local rank loses joint kernel")



def v3(x):
    check(x, "valuation of zero")
    def power(n):
        k = 0
        while n % 3 == 0:
            n //= 3
            k += 1
        return k
    x = Q(x)
    return power(x.numerator) - power(x.denominator)


def check_drops():
    check_transport(Q(3), v3, 1, Q(3))
    check_transport(Q(9), v3, 2, Q(3))
    # Minimal rank-one models. A scalar pairing is c times ordinary product.
    def axioms(paths, label, c):
        l, m, n, t = paths
        a1 = label == v3(l)
        a2 = m*l == t*n and all(v3(x) == 0 for x in paths)
        return a1, a2, c == 1

    identity = (1, 1, 1, 1)
    same(axioms(identity, Q(1, 2), 1), (False, True, True), "A1 drop")
    same(axioms((3, 1, 1, 1), 1, 1), (True, False, True), "A2 drop")
    same(axioms(identity, 0, -1), (True, True, False), "A3 drop")
    same(3*Q(1, 3), 1, "flat nonunit")
    same(axioms((3, Q(1, 3), 1, 1), 1, 1), (True, False, True), "unit drop")
    l, m = diag((Q(1, 3), 3)), diag((3, Q(1, 3)))
    same(mm(m, l), diag((1, 1)), "moving face")
    same(smith(l, v3), (-1, 1), "moving model")
    d = diag((-1, 1))
    half = smul(Q(1, 2), d)
    same((hs(half, half), rank(half)), (Q(1, 2), 2), "fractional clock")
    same((-hs(d, d), hs(d, d)*Q(1, 4)), (-2, Q(1, 2)), "pairing controls")
    check(Q(1, 2)**2 < 1, "scalar A1 counterexample")


def check_trace_and_rank():
    units = [tuple(tuple(int(i == r and j == s) for j in range(2)) for i in range(2))
             for r, s in product(range(2), repeat=2)]
    for u, x, y in product(units, repeat=3):
        same(hs(mm(u, x), y), hs(x, mm(tr(u), y)), "left adjoint")
        same(hs(mm(x, u), y), hs(x, mm(y, tr(u))), "right adjoint")
    for i, x in enumerate(units):
        for j, y in enumerate(units):
            same(hs(x, y), int(i == j), "unit pairing")
    rot = ((0, -1), (1, 0))
    same((trace(mm(rot, rot)), hs(rot, rot)), (-2, 2), "missing adjoint")
    e, f = ((1, 1), (0, 0)), ((0, -1), (0, 1))
    v = ((0,), (1,))
    same(mm(e, e), e, "oblique projector")
    same(mm(f, f), f, "oblique complement")
    x, y = mm(e, v), mm(f, v)
    same((hs(x, x), hs(y, y), hs(v, v)), (1, 2, 1), "oblique defect")
    # A balanced trace need not imply reflection in rank three.
    same(sum((-1, -1, 2)), 0, "balanced triple")
    same(sum(x**3 for x in (-1, -1, 2)), 6, "odd moment")
    for a, primes, expected in (((-2, 2), (2,), (4, 64, 64)),
                                ((2, 3), (2, 3), (6, 144, 169))):
        x = diag(a)
        r = rank(x)
        factor = prod(p**(r-rank(x, p)) for p in primes)
        lhs, rhs = factor**2 * r**r, hs(x, x)**r
        same((factor, lhs, rhs), expected, "congruence")
        check(lhs <= rhs and det(x) % factor == 0, "minor bound")
    check(2**(2*2*2)*2**2 > 8**2, "false precision")
    y = diag((1, 2))
    g = mm(tr(y), y)
    same(Q(hs(y, y)**2, hs(g, g)), Q(25, 17), "strict rank bound")
    # Enumerate integer matrices with all entries in [-2,2].
    counts = [0, 0, 0]
    for entries in product(range(-2, 3), repeat=4):
        x = entries[:2], entries[2:]
        r = rank(x)
        counts[r] += 1
        g = mm(tr(x), x)
        check(hs(x, x) >= r and hs(x, x)**2 <= r*hs(g, g), "grid rank")
        if r == 2:
            f = prod(p**(r-rank(x, p)) for p in (2, 3, 5, 7))
            check(det(x) % f == 0 and 4*f*f <= hs(x, x)**2, "grid divisibility")
    same(sum(counts), 625, "matrix count")
    print("integer two-by-two ranks 0,1,2 =", tuple(counts))


def main():
    check_jets()
    check_drops()
    check_trace_and_rank()
    check_polynomials()
    a, b = 1, 8
    c = a+b
    radical = prod(p for p in (2, 3) if a*b*c % p == 0)
    same((c, radical, a*b*c // radical), (9, 6, 12), "integer obstruction")
    check(a*b*c // radical > a*b, "naive absolute value bound")
    print("PASS A1-A3, I-IV, finite comparisons and negative controls")


if __name__ == "__main__":
    main()
