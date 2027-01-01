"""Independent finite tests. No imports from the other verifier or saved outputs.

All polynomials are in ascending order. The empty tuple denotes zero.
Real root counts are obtained before forming any Hermite matrix.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def same(got, expected, label):
    if got != expected:
        raise ArithmeticError(f"{label} expected {expected}, got {got}")


def poly(values):
    a = list(map(Q, values))
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return poly(out)


def differentiate(a):
    return poly(k * a[k] for k in range(1, len(a)))


def rem(a, b):
    require(b, "polynomial division by zero")
    v = list(a)
    while len(v) >= len(b):
        c = Q(v[-1], b[-1])
        for j, y in enumerate(reversed(b), 1):
            v[-j] -= y * c
        while v and v[-1] == 0:
            v.pop()
    return tuple(v)


def sturm_layers(f):
    """Distinct real counts for f, gcd(f,f'), ... . Sum for multiplicity."""
    p = poly(f)
    require(p, "zero polynomial")
    layers = []
    while len(p) > 1:
        chain = [p, differentiate(p)]
        while True:
            r = rem(chain[-2], chain[-1])
            if not r:
                break
            chain.append(tuple(-c for c in r))

        def variation(side):
            signs = [g[-1] * side ** (len(g)-1) > 0 for g in chain]
            return sum(x != y for x, y in zip(signs, signs[1:]))

        layers.append(variation(-1) - variation(1))
        p = chain[-1]
    return tuple(layers)


def traces(f, last, element=(0, 1)):
    """Trace of multiplication by element**n on Q[x]/(f), even at collisions."""
    p = poly(f)
    d = len(p) - 1
    require(d > 0 and last >= 0, "invalid quotient")
    # The x^j column of multiplication by u is (x^j u) mod p.
    # Precompute the trace functional on the power basis.
    diagonal = [Q(0)] * d
    power = (Q(1),)
    for k in range(2*d-1):
        for i, coeff in enumerate(power):
            if 0 <= k-i < d:
                diagonal[k-i] += coeff
        power = rem((Q(0),) + power, p)
    power = (Q(1),)
    element = rem(poly(element), p)
    result = []
    for _ in range(last+1):
        result.append(sum((x*y for x, y in zip(power, diagonal)), Q(0)))
        power = rem(times(power, element), p)
    same(result[0], d, "trace of identity")
    return tuple(result)


def det(matrix):
    """Leibniz sum, collecting permutations with the same used columns."""
    terms = {0: Q(1)}
    for row in matrix:
        nxt = {}
        for mask, partial in terms.items():
            for j, entry in enumerate(row):
                if not entry or mask & (1 << j):
                    continue
                dst = mask | (1 << j)
                sign = (-1) ** (mask >> (j+1)).bit_count()
                nxt[dst] = nxt.get(dst, 0) + sign * partial * entry
        terms = nxt
    return terms.get((1 << len(matrix))-1, Q(0))


def minors(matrix):
    out = {}
    for bits in range(1, 1 << len(matrix)):
        sub = tuple(i for i in range(len(matrix)) if bits & (1 << i))
        out[sub] = det([[matrix[i][j] for j in sub] for i in sub])
    return out


def sylvester_disc(f):
    """Discriminant via the resultant of f and its derivative."""
    d = len(f)-1
    matrix = []
    for g, count in ((f, d-1), (differentiate(f), d)):
        for i in range(count):
            matrix.append([0]*i + list(reversed(g)) + [0]*(count-i-1))
    return (-1)**(d*(d-1)//2) * Q(det(matrix), f[-1])


def bezout(f, moments):
    """Divide p(X)p'(Y)-p'(X)p(Y) by X-Y, with p monic."""
    d = len(f)-1
    p = tuple(Q(x, f[-1]) for x in f)
    dp = differentiate(p) + (Q(0),)
    numerator = [[x*dy-dx*y for y, dy in zip(p, dp)] for x, dx in zip(p, dp)]
    b = [[Q(0)]*d for _ in range(d)]
    for i in range(d, 0, -1):
        for j in range(d):
            b[i-1][j] = numerator[i][j]
            numerator[i-1][j+1] += b[i-1][j]
        require(numerator[i][-1] == 0, "Bezout degree in Y")
    require(not any(numerator[0]), "Bezout remainder")
    # Row i of the congruence has entries p_(i+1+k) in column k,
    # coming from the coefficient of X^i in p(X)/(X-r).
    for i in range(d):
        for j in range(d):
            entry = sum(x*y*moments[k+l] for k, x in enumerate(p[i+1:])
                        for l, y in enumerate(p[j+1:]))
            same(b[i][j], entry, "Bezout congruence")
    return b


def root_test(f, expected, label):
    """Cross-check independent Sturm counts with every principal minor."""
    p = poly(f)
    d = len(p)-1
    layers = sturm_layers(p)
    same(layers, expected, label)
    s = traces(p, 2*d-2)
    m = minors([s[i:i+d] for i in range(d)])
    same(all(v >= 0 for v in m.values()), sum(layers) == d, label+" PSD")
    same(all(v > 0 for v in m.values()), layers == (d,), label+" PD")
    if sum(layers) == d:
        rank = max(len(idx) for idx, value in m.items() if value)
        same(rank, layers[0], label+" hyperbolic rank")
    b = minors(bezout(p, s))
    same(all(v >= 0 for v in b.values()), sum(layers) == d, label+" Bezout PSD")
    same(all(v > 0 for v in b.values()), layers == (d,), label+" Bezout PD")
    same(b[tuple(range(d))], m[tuple(range(d))], label+" Bezout determinant")
    disc = sylvester_disc(p)
    same(m[tuple(range(d))]*p[-1]**(2*d-2), disc, label+" discriminant")
    return m


def jensen(a, d, offset=0):
    require(1 <= d < len(a)-offset and offset >= 0, "invalid Jensen window")
    return poly(comb(d, j)*a[offset+j] for j in range(d+1))


def edge_tests():
    repeated = root_test(jensen([1]*5, 4), (1, 1, 1, 1), "fourfold root")
    require(all(v == 0 for s, v in repeated.items() if len(s) > 1), "rank one")
    # (x+1)^4+1 has positive coefficients and passes all weak leading tests.
    bad = root_test(jensen([2, 1, 1, 1, 1], 4), (0,), "leading-only trap")
    same([bad[tuple(range(i))] for i in range(1, 5)], [4, 0, 0, 256],
         "leading minors")
    same(bad[0, 2], -16, "nonleading negative minor")
    mixed = times(times((1, 1), (1, 1)), times((1, 0, 1), (1, 0, 1)))
    root_test(mixed, (1, 1), "repeated nonreal pair")


def field(e):
    """Tiny fields over F5, represented by coefficient vectors."""
    modulus = {1: (0, 1), 2: (-2, 0, 1), 3: (1, 1, 0, 1),
               4: (-2, 0, 0, 0, 1)}[e]
    vectors = list(product(range(5), repeat=e))

    def reduce5(v, h):
        deg = len(h)-1
        while len(v) > deg:
            lead = v.pop()
            for i, c in enumerate(h[:-1]):
                v[len(v)-deg+i] -= lead*c
        return tuple(x % 5 for x in v)

    # Every reducible modulus has a monic factor of degree <= e//2.
    for d in range(1, e//2 + 1):
        for a in product(range(5), repeat=d):
            require(any(reduce5(list(modulus), a+(1,))), "reducible modulus")

    def mul(x, y):
        v = [0]*(2*e-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                v[i+j] += a*b
        return reduce5(v, modulus)

    def at(f, x):
        v = vectors[0]
        for c in reversed(f):
            y = mul(v, x)
            v = ((y[0]+c) % 5,) + y[1:]
        return v

    return vectors, mul, at


def point_count(f, e):
    elements, mul, at = field(e)
    squares = {}
    for y in elements:
        v = mul(y, y)
        squares[v] = squares.get(v, 0) + 1
    derivative = [k*f[k] for k in range(1, len(f))]
    total = 1  # One point at infinity in the smooth odd-degree model.
    for x in elements:
        value = at(f, x)
        require(any(value) or any(at(derivative, x)), "multiple branch point")
        total += squares.get(value, 0)
    return total, sum(1 for x in elements if not any(at(f, x)))


def census(p, branch):
    """Count monics coprime to f by excluding closed branch points."""
    divisors = {}
    units = [1]
    for k, count in enumerate(branch, 1):
        new = count - sum(j*b for j, b in divisors.items() if k % j == 0)
        b, residue = divmod(new, k)
        require(b >= 0 and residue == 0, "branch count")
        divisors[k] = b
        for _ in range(b):
            units = times(units, [1]+[0]*(k-1)+[-1])
    coprime = times(units, [5**j for j in range(len(p))])
    hits = []
    for j, c in enumerate(p):
        plus, parity = divmod(coprime[j]+c, 2)
        require(parity == 0, "character parity")
        hits.append((plus, 5**j-coprime[j], plus-c))
    target = [(1, 0, 0), (4, 0, 1), (15, 0, 10)] if len(p) == 3 else [
        (1, 0, 0), (3, 0, 2), (14, 1, 10), (62, 6, 57), (310, 30, 285)]
    same(hits, target, "quadratic character census")


def curve(f, expected):
    """Reconstruct the numerator through 2g using counts of closed points."""
    m = len(f)-2
    counts, branch = zip(*(point_count(f, e) for e in range(1, m+1)))
    closed = {}
    zeta = (1,)
    for e, count in enumerate(counts, 1):
        rest = count - sum(k*b for k, b in closed.items() if e % k == 0)
        b, residue = divmod(rest, e)
        require(b >= 0 and residue == 0, "closed point count")
        closed[e] = b
        local = [0]*(m+1)
        local[0] = 1
        for i in range(1, m//e + 1):
            local[i*e] = comb(b+i-1, i)
        zeta = times(zeta, local)[:m+1]
    p = times(zeta, (1, -6, 5))[:m+1]
    same(p, expected, "numerator from point counts")
    census(p, branch)
    print("F5 curve", m//2, "counts", *counts, "P", *p)
    return p


def quadratic_sum(a, q, k):
    """Sum of k-th powers for roots (a +/- sqrt(a^2-4q))/2."""
    return Q(2, 2**k) * sum(comb(k, 2*j)*a**(k-2*j)*(a*a-4*q)**j
                           for j in range(k//2+1))


def gram(f, q, s):
    """Evaluate Tr(x^i y^j) directly in the quotient, with xy=q."""
    y = tuple(-Q(q*a, f[0]) for a in f[1:])
    same(rem(times((0, 1), y), f), (q,), "reciprocal element")
    w = []
    for i in range(len(f)):
        v = rem(poly([0]*i+[1]), f)
        row = []
        for j in range(len(f)):
            row.append(sum(a*b for a, b in zip(v, s)))
            same(row[-1], q**min(i, j)*s[abs(i-j)], "Toeplitz scaling")
            v = rem(times(v, y), f)
        w.append(row)
    return w


def interval_test(p, q):
    """Extract R from T^g R(1/T+qT) by peeling off its top terms."""
    g = (len(p)-1)//2
    residual = list(p)
    r = [0]*(g+1)
    for k in reversed(range(g+1)):
        r[k] = residual[g-k]
        for j in range(k+1):
            residual[g-k+2*j] -= r[k]*comb(k, j)*q**j
    require(not any(residual), "trace polynomial")
    u = traces(r, 2*g)
    h = [u[i:i+g] for i in range(g)]
    local = [[4*q*u[i+j]-u[i+j+2] for j in range(g)] for i in range(g)]
    real = sum(sturm_layers(r)) == g
    same(min(minors(h).values()) >= 0, real, "trace nodes real")
    return min(minors(local).values()) >= 0 and real


def li_and_weil(p, q, moment, end):
    """Compare the quotient traces with a second spectral formula at every n."""
    m = len(p)-1
    require(p[0] == 1 and m % 2 == 0 and q > 1, "normalization")
    # q^g T^m P(1/(qT)) = P(T).
    same(tuple(p[m-i]*q**i for i in range(m+1)),
         tuple(c*q**(m//2) for c in p), "functional equation")
    f = p[::-1]
    s = tuple(moment(k) for k in range(max(m, 2*end)+1))
    same(traces(f, len(s)-1), s, "reciprocal-root moments")
    powers = traces(f, end, (0, 0, Q(1, q)))
    li = tuple(m-a for a in powers[1:])
    same(li, tuple(m-Q(s[2*k], q**k) for k in range(1, end+1)), "Li normalization")
    w = minors(gram(f, q, s))
    same(all(x >= 0 for idx, x in w.items() if idx[-1] < m),
         interval_test(p, q), "finite Gram and interval equivalence")
    return li, s, w


def check_curves():
    try:
        li_and_weil((1, 3, 4), 5, lambda k: 0, 1)
    except ArithmeticError as error:
        require(str(error).startswith("functional equation"), "incorrect rejection")
    else:
        raise ArithmeticError("accepted a nonreciprocal polynomial")
    e = curve((1, 1, 0, 1), (1, 3, 5))
    h = curve((1, 1, 0, 1, 0, 1), (1, 1, 4, 5, 25))
    elliptic = (11, 99, 176, 99, 9251, 57024, 55451, 237699)
    genus_two = (27, 163, 192, 2403, 15027, 64768, 364587, 689283)
    fixtures = [
        (e, (-3,), elliptic, (2, 11)),
        (h, (-3, 2), genus_two, (4, 79, 6750, 2750000)),
        (times(e, e), (-3, -3), tuple(2*k for k in elliptic), (4, 44)),
    ]
    bounds = (Q(385, 62), Q(2609375, 43307231), Q(22560, 71))
    for (p, factors, target, prefix), bound in zip(fixtures, bounds):
        factored = (1,)
        for a in factors:
            require(a*a < 20, "non-Weil quadratic")
            factored = times(factored, (1, -a, 5))
        same(factored, p, "Weil factors")

        def moment(k):
            return sum(quadratic_sum(a, 5, k) for a in factors)

        li, s, minors_w = li_and_weil(p, 5, moment, len(target))
        same(tuple(x*5**k for k, x in enumerate(li, 1)), target, "curve Li")
        require(min(li) >= 0, "curve Li sign")
        same(tuple(minors_w[tuple(range(k))] for k in range(1, len(p)+1)),
             prefix + (0,)*(len(p)-len(prefix)), "W leading minors")
        require(all(v >= 0 and (len(idx) <= len(prefix) or v == 0)
                  for idx, v in minors_w.items()), "W PSD and rank")
        rank = len(prefix)
        trace = sum(v for idx, v in minors_w.items() if len(idx) == 1)
        top = sum(v for idx, v in minors_w.items() if len(idx) == rank)
        same(top/trace**(rank-1), bound, "nonzero spectrum lower bound")
        print("curve trace factors", *factors, "Li", *li, "rank", rank, "bound", bound)
        if p == e:
            same(s[1], -3, "raw rho=T at n=1")
            same(traces(e, 1)[1], Q(-3, 5), "raw rho=alpha at n=1")
            # With z=alpha^2/q, rho and 1-rho sum to one on this pair.
            same(li[0], Q(11, 5), "correct Li at n=1")
            require(li[0] != 1, "rho substituted for reciprocal rho")


def cosine(k, c):
    """Real part of (c + i sqrt(1-c^2))^k, without complex arithmetic."""
    return sum(comb(k, 2*j)*c**(k-2*j)*(c*c-1)**j for j in range(k//2+1))


def split_test(r, c, mask, n_star, lag, first_set, expected_det):
    # Group the factors by angle and multiply the two conjugate quadratics.
    require(type(r) in (int, Q) and type(c) in (int, Q), "exact parameters")
    r, c = Q(r), Q(c)
    b = r + 1/r
    if c == 1:
        p = poly((1, -2*b, 4))
    else:
        p = poly((1, -4*c*b, 4*b*b+16*c*c-8, -16*c*b, 16))
    if mask:
        p = times(p, (1, 0, 4))
    m = len(p)-1

    def moment(k):
        base = (2*r)**k + (2/r)**k
        if c != 1:
            base *= 2*cosine(k, c)
        return base + (2*(-4)**(k//2) if mask and k % 2 == 0 else 0)

    li, s, w = li_and_weil(p, 4, moment, max(20, n_star or 0))
    same(next((i for i, x in enumerate(li, 1) if x < 0), None), n_star, "n*")
    # Check every lag through the witness, including negative correlations.
    # Translating (0,k) to (i,i+k) multiplies the determinant by 4^(2i).
    two = [det(((m, s[k]), (s[k], m*4**k))) for k in range(1, len(s))]
    same(next((k for k, x in enumerate(two, 1) if x < 0), None), lag, "bad lag")
    bad = [idx for idx, x in w.items() if x < 0]
    earliest = min(bad, key=lambda idx: (idx[-1], len(idx), idx), default=None)
    same(earliest, first_set, "first failing truncation, order and index")
    if r == 1:
        require(all(x >= 0 for x in li), "on-circle signs")
        same(max(len(idx) for idx, x in w.items() if x), 2 if c != 1 else 1,
             "repeated on-circle rank")
        if c == 1:
            require(not any(li), "z=1 contributes zero")
    else:
        same(w[earliest], expected_det, "negative principal value")
        same([idx for idx in bad if idx[-1] == earliest[-1]], [earliest],
             "unique negative at first truncation")
        same(min(x for idx, x in w.items() if idx[-1] <= earliest[-1]), expected_det,
             "least value at first failure")
        require(two[lag-1] < 0 and m > 0, "global minimum bad order two")
        require(two[2*n_star-1] < 0, "negative Li forces negative doubled lag")
    print("split", r, "cos", c, "mask", int(mask), "n*", n_star,
          "first W", earliest, "lag", lag)
    if n_star:
        print("witness", li[n_star-1], "lag determinant", two[lag-1])


def check_splits():
    r = Q(11, 10)
    c = Q(3, 5)
    split_test(Q(1), c, False, None, None, None, None)
    split_test(Q(1), Q(1), False, None, None, None, None)
    split_test(r, Q(1), False, 1, 1, (0, 1), Q(-441, 3025))
    split_test(r, c, False, 7, 7, (0, 1, 2), Q(-351100689408, 5719140625))
    split_test(Q(101, 100), c, False, 17, 17, (0, 1, 2),
               Q(-16881600660838848, 25405371337890625))
    split_test(r, c, True, 10, 10, (0, 1, 2, 3, 4),
               Q(-243927884650424123794633261056, 19155446635260009765625))
    # Equality of n* and the first bad lag is accidental.
    split_test(Q(6, 5), Q(4, 5), False, 5, 4, (0, 1, 2), Q(-244346432, 3515625))
    z = r*r
    rho = 1/(1-z)
    reflected = 1/(1-1/z)
    same(reflected, 1-rho, "reflection in the auxiliary coordinate")
    for n in range(1, 9):
        correct = 2-z**n-z**(-n)
        same(sum(1-(1-1/x)**n for x in (rho, reflected)), correct, "rho formula")
        if n == 1:
            same(sum(1-(1-x)**n for x in (rho, reflected)), 1, "wrong formula")
            require(correct < 0, "wrong formula changes sign")


def bernoulli_proxy():
    # Invert (exp(x)-1)/x as a formal series to order ten.
    inverse = [Q(1)]
    for k in range(1, 11):
        inverse.append(-sum(inverse[k-j]/factorial(j+1) for j in range(1, k+1)))
    values = tuple(abs(inverse[k]) for k in range(2, 11, 2))
    same(values, tuple(Q(1, n) for n in (12, 720, 30240, 1209600, 47900160)),
         "normalized Bernoulli coefficients")
    return values


def euler(s):
    return Q(1) / ((1-Q(2)**(-s))*(1-Q(3)**(-s)))


def finite_series(s):
    return sum(Q(1, k**s) for k in (1, 2, 3, 6))


def box_test(seed, radius):
    # For each node J is affine on the whole box, so corners give exact extrema.
    nodes = (Q(-4), Q(-1), Q(-1, 4), Q(0))
    corners = [tuple(x+u*radius for x, u in zip(seed, signs))
               for signs in product((-1, 1), repeat=5)]

    def values(row):
        coeffs = jensen(row, 4)
        return tuple(sum(v*x**i for i, v in enumerate(coeffs)) for x in nodes)

    require(all(min(a) > 0 for a in corners), "positive endpoints")
    table = list(map(values, corners))
    same((max(row[0] for row in table), min(row[1] for row in table),
          max(row[2] for row in table), min(row[3] for row in table)),
         (Q(-127, 16), 0, Q(-127, 4096), Q(15, 16)), "radius extrema")
    touching = [a for a, row in zip(corners, table) if row[1] == 0]
    same(touching, [tuple(Q(x, 16) for x in (15, 33, 39, 33, 15))],
         "unique contact corner")
    same(jensen(touching[0], 4), times((1, 2, 1), (Q(15, 16), Q(102, 16), Q(15, 16))),
         "double root on boundary")
    # J_t(x)/x^2 = y^2+8y+13-t(y-2)^2 with y=x+1/x. Verify both
    # affine coefficients after clearing denominators.
    same(jensen(seed, 4), (1, 8, 15, 8, 1), "reciprocal quartic")
    same(jensen((-1, 1, -1, 1, -1), 4), tuple(-x for x in times((1,-2,1), (1,-2,1))),
         "exit direction")
    same(1-16*radius, 0, "crossing at y=-2")
    same(2**2+8*2+13, 33, "positive at y=2")


def check_jensen():
    seed = (1, 2, Q(5, 2), 2, 1)
    box_test(seed, Q(1, 16))

    def shifted(t):
        return tuple(x-(-1)**j*t for j, x in enumerate(seed))

    counter = (11, 25, 29, 25, 11)
    same(tuple(12*x for x in shifted(Q(1, 12))), counter, "scaled exit")
    strict = [(2,)]*3 + [(3,)]*2
    moments = [(0,)]*3 + [(1,)]*2 + [(0,)]
    windows = [(d, k) for d in (2, 3, 4) for k in range(5-d)]
    fixtures = [
        ("center", seed, strict + [(4,)]),
        ("contact", shifted(Q(1, 16)), strict + [(3, 1)]),
        ("exit", counter, strict + [(2,)]),
        ("constant", (1,)*5, [(1,)*d for d, k in windows]),
        ("Bernoulli", bernoulli_proxy(), moments),
        ("Euler", tuple(euler(s) for s in range(2, 7)), moments),
        ("Dirichlet", tuple(finite_series(s) for s in range(2, 7)), moments),
    ]
    for label, a, expect in fixtures:
        require(len(a) == 5 and min(a) > 0, label+" positive data")
        for k in range(4):
            root_test(jensen(a, 1, k), (1,), f"{label} d=1 n={k}")
        results, discriminants = [], []
        for (d, k), layers in zip(windows, expect):
            m = root_test(jensen(a, d, k), layers, f"{label} d={d} n={k}")
            discriminants.append(m[tuple(range(d))]*a[k+d]**(2*d-2))
            if d == 2:
                gap = a[k+1]**2 - a[k]*a[k+2]
                same(m[0, 1], Q(4*gap, a[k+2]**2), "Turan determinant")
            if label == "exit" and d == 4:
                same(m[0, 1, 2, 3], Q(-1579585536, 161051), "quartic determinant")
                same(m[1, 2, 3], Q(-2759982336, 161051), "negative subminor")
            results.append(f"{layers[0]}/{sum(layers)}")
        if label == "exit":
            same(discriminants, [1224, 864, 1224, 1670868, 1670868, -17375440896],
                 "discriminants in window order")
        if expect == moments:
            require(discriminants[-1] > 0, "quartic determinant trap")
        same(len(results), 6, "all shifts")
        print("Jensen", label, "distinct/total", *results)


def contractions():
    """Form I-A^t A entrywise from the bidiagonal maps."""
    for t, first in [(Q(1, 2), None), (Q(3, 4), 3), (Q(1), 2)]:
        stop, leading = None, []
        for n in range(1, 6):
            cols = [[Q(1, 2) if j == i else t if j == i+1 else 0
                     for i in range(n)] for j in range(n)]
            g = [[int(i == j) - sum(x*y for x, y in zip(u, v))
                  for j, v in enumerate(cols)] for i, u in enumerate(cols)]
            ps = minors(g)
            leading.append(det(g))
            if n == 2:
                same(det(g), Q(9, 16)-t*t, "contraction boundary")
                if t == Q(3, 4):
                    same(min(ps.values()), 0, "singular PSD")
            if min(ps.values()) < 0 and stop is None:
                stop = n
        same(stop, first, "first noncontractive dimension")
        print("shift", t, "defects", *leading)


def check_euler():
    same((euler(2), euler(-1)), (Q(3, 2), Q(1, 2)), "finite reflection test")
    for s in range(2, 7):
        same(finite_series(s), (1+Q(2)**(-s))*(1+Q(3)**(-s)), "finite expansion")
        inverse = 1-Q(1, 2**s)-Q(1, 3**s)+Q(1, 6**s)
        same(inverse*euler(s), 1, "inverse polynomial")
        same(finite_series(s)*euler(2*s), euler(s), "squarefree split")
        require(finite_series(s) < euler(s), "strict tail at positive integers")
    # Only rational sign witnesses here. The analytic continuation and
    # convergence arguments are in the text.
    half = Q(1, 2)
    same(half*(half-1)/2, Q(-1, 8), "finite completion prefactor")
    # Pairing consecutive terms of eta at the midpoint gives positive
    # differences because inversion reverses order on positive square roots.
    for k in range(1, 9):
        require(Q(1, 2*k-1) > Q(1, 2*k), "paired squared eta terms")
    print("Euler 2,-1", euler(2), euler(-1), "NO_FORCED_LINK")


def main():
    edge_tests()
    check_curves()
    check_splits()
    contractions()
    check_jensen()
    check_euler()
    print("PASS independent finite checks")


if __name__ == "__main__":
    main()
