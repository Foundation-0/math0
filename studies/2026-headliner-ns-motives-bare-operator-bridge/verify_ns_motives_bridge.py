"""Exact finite witnesses. No external data, numerical libraries or run logs."""
from fractions import Fraction as Q
from itertools import product
from math import lcm


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def matrix(rows):
    rows = [list(row) for row in rows]
    check(rows and rows[0] and all(len(row) == len(rows[0]) for row in rows),
          "empty or ragged matrix")
    check(all(type(x) in (int, Q) for row in rows for x in row), "inexact input")
    return [list(map(Q, row)) for row in rows]


def tr(a):
    return matrix(zip(*matrix(a)))


def diag(*values):
    return matrix([[x if i == j else 0 for j in range(len(values))]
                   for i, x in enumerate(values)])


def eye(n):
    return diag(*([1] * n))


def dot(x, y):
    check(len(x) == len(y), "dot dimension")
    return sum(a*b for a, b in zip(x, y))


def mul(a, b, *more):
    cols = tr(b)
    out = [[dot(row, col) for col in cols] for row in matrix(a)]
    return mul(out, *more) if more else out


def add(a, b, scale=1):
    check(len(a) == len(b) and len(a[0]) == len(b[0]), "sum dimension")
    return matrix([[x + scale*y for x, y in zip(row, col)] for row, col in zip(a, b)])


def restrict(a, section):
    return mul(tr(section), a, section)


def reduce_rows(a):
    rows = matrix(a)
    pivots = []
    for j in range(len(rows[0])):
        r = len(pivots)
        i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        rows[r] = [x/rows[r][j] for x in rows[r]]
        for k, row in enumerate(rows):
            if k != r:
                rows[k] = [x-row[j]*y for x, y in zip(row, rows[r])]
        pivots.append(j)
    return rows, pivots


def rank(a):
    return len(reduce_rows(a)[1]) if a else 0


def inverse(a):
    n = len(a)
    check(len(a[0]) == n, "nonsquare inverse")
    rows, p = reduce_rows([row + e for row, e in zip(matrix(a), eye(n))])
    check(p == list(range(n)), "singular block")
    return [row[n:] for row in rows]


def determinant(a):
    """Bareiss with positive denominator clearing, row swaps and checked divisions."""
    a = matrix(a)
    n = len(a)
    check(len(a[0]) == n, "nonsquare determinant")
    d = lcm(*(x.denominator for row in a for x in row))
    z = [[x.numerator*(d//x.denominator) for x in row] for row in a]
    sign = previous = 1
    for k in range(n-1):
        i = next((i for i in range(k, n) if z[i][k]), None)
        if i is None:
            return Q(0)
        if i != k:
            sign = -sign
            z[i], z[k] = z[k], z[i]
        pivot = z[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                value = pivot*z[i][j] - z[i][k]*z[k][j]
                z[i][j], rem = divmod(value, previous)
                check(rem == 0, "Bareiss division")
            z[i][k] = 0
        previous = pivot
    return Q(sign*z[-1][-1], d**n)


def leading(a):
    check(a == tr(a), "form must be symmetric")
    return [determinant([row[:k] for row in a[:k]]) for k in range(1, len(a)+1)]


def positive(a):
    return min(leading(a)) > 0


def factorisation():
    # Stabilise the row span, retaining one basis.
    observations = [[1, 0, 0]]
    step = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
    q = observations[:]
    while True:
        new, pivots = reduce_rows(q + mul(q, step))
        if len(pivots) == len(q):
            break
        q = new[:len(pivots)]
    check(q == eye(3)[:2], "observable rank")
    check(rank(observations + mul(observations, step)) == 2, "instantaneous kernel leaks")
    section = tr(q)
    induced = mul(q, step, section)
    check(mul(q, section) == eye(2) and mul(induced, q) == mul(q, step), "descent")
    for read in (observations, [[1, 2, 0]], [[0, 0, 1]]):
        through = mul(read, section, q)
        check((through == read) == (rank(q + read) == 2), "kernel criterion")
    check(mul([[0, 0, 1]], section, q) != [[0, 0, 1]], "hidden readout")
    a = [[2, 0], [0, 1]]
    b = [[2, 1], [0, 1]]
    u, v, w = eye(2), eye(2), [[1, 0]]
    c, d = [[0, 1]], [[0, 1]]
    first = add(mul(b, u), mul(v, a), -1)
    check(first == [[0, 1], [0, 0]], "visible square defect")
    for read in (w, c):
        second = add(mul(read, v), d, -1)
        total = add(mul(read, b, u), mul(d, a), -1)
        check(total == add(mul(read, first), mul(second, a)), "defect composition")
        check((mul(read, first) == [[0, 0]]) == (read == c), "erasure")
    # Synthetic contracts, with a separate state for absent evidence.
    def within(actual, returned, allowance):
        if returned is None:
            return "open"
        if returned == "infinite":
            return "reject"
        return "pass" if abs(returned-actual) <= allowance else "reject"
    radius = Q(1, 64)
    check([within(1, v, radius) for v in (1+radius, 1+2*radius, None)] ==
          ["pass", "reject", "open"], "product contract")
    check(within(0, "infinite", radius) == "reject", "finite range")
    check([lo > 0 for lo in (1-radius, radius-radius, -radius)] ==
          [True, False, False], "strict lower interval")
    print("1  observable rank 2/3, hidden readout rejected, defects composed and erased")


def position(p, q, n):
    """Each list gives spanning rows at successive positive flag levels."""
    left, right = [eye(n)] + p + [[]], [eye(n)] + q + [[]]
    for flag in (left, right):
        for x, y in zip(flag, flag[1:]):
            check(rank(x+y) == rank(x), "nested flag")
    d = [[rank(x) + rank(y) - rank(x+y) for y in right] for x in left]
    out = []
    for i in range(len(left)-1):
        for j in range(len(right)-1):
            count = d[i][j]-d[i+1][j]-d[i][j+1]+d[i+1][j+1]
            check(count >= 0, "negative rectangle")
            out.extend([j-i]*count)
    check(len(out) == n, "flag dimension")
    return sorted(out)


def dilation():
    # Columns of the first three Chebyshev polynomials in the monomial jet.
    change = [[1, 0, -1], [0, 1, 0], [0, 0, 2]]
    inv = inverse(change)
    t = Q(3, 2)
    scale = diag(1, 1/t, 1/(t*t))
    check(mul(scale, diag(1, t, t*t)) == eye(3), "invertible jet dilation")
    flags, converted = [], []
    for projector in (diag(0, 0, 0), diag(0, 1, 0), diag(0, 0, 1), diag(0, 0, 0)):
        check(mul(projector, projector) == projector, "idempotence")
        check(mul(scale, projector) == mul(projector, scale), "stable modes")
        flags.append([tr(projector)])
        converted.append([tr(mul(inv, projector, change))])
    cuts = [1, 2, 4]
    types = [[0, 0, 1], [-1, 0, 1], [-1, 0, 0]]
    for i, j in product(range(4), repeat=2):
        check(position(flags[i], flags[j], 3) == position(converted[i], converted[j], 3),
              "jet basis invariance")

    def level(x):
        return sum(x > a for a in cuts)
    # All boundary points and one witness per complementary interval.
    boundaries = sorted(cuts + [a*t for a in cuts])
    samples = [Q(1, 2), 8] + boundaries
    samples += [Q(x+y, 2) for x, y in zip(boundaries, boundaries[1:])]
    for mu in samples:
        pair = (level(mu/t), level(mu))
        expected = [types[k] for k, a in enumerate(cuts) if a < mu <= t*a]
        check(len(expected) <= 1, "separated cuts")
        check(position(flags[pair[0]], flags[pair[1]], 3) ==
              (expected[0] if expected else [0]*3), "crossing convention")
    check(position([[[1, 8/t, 0]]], [[[1, 8, 0]]], 3) == [-1, 0, 1],
          "a varying line moves away from the cuts")
    high = [0, 0, 0, 1]
    check(high[:3] == [0]*3 and [i*high[i] for i in range(1, 4)] == [0, 0, 3],
          "differentiation does not descend")
    for k in range(1, 6):
        def heat(n):
            return Q(1, 2**(n*k*k))
        check(heat(2)*heat(3) == heat(5) and 0 < heat(1)**2 < 1, "strict loss")
        check(heat(1)*2**(k*k) == 1 and 2**(k*k) > 1, "expansive inverse")
    check(Q(1, 2)*Q(1, 2) != 1 and Q(1, 2)*2 == 1, "evaluation and dual action")
    print("2  jet legs (1,2,4), moving-line defect, strict loss with expansive inverse")


def schur(b, k):
    """Negative first block. Return the stationary section and its form."""
    check(b == tr(b) and 0 < k < len(b), "Schur dimensions")
    h = [row[:k] for row in b[:k]]
    u = [row[k:] for row in b[:k]]
    d = [row[k:] for row in b[k:]]
    check(positive([[-x for x in row] for row in h]), "negative block")
    top = mul(inverse(h), u)
    section = [[-v for v in row] for row in top] + eye(len(d))
    s = add(d, mul(tr(u), top), -1)
    check(mul(b[:k], section) == [[0]*len(d) for _ in range(k)], "orthogonality")
    check(restrict(b, section) == s, "stationary section")
    check(determinant(b) == determinant(h)*determinant(s), "block determinant")
    return section, s


def fixed_slice(a, g, gamma, removed):
    """Columns of removed span the excluded space. Compute its metric complement."""
    check(a == tr(a) and positive(g) and gamma >= 0, "symmetric metric problem")
    n, k = len(a), len(removed[0])
    check(k < n and rank(removed) == k, "independent exclusions")
    eqns = mul(tr(removed), g)
    rows, pivots = reduce_rows(eqns)
    basis = []
    for j in range(n):
        if j not in pivots:
            v = eye(n)[j]
            for i, p in enumerate(pivots):
                v[p] = -rows[i][j]
            basis.append(v)
    z = tr(basis)
    check(rank(z) == n-k and mul(eqns, z) == [[0]*(n-k) for _ in range(k)],
          "complement completeness")
    return z, restrict(add(a, g, -gamma), z)


def positivity():
    a = [[-2, 1, 0], [1, 3, 1], [0, 1, 2]]
    g = eye(3)
    b = add(a, g, -1)
    j, s = schur(b, 1)
    check(j == [[Q(1, 3), 0], [1, 0], [0, 1]] and
          leading(s) == [Q(7, 3), Q(4, 3)], "strict primitive slice")
    # H = -B with an added radical. The primitive space contains the radical.
    h = [[-x for x in row] + [0] for row in b] + [[0]*4]
    check(h[0][0] == 3 and rank(h) == 3, "signature data")
    for lift in ([0, 0], [5, -7]):
        primitive = j + [lift]
        check(mul(h[:1], primitive) == [[0, 0]] and
              restrict(h, primitive) == [[-x for x in row] for row in s],
              "primitive pairing modulo radical")
    check(not positive(b) and b[0][0] < 0, "missing negative mode")
    for t, sign in ((0, 1), (Q(1, 4), 1), (Q(1, 3), 0), (Q(1, 2), -1)):
        normal = [[1], [t], [0]]
        check(restrict(a, normal)[0][0] < 0, "direction is still negative")
        z, f = fixed_slice(a, g, 1, normal)
        check(z == [[-t, 0], [1, 0], [0, 1]], "tilted Euclidean slice")
        delta = (1-3*t)*(1+t)
        check(f == [[2-2*t-3*t*t, 1], [1, 1]] and determinant(f) == delta,
              "tilt determinant")
        check((delta > 0)-(delta < 0) == sign and positive(f) == (sign > 0),
              "strict boundary")
        check(restrict(f, [[1], [-1]]) == [[delta]], "explicit adverse direction")
        check(positive(s) and f != s, "distinct complements")

    # Trace space with weights (3,-1,-1), plus a primitive summand.
    weights = diag(3, -1, -1)
    unit = [[1], [1], [1]]
    neg = [[0, 2], [1, 3], [-1, 3]]
    check(restrict(weights, unit) == [[1]] and mul(tr(unit), weights, neg) == [[0, 0]]
          and restrict(weights, neg) == diag(-2, -6), "trace space")
    whole = [r+[0, 0] for r in weights] + [[0]*3+r for r in s]
    split = [r+[0, 0] for r in neg] + [[0, 0]+r for r in eye(2)]
    check(schur(restrict(whole, split), 2)[1] == s, "primitive after removing trace")
    check(restrict(whole, tr(eye(5)[3:])) == s, "whole trace complement")

    # Coupled two-pivot case, with a nontrivial metric and shift.
    h = [[-2, 1], [1, -3]]
    x = [[Q(1, 2), 0, -1], [2, Q(1, 3), 0]]
    target = [[2, 1, 0], [1, 2, 1], [0, 1, Q(3, 2)]]
    u = mul(h, x)
    d = add(target, restrict(h, x))
    b5 = [r+c for r, c in zip(h, u)] + [r+c for r, c in zip(tr(u), d)]
    j5, s5 = schur(b5, 2)
    check(s5 == target and leading(s5) == [2, 3, Q(5, 2)], "two pivots")
    check(not positive(schur(b5, 1)[1]), "one negative mode survives")
    shear = [r+c for r, c in zip(eye(2), x)] + [[0, 0]+r for r in eye(3)]
    g5 = mul(tr(shear), shear)
    z, f = fixed_slice(add(b5, g5, Q(2, 3)), g5, Q(2, 3), tr(eye(5)[:2]))
    check(z == j5 and f == s5, "metric and stationary sections coincide here")
    check(determinant([[0, 1], [1, 0]]) == -1 and determinant([[0, 1], [0, 0]]) == 0,
          "swap and singular branches")
    print("3  primitive minors 7/3,4/3, strict tilt t=1/4, null 1/3, failure 1/2, two pivots")


def direct(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return [[a*e, b*g], [a*f, b*h], [c*e, d*g], [c*f, d*h]]


def seven(x, y):
    a, b, c, d = x
    e, f, g, h = y
    m1 = (a+d)*(e+h)
    m2 = (c+d)*e
    m3 = a*(f-h)
    m4 = d*(g-e)
    m5 = (a+b)*h
    m6 = (c-a)*(e+f)
    m7 = (b-d)*(g+h)
    return [[m1, m4, -m5, m7], [m3, m5], [m2, m4], [m1, -m2, m3, m6]]


def sheared(x, y, n):
    a, b, c, d = x
    e, f, g, h = y
    return seven((a, b+n*a, c, d+n*c), (e-n*g, f-n*h, g, h))


def bilinear():
    basis = eye(4)
    for i, j in product(range(4), repeat=2):
        x, y = basis[i], basis[j]
        target = [int(i//2 == k//2 and i % 2 == j//2 and j % 2 == k % 2)
                  for k in range(4)]
        for scheme in (direct(x, y), seven(x, y), sheared(x, y, 9)):
            check([sum(row) for row in scheme] == target, "tensor coefficients")
    # For fixed output, one nonzero product term has rectangular support
    # on pairs of matrix units. At zero direct budget every term must vanish
    # under independently variable errors. Exhaust all nonempty support pairs.
    supports = [tuple(i for i in range(4) if mask & (1 << i)) for mask in range(1, 16)]
    legal = {}
    for out in range(4):
        allowed = {(2*(out//2)+j, 2*j+out%2) for j in range(2)}
        legal[out] = {(left, right) for left, right in product(supports, repeat=2)
                      if set(product(left, right)) <= allowed}
        check(legal[out] == {((i,), (j,)) for i, j in allowed}, "only aligned singletons")
    check(len(set().union(*legal.values())) == 8, "eight distinct supports required")
    for method, zero_safe in ((direct, True), (seven, False)):
        safe = all(not any(terms) for x, y in product(basis, repeat=2)
                   for terms, own in zip(method(x, y), direct(x, y)) if not any(own))
        check(safe == zero_safe, "independent errors at zero direct budget")
    corners = list(product((-1, 1), repeat=4))
    for method, expected, sharp in ((direct, [2]*4, [2]*4),
                                    (seven, [12, 4, 4, 12], [8, 4, 4, 8])):
        # For each output separately, each summand uses a different product.
        # Each term is bilinear with maximum magnitude at a vertex.
        # The sum of magnitudes is convex in each input separately.
        rows = [method(x, y) for x, y in product(corners, repeat=2)]
        for i in range(4):
            values = [r[i] for r in rows]
            loose = sum(max(map(abs, col)) for col in zip(*values))
            exact = max(sum(map(abs, row)) for row in values)
            check((loose, exact) == (expected[i], sharp[i]), "rounding envelope")
    # The two nonzero terms in row 11 cancel exactly. Relative perturbations
    # on the products alone suffice to violate a bound based on direct terms.
    x, y = (1, -1, 1, 1), (1, 1, 1, 1)
    row = seven(x, y)[0]
    u = Q(1, 2**53)
    check(row == [4, 0, 0, -4] and sum(row) == 0 and
          row[0]*(1+u) + row[3]*(1-u) == 8*u, "sharp cancellation")
    x = (0, 0, 1, 0)
    for n in (1, 2, 9):
        row = sheared(x, x, n)[0]
        check(sum(row) == 0 and sum(map(abs, row)) == 2*n*(n+1),
              "same product count with growing amplification")
        check(direct(x, x)[0] == [0, 0], "zero direct budget")

    # Example of a discrete quadratic contraction, v_i D_i v_j.
    # Each output is a diagonal evaluation of a bilinear polynomial.
    gradients = [[[-1, 2], [3, 0]], [[1, -1], [0, 1]]]
    v = [Q(3, 4), -Q(1, 2)]
    def transport(w, z):
        return [sum(w[i]*dot(gradients[i][j], z) for i in range(2)) for j in range(2)]
    check(transport(v, v) == [Q(-31, 16), Q(31, 16)], "quadratic contraction")
    check(transport([2*r for r in v], v) == [2*r for r in transport(v, v)],
          "first slot scaling")
    print("4  product envelopes 2 vs 12, sharp 2 vs 8, seven-term shear at 9 gives 180")


def signed(x, bits):
    half = 2**(bits-1)
    return (x+half) % (2*half)-half


def split_dot(x, y, radix, digits, small, wide):
    check(len(x) == len(y) and radix > 1 and digits > 0, "split parameters")
    bound = radix**digits - 1
    check(all(type(v) is int and abs(v) <= bound for v in x+y), "digit range")
    check(len(x)*(radix-1)**2 < 2**(small-1), "digit dot overflow")
    check(len(x)*bound**2 < 2**(wide-1), "recombination overflow")

    def digit(v, i):
        return (1 if v >= 0 else -1)*((abs(v)//radix**i) % radix)
    acc = 0
    for i, j in product(range(digits), repeat=2):
        partial = 0
        for a, b in zip(x, y):
            partial += digit(a, i)*digit(b, j)
            check(signed(partial, small) == partial, "small partial")
        acc += partial*radix**(i+j)
        check(signed(acc, wide) == acc, "wide partial")
    check(acc == dot(x, y), "integer reconstruction")
    return Q(acc, radix**(2*digits))


def splitting():
    x, y = [13, -15], [-9, 14]
    check(split_dot(x, y, 4, 2, 6, 10) == Q(-327, 256), "split dot")
    for signs in product((-15, 15), repeat=4):
        split_dot(list(signs[:2]), list(signs[2:]), 4, 2, 6, 10)
    for small, wide, reason in ((5, 10, "digit dot overflow"), (6, 9, "recombination overflow")):
        try:
            split_dot([15, 15], [15, 15], 4, 2, small, wide)
        except ArithmeticError as exc:
            check(str(exc) == reason, "wrong rejected precondition")
        else:
            check(False, "unsafe dot accepted")
    check(signed(18, 5) == -14 and signed(-327, 9) == 185, "under-width collisions")
    print("   signed radix-4 dot -327/256, 6/10 bits safe, 5/9 bits fail")


def horizon():
    m, step = 5, 24
    modulus = 2**m
    check((3*step-8) % modulus == 0, "dyadic shear parameter")
    states = list(product(range(modulus), repeat=2))
    thresholds = []
    for time in range(1, 5):
        shift = (time*step) % modulus
        valuation = max(i for i in range(m+1) if shift % 2**i == 0)
        threshold = m-valuation
        thresholds.append(threshold)
        for bits in range(m+1):
            size = 2**bits
            fibres = {}
            for x, y in states:
                cell = (x, y % size)
                target = ((x+shift*y) % modulus, y % size)
                images = fibres.setdefault(cell, {})
                images[target] = images.get(target, 0) + 1
                if bits >= threshold:
                    check(((target[0]-shift*target[1]) % modulus, target[1]) == cell,
                          "projected inverse")
            count = 2**max(0, threshold-bits)
            check(len(fibres) == modulus*size and all(
                len(z) == count and set(z.values()) == {modulus//(size*count)}
                for z in fibres.values()), "successor count and multiplicity")
            check((shift*size % modulus == 0) == (count == 1), "visible split")
    check(thresholds == [2, 1, 2, 0] and max(thresholds) == 2, "prefix thresholds")
    print("5  dyadic thresholds 2,1,2,0 on 1024 states, path threshold 2")


def finite_witness():
    # Two marked columns in a three-coordinate comparison. The last
    # coordinate is indispensable for this particular span.
    cycles = [[1, 2], [2, 4], [0, 1]]
    difference = [[-2], [1]]
    check(rank(cycles) == 2 and rank(cycles[:2]) == 1 and
          mul(cycles, difference) == [[0], [0], [1]], "invisible combination")
    gram = mul(tr(cycles), cycles)
    left_inverse = mul(inverse(gram), tr(cycles))
    check(mul(left_inverse, cycles) == eye(2), "full observation inverse")
    candidate = [[1], [2], [1]]
    outside = [[1], [3], [1]]
    projection = mul(cycles, left_inverse)
    check(mul(projection, candidate) == candidate and mul(projection, outside) != outside,
          "span membership")

    # Complete square: 2F(x) = (x-1)^2 + (2 eps-1).
    k, lip = Q(1), Q(1)
    def contract(eps, radius):
        check(min(k, lip, radius) > 0 and eps >= 0, "ball parameters")
        into = k*eps + k*lip*radius**2/2 <= radius
        strict = k*lip*radius < 1
        return into, strict

    def f(x, eps):
        return x**2/Q(2)-x+eps

    good, edge, beyond = Q(3, 8), Q(1, 2), Q(5, 8)
    r, outer = Q(1, 2), Q(3, 2)
    check(2*k*k*lip*good < 1 and contract(good, r) == (True, True), "closed ball")
    check(contract(good, Q(1, 4)) == (False, True), "too small")
    check(f(r, good) == f(outer, good) == 0 and contract(good, outer) == (True, False),
          "two fixed points in larger ball")
    check(2*k*k*lip*edge == 1 and contract(edge, 1) == (True, False) and
          f(1, edge) == 0, "double root, loss of strict contraction")
    check(2*k*k*lip*beyond > 1 and contract(beyond, 1) == (False, False) and
          f(1, beyond) == Q(1, 8), "positive minimum, no root")
    # Identity of the two degree-two polynomials checked at three points.
    for eps in (good, edge, beyond):
        for x in (-1, 0, 2):
            check(2*f(x, eps) == (x-1)**2+2*eps-1, "completed square")
    # A projected equation with a perfect solution can hide a constant residual.
    def lifted(x, y):
        return [f(x, good), Q(1)]
    check(lifted(r, 0) == [0, 1] and rank([[r-1, 0], [0, 0]]) == 1, "tail obstruction")
    print("   finite ranks 1 to 2, radius 1/2, double root at threshold, no root beyond")


if __name__ == "__main__":
    factorisation()
    dilation()
    positivity()
    bilinear()
    splitting()
    horizon()
    finite_witness()
    print("PASS  exact finite witnesses only")
