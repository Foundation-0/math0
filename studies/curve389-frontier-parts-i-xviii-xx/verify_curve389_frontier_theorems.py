"""Exact finite witnesses. Run directly with standard Python, including -O or -OO."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod


PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)
counts = Counter()


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)
    counts["positive"] += 1


def null(condition, label):
    """Require an independently predicted failure of a stronger claim."""
    if not condition:
        raise ArithmeticError(f"negative control failed: {label}")
    counts["null"] += 1


def transpose(a):
    return [list(col) for col in zip(*a, strict=True)]


def diag(values):
    return [[v if i == j else 0 for j in range(len(values))]
            for i, v in enumerate(values)]


def eye(n):
    return diag([1] * n)


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def mul(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col, strict=True))
             for col in cols] for row in a]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def kron(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def eliminate(a, p=0, augment=False):
    """Rank, signed pivot product, and optionally an inverse. Mod-p inputs integral."""
    n, width = len(a), len(a[0])
    rows = [list(row) for row in a]
    if augment:
        if width != n:
            raise ValueError("square matrix required")
        rows = [r + s for r, s in zip(rows, eye(n), strict=True)]
    if p:
        rows = [[v % p for v in r] for r in rows]
    else:
        rows = [[Q(v) for v in r] for r in rows]
    h, value = 0, 1
    for j in range(width):
        pivot = next((i for i in range(h, n) if rows[i][j]), None)
        if pivot is None:
            continue
        if pivot != h:
            rows[h], rows[pivot] = rows[pivot], rows[h]
            value = -value
        t = rows[h][j]
        value *= t
        reciprocal = pow(t, -1, p) if p else Q(1) / t
        row = [x * reciprocal for x in rows[h]]
        rows[h] = [x % p for x in row] if p else row
        for i in range(0 if augment else h + 1, n):
            factor = rows[i][j]
            if i != h and factor:
                reduced = [x - factor * y for x, y in zip(rows[i], rows[h], strict=True)]
                rows[i] = [x % p for x in reduced] if p else reduced
        h += 1
        if h == n:
            break
    return h, value if h == n else 0, [r[width:] for r in rows] if augment else None


def rank(a, p=0):
    return eliminate(a, p)[0]


def det(a):
    if len(a) != len(a[0]):
        raise ValueError("square matrix required")
    return eliminate(a)[1]


def inv(a):
    size, _, inverse = eliminate(a, augment=True)
    if size != len(a):
        raise ValueError("singular matrix")
    return inverse


def verify_slices():
    """Construct the same two endpoint maps for every slice."""
    for p in (0, 2, *PRIMES):
        for n, q, values in ((2, 1, (1, -1)), (3, 2, (1, 2, 0, -1, 1)), (1, 3, (1,))):
            alpha = tuple(a % p if p else a for a in values)
            labels = tuple(dict.fromkeys((0,) + alpha))
            d, m, t = n * q, len(alpha), len(labels)
            x = d - d // t
            w = [labels[j % t] for j in range(d)]
            blocks = [[a - z for z in w] for a in alpha] + [w]
            check(max(rank(diag(u), p) for u in blocks) == x, "balanced slice cost")
            check(t * (d - x + 1) > d, "one less fails the eigenspace bound")
            # Factor each diagonal block through x coordinates, then stack.
            A, Bt = [], []
            for u in blocks:
                support = [j for j, v in enumerate(u) if v]
                for j in support:
                    A.append(eye(d)[j])
                    Bt.append([v * u[j] for v in eye(d)[j]])
                for _ in range(x - len(support)):
                    A.append([0] * d)
                    Bt.append([0] * d)
            B = transpose(Bt)
            for i, a in enumerate(alpha):
                S = diag(eye(m)[i] + [1])
                target = kron(scale(a, eye(n)), eye(q))
                check(mul(B, mul(kron(S, eye(x)), A)) == target, "common slice maps")
            if d == 2 and p != 2:
                null(x == 2 and 2 * (x - 1) == d, "coefficient tests miss the gap")
                for i, a in enumerate(alpha):
                    # Separate endpoint maps through a single coordinate per block.
                    C = [[int(j == i), 0] for j in range(m)] + [[0, 1]]
                    S = diag(eye(m)[i] + [1])
                    null(mul(scale(a, transpose(C)), mul(S, C)) == scale(a, eye(d)),
                         "slice-dependent maps bypass the joint cost")
        # A single slice with a nonintegral ratio 9/2 and its nearest failure.
        S, T, g = diag([1, 1, 0]), eye(3), eye(3)
        A = [row[:9] for row in eye(15)]
        check(mul(transpose(A), mul(kron(S, eye(5)), A)) == kron(T, g),
              "one-slice ceiling attained")
        null(rank(kron(S, eye(4)), p) < rank(kron(T, g), p), "one fewer coordinate")
        # Two identical sources, one target omitted, detected by subtraction.
        S1, S2, T1, T2 = [[1]], [[1]], [[1]], [[0]]
        null(mul(S1, T1) == T1 and mul(S2, T2) == T2 and
             rank(add(S1, scale(-1, S2)), p) < rank(add(T1, scale(-1, T2)), p),
             "scalar slice-dependent maps")
        D = [[1, 4], [4, 16]]
        R = [[1, 4], [4, 0]]
        check(rank(D, p) == 1 and rank(R, p) == (1 if p == 2 else 2),
              "centered representatives and base change")

    for p in (0, 2, 3):
        grid = range(p) if p else (-1, 0, 1)
        mats = [[[a, b], [c, d]] for a, b, c, d in product(grid, repeat=4)]
        costs = [max(rank(W, p), rank(add(eye(2), scale(-1, W)), p),
                     rank(add(eye(2), W), p)) for W in mats]
        check(min(costs) == (1 if p == 2 else 2), "two-slice optimum on grid")
        if p:
            for C, D in product(mats, repeat=2):
                lhs = 2 * rank(add(C, scale(-1, D)), p)
                rhs = rank(C, p) + rank(D, p) + rank(add(C, D), p)
                check(lhs <= rhs, "all binary and ternary two-by-two tests")

    def centered(M, modulus):
        h = modulus // 2
        return [[(z + h) % modulus - h for z in row] for row in M]

    D = [[1, 4], [4, 16]]
    R = centered(D, 16)
    check(R == [[1, 4], [4, 0]] and sum(z*z for row in R for z in row) == 33,
          "dyadic short residue")
    null(rank(R) > rank(D) and 16**2 > 33, "one-power price saving")
    D = [[i*j for j in range(1, 26)] for i in range(1, 26)]
    R = centered(D, 64)
    check(sum(z*z for row in R for z in row) == 217145 and det(R) == -52 * 64**24,
          "large centered determinant")
    null(rank(R) == 25 > 4 * 6 * rank(D), "dyadic bound without shortness")


def minor_data(a, r):
    """Return gcd and sum of squares of maximal nonzero minors."""
    values = []
    for rows in combinations(range(len(a)), r):
        for cols in combinations(range(len(a[0])), r):
            v = det([[a[i][j] for j in cols] for i in rows])
            if v.denominator != 1:
                raise ValueError("nonintegral minor")
            values.append(v.numerator)
    return gcd(*values), sum(x*x for x in values)


def verify_height():
    # A genuine three-leg gap between exact rank and every cut rank.
    W = [[[int(i+j+k == 1) for k in range(2)] for j in range(2)] for i in range(2)]
    for p in (0, 2, *PRIMES):
        for axis in range(3):
            flat = [[W[t[0]][t[1]][t[2]] for t in product(range(2), repeat=3)
                     if t[axis] == i] for i in range(2)]
            check(rank(flat, p) == 2, "W flattening")
        for c in range(p) if p else range(-4, 5):
            check(rank(add(W[0], scale(c, W[1])), p) == 2, "W substitution")
        check(rank(kron(eye(2), eye(3)), p) == 6, "fixed cut product")
        u = [[1, 0], [0, 0]]
        null(rank(u, p) < rank(scale(u[0][0], eye(2)), p), "global map can raise rank")
        null(rank(add(u, scale(-1, u)), p) == 0 < rank(u, p) + rank(scale(-1, u), p),
             "ordinary sum can cancel")

    # Exhaust centered two-by-two outer products at three dyadic depths.
    for a in (2, 3, 4):
        size = 2**a
        half = size//2
        tested = 0
        for x, y, z, w in product(range(-half, half), repeat=4):
            i, j, k, l = ((u+half) % size-half for u in (x*z, x*w, y*z, y*w))
            squared = i*i + j*j + k*k + l*l
            if 0 < squared < half*half:
                r = 1 + int(i*l != j*k)
                check((i*l-j*k) % size == 0 and (4*r)**r < size*size and r < a,
                      "short residue bound")
                tested += 1
        check(tested > 0, "nonvacuous short residues")

    # Depth over Z/p^m. Enumerate all 2-by-2 lifts modulo 4 and 9 which
    # factor through one dimension, by recording every outer product.
    for p in (2, 3):
        modulus = p*p
        outputs = {(x*u % modulus, x*v % modulus, y*u % modulus, y*v % modulus)
                   for x, y, u, v in product(range(modulus), repeat=4)}
        for a, b, c, d in product(range(modulus), repeat=4):
            h = gcd(modulus, a, b, c, d)
            # For h<modulus the first pivot has valuation ord_p(h).
            possible = h == modulus or (a*d - b*c) % (modulus*h) == 0
            check(((a, b, c, d) in outputs) == possible, "one-column lift threshold")
        null((p, 0, 0, p) not in outputs and (1, 0, 0, 0) in outputs,
             "same determinant valuation on diag(p,p) and diag(1,p^2)")

    T = [[1, 4], [4, 0]]
    D = [[1, 4], [4, 16]]
    a, d, e = [[1]], [[1]], [[1]]
    for k in range(1, 6):
        a, d, e = kron(a, T), kron(d, D), kron(e, add(T, scale(-1, D)))
        check(rank(a) == 2**k and rank(d) == 1 and gcd(
            *(v for row in add(a, scale(-1, d)) for v in row)) == 16,
            "constant precision of the naive power")
        null(rank(add(a, scale(-1, e))) == 2**k-1 and
             gcd(*(v for row in e for v in row)) == 16**k and 16**(2*k) > 33**k,
             "strict saving without a fixed exponential gap")

    H = [[1, 1], [1, -1]]
    J = [[1, 1], [1, 1]]
    modulus = gcd(*(v for row in add(H, scale(-1, J)) for v in row))
    delta, volume_sq = minor_data(H, 2)
    check(modulus == 2 and rank(J) == 1 and
          modulus**(2*(rank(H)-rank(J))) == delta**2 == volume_sq
          == Q(tr(mul(transpose(H), H)), 2)**2 == 4, "one-power equality")
    R = [[1, 0, 0], [0, 2, 2]]
    check(minor_data(R, 2) == (2, 8) and mul(R, transpose(R)) == diag([1, 8]),
          "rectangular volume defect")
    check(minor_data(kron(R, R), 4) == (2**4, 8**4), "volume tensor power")
    check(5**5 > 2**11 and 5**10 < 2**14 * 3**6, "positive saving rates")
    for k in range(10, 101, 10):
        lo, hi = 2*k//5, 3*k//5
        d2 = sum(comb(k, j) for j in range(lo))
        dinf = sum(comb(k, j) for j in range(hi+1, k+1))
        loss = sum(comb(k, j) * 4**j for j in range(hi+1))
        check(d2 == dinf and 0 < d2 < Q(5, 3)**k * Q(3, 2)**lo < 2**k,
              "both binomial rank savings")
        check(loss < 2**(k+2*hi) < 5**k and sum(comb(k, j)*4**j
              for j in range(k+1)) == 5**k, "archimedean truncation")
        if k == 10:
            words = [sum(bits) for bits in product(range(2), repeat=k)]
            check(d2 == 176 and sum(j < lo for j in words) == d2
                  and gcd(*(2**j for j in words if j >= lo)) == 16
                  and loss == sum(4**j for j in words if j <= hi), "power-ten witness")
            N = 2**k
            bound = Q(5**k, dinf)**dinf * Q(loss, N-dinf)**(N-dinf)
            check(2**(2*lo*(N-d2)) <= 2**(k*N) <= bound, "simultaneous volume bound")
            print(f"height k={k} ranks={d2},{dinf} modulus={2**lo} squared_error={loss}")


def verify_flow():
    """Grounded energy, moving branches and exact rational recovery tests."""
    def gram(g, v):
        return mul(transpose(v), mul(g, v))

    def energy(g, x):
        return gram(g, x)[0][0]

    # Root the path at vertex 0. Columns below are voltage vectors.
    I = eye(3)
    U = [[1, 0, 0], [-2, 2, 0], [0, -3, 3]]
    S, b = mul(transpose(U), U), [[0], [0], [1]]
    x = mul(inv(S), b)
    check(x == [[1], [Q(5, 4)], [Q(49, 36)]] and mul(S, x) == b
          and energy(S, x) == Q(49, 36), "grounded path voltage and energy")
    rotations = ([[0, 0, 0], [0, 0, -1], [0, 1, 0]],
                 [[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    weights = []
    for J in rotations:
        D = mul(inv(U), mul(J, U))
        P = scale(-1, mul(D, D))  # moving plane, with lines (P -/+ iD)/2
        Z = add(I, scale(-1, P))
        check(mul(transpose(D), S) == scale(-1, mul(S, D))
              and mul(P, P) == P and mul(P, D) == mul(D, P) == D
              and mul(transpose(P), S) == mul(S, P) and rank(P) == 2,
              "skew generator and orthogonal plane")
        c = energy(S, mul(Z, x))
        m = Q(energy(S, mul(P, x)) + energy(S, mul(D, x)), 4)
        check(c + 2*m == energy(S, x), "opposite crossings add in energy")
        weights.append((c, m, m))
        for s, u in ((Q(1), 0), (Q(1, 2), 1), (Q(-1), 1), (Q(2), Q(-1, 3))):
            H = add(scale(s, I), scale(-u, D))
            numerator = add(scale(s, P), scale(u, D))
            R = add(scale(Q(1, s), Z), scale(Q(1, s*s + u*u), numerator))
            check(det(H) == s*(s*s + u*u) and mul(H, R) == I
                  and mul(transpose(x), mul(S, mul(R, x)))[0][0]
                  == c/s + 2*m*s/(s*s + u*u), "marked resolvent")
        C = mul(add(I, scale(-1, D)), inv(add(I, D)))
        y = mul(C, x)
        check(gram(S, C) == S and mul(C, D) == mul(D, C)
              and (energy(S, mul(Z, y)), energy(S, mul(P, y))) == (c, 2*m)
              and rank([a + b0 for a, b0 in zip(x, y, strict=True)]) == 2, "Cayley ambiguity")
    null(weights == [(1, Q(13, 72), Q(13, 72)), (Q(1, 4), Q(5, 9), Q(5, 9))],
         "same pencil determinant with unequal marked weights")

    # Keep the two imaginary slopes, then separately keep skewness.
    E, v = eye(2), [[1], [0]]
    J = [[0, -1], [1, 0]]
    check(transpose(J) == scale(-1, J) and mul(J, J) == scale(-1, E)
          and energy(E, mul(J, v)) == energy(E, v) == 1, "unit rotation control")
    D = [[0, -2], [Q(1, 2), 0]]
    h = Q(energy(E, v) + energy(E, mul(D, v)), 4)
    null(mul(D, D) == scale(-1, E) and transpose(D) != scale(-1, D)
         and h == Q(5, 16) and 2*h != energy(E, v), "lost skewness")
    G, D = diag([1, -1]), [[0, 1], [1, 0]]
    parts = [scale(Q(1, 2), mul(add(E, scale(i, D)), v)) for i in (-1, 1)]
    null(mul(transpose(D), G) == scale(-1, mul(G, D))
         and mul(D, D) == E and add(*parts) == v and energy(G, v) == 1
         and [energy(G, w) for w in parts] == [0, 0], "indefinite null lines")

    # Unit-speed multiples j, including the stationary block j=0.
    for m in range(2, 8):
        beta = [j*j for j in range(m)]
        V = [[t**k for t in beta] for k in range(m)]
        w = []
        for t in beta:
            d = 1
            for z in beta:
                if z != t:
                    d *= t - z
            w.append(Q(1, d))
        n = 2*m - 1
        D = [[0]*n for _ in range(n)]
        for j in range(1, m):
            D[2*j][2*j-1], D[2*j-1][2*j] = j, -j
        moments = []
        V_inv = inv(V)
        for sign in (1, -1):
            coords = [1 + Q(sign, 4)*a for a in w]
            z = [[coords[0]]] + [[a] for c in coords[1:] for a in (c, 0)]
            values = []
            for _ in range(m):
                values.append([sum(a*a for [a] in z)])
                z = mul(D, z)
            check(min(coords) > 0 and mul(V_inv, values) == [[a*a] for a in coords],
                  "rotation moments recover every weight")
            moments.append(values)
        check(add(moments[0], scale(-1, moments[1])) == [[0]]*(m-1) + [[1]],
              "sharp moment threshold")

    # Represent the cubic axis in Q[A]. No root approximation is needed.
    A = [[0, 1, 0], [1, 0, 1], [0, 1, 1]]
    A2 = mul(A, A)
    basis = [I, A, add(A2, scale(-1, I))]
    B = add(add(I, A), scale(2, A2))
    T = scale(Q(1, 7), add(scale(4, I), scale(-1, A2)))
    check(add(mul(A2, A), I) == add(A2, scale(2, A))
          and all(det(add(A, scale(j, I))) != 0 for j in (-1, 1))
          and B == add(add(I, A2), mul(basis[2], basis[2])) and mul(B, T) == I,
          "irreducible cubic and inverse axis length")
    check([[tr(mul(T, mul(a, b0))) for a in basis] for b0 in basis] == I,
          "polarized field trace")
    M = add(add(I, scale(2, A)), scale(3, basis[2]))
    W = mul(T, mul(M, M))
    F = scale(Q(1, 2), add(scale(14, I), scale(-1, W)))
    check(scale(7, W) == [[11, 19, 23], [19, 34, 42], [23, 42, 53]]
          and tr(W) == tr(F) == 14 and det(W) != 0 and det(F) != 0,
          "cubic stationary and moving weights")


def _poly_mod(f, g, p):
    """Remainder of low-coefficient-first polynomials, [] represents zero."""
    r = f[:]
    inv = pow(g[-1], -1, p)
    while len(r) >= len(g):
        c = r[-1] * inv % p
        for i, v in enumerate(g):
            r[i - len(g)] = (r[i - len(g)] - c * v) % p
        r.pop()
    while r and not r[-1]:
        r.pop()
    return r


def _fiber_gcd_counts(p, a, b):
    f = [(a*a - b) % p, 0, -2*a % p, 0, 1]

    def mul(u, v):
        w = [0] * (len(u) + len(v) - 1)
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                w[i+j] += x*y
        return _poly_mod([x % p for x in w], f, p)

    counts = []
    x = [0, 1]
    for _ in range(4):
        base, x, k = x, [1], p
        while k:
            if k & 1:
                x = mul(x, base)
            k //= 2
            if k:
                base = mul(base, base)
        v = x + [0, 0]
        v[1] = (v[1] - 1) % p
        u, v = f, _poly_mod(v, f, p)
        while v:
            u, v = v, _poly_mod(u, v, p)
        counts.append(len(u) - 1)
    return tuple(counts)


def _fiber_cycles(counts, label):
    n1, n2, n3, n4 = counts
    check(n3 == n1 and n1 <= n2 <= n4 and
          (n2-n1) % 2 == (n4-n2) % 4 == 0, label + " cycle congruences")
    cycles = ((1, n1), (2, (n2-n1)//2), (4, (n4-n2)//4))
    det = [1]
    for length, number in cycles:
        for _ in range(number):
            det += [0] * length
            for i in range(len(det)-1, length-1, -1):
                det[i] -= det[i-length]
    check(len(det) == n4+1, label + " determinant degree")
    for k in range(1, 5):
        lhs = sum(det[k-j] * counts[j-1] for j in range(1, k+1)
                  if k-j < len(det))
        rhs = -k * det[k] if k < len(det) else 0
        check(lhs == rhs, label + " trace coefficients")
    # -z D'(z)/D(z) at z=1/2, independently summing periodic traces.
    value = sum(Q(d, 2**i) for i, d in enumerate(det))
    numer = sum(Q(-i*d, 2**i) for i, d in enumerate(det))
    check(value != 0 and numer / value ==
          sum(Q(n * 2**(3-i), 15) for i, n in enumerate(counts)),
          label + " rational trace")
    return cycles[-1][1]


def verify_fibers():
    fiber_count = four_cycles = 0
    for p in PRIMES:
        h = (p-1)//2
        c = h*(h-1)//2
        hist = [0]*5
        raw = [0]*4
        four = 0
        rows = Counter()
        roots = [[x for x in range(p) if x*x % p == a] for a in range(p)]
        for a, b in product(range(p), repeat=2):
            label = f"fiber {p} {a} {b}"
            counts = _fiber_gcd_counts(p, a, b)
            n1 = sum(len(roots[(a+r) % p]) for r in roots[b])
            norm = (a*a-b) % p
            if not b:
                n2 = n4 = 2 if a else 1
            elif not norm:
                n2 = n4 = 3
            else:
                n2 = 4 if roots[b] or roots[norm] else 0
                n4 = 4
            check(counts == (n1, n2, n1, n4), label + " splitting")
            check(n1 == sum((x*x-a)**2 % p == b for x in range(p))
                  and n1 % 2 == int(not norm), label + " direct count and parity")
            four += _fiber_cycles(counts, label)
            if n4 == 4:
                rows[(n1, n1*n1, n2)] += 1
            hist[n1] += 1
            for j in range(4):
                raw[j] += n1**(j+1)
        fiber_count += sum(hist)
        four_cycles += four
        check_rows(rows)
        expected = [p*h+h+c, 1+h, h+h*h, h, c]
        check(hist == expected and four == h*(h+1), f"fiber types {p}")
        check(raw == [sum(t**j * n for t, n in enumerate(expected))
                      for j in range(1, 5)] and raw[:2] == [p*p, 3*p*p-3*p+1],
              f"fiber moments {p}")
        print(f"fibers p={p} hist={tuple(hist)} moments={tuple(raw)} four_cycles={four}")
    check((fiber_count, four_cycles) == (2393, 596), "all marked fibers")
    null(_fiber_gcd_counts(3, 1, 2) == (0, 0, 0, 4), "quadratic splitting fails")
    null(_fiber_gcd_counts(3, 1, 1) == (1, 3, 1, 3), "singular fiber violates evenness")


def check_rows(rows):
    """Reconstruct coordinate multiplication from exact moments through degree 3."""
    data = [[1, *row] for row in rows]
    w = diag(list(rows.values()))
    size = len(rows)
    cols = next(s for s in combinations(range(4), size)
                if rank([[r[j] for j in s] for r in data]) == size)
    v = [[r[j] for j in cols] for r in data]
    gram = mul(transpose(v), mul(w, v))
    for coord in transpose(data):
        third = mul(transpose(v), mul(w, mul(diag(coord), v)))
        operator = mul(inv(gram), third)
        check(mul(v, operator) == mul(diag(coord), v), "coordinate multiplication")
    check(mul(transpose(inv(v)), mul(gram, inv(v))) == w, "weights recovered")


def verify_moments():
    def moments(rows):
        return [sum(w*x**j for x, w in rows) for j in range(5)]

    a = moments([(Q(-1, 2), 5), (Q(1, 2), 5)])
    b = moments([(-1, 2), (Q(1, 4), 8)])
    null(a[:3] == b[:3] and a[3] != b[3], "quadratic moments alone")
    even, odd = [moments([(Q(j, 4), comb(4, j)) for j in range(r, 5, 2)])
                 for r in (0, 1)]
    null(even[:4] == odd[:4] and even[4] != odd[4], "dependent affine rows")
    # Coinciding ordinate pairs, including the fixed point of the reflection.
    def poles(j, y):
        x = Q(1, 2) + Q(1, 4*j)
        return Counter([(x, y+1), (x, -y-1)])

    for j in range(1, 20):
        check(poles(j, -1) == {(Q(1, 2)+Q(1, 4*j), 0): 2}, "central doubling")
        null(poles(j, 0) == poles(j, -2) != poles(j+1, 0), "single-pair collision")


def small_graph(m, t, a):
    return 1 - (m*m-a)**2 + (t-1)*(t-m**3)


def verify_graph():
    for p in PRIMES:
        for a in range(p):
            residues = Counter(small_graph(m, t, a) % p
                               for m, t in product(range(p), repeat=2))
            direct = Counter(w for m, t, w in product(range(p), repeat=3)
                             if (w-1+m**4-2*a*m*m+a*a-t*t+t+t*m**3-m**3) % p == 0)
            check(direct == residues and sum(direct.values()) == p*p, "graph count")
        # Frobenius on the graph points over F_(p^4).
        # Build the cycles on pairs of coordinates from cycles on one.
        line = {1: p, 2: (p*p-p)//2, 4: (p**4-p*p)//4}
        plane = Counter()
        for i, j in product(line, repeat=2):
            g = gcd(i, j)
            plane[i*j//g] += line[i]*line[j]*g
        for j in range(1, 10):
            check(sum(k*c for k, c in plane.items() if j % k == 0)
                  == p**(2*gcd(j, 4)), "graph Frobenius on pairs")
    null((1**2 + 2**2) % 5 == 0 and 1**2 + 2**2 > 0, "sum of squares mod five")
    null(sum((x**4 + 2*x*x + x) % 3 == 0 for x in range(3)) == 1,
         "a separable quartic need not have even trace")

    # Count by shell and independently by finite differences of boxes.
    R = 16
    for a in (0, 1, 4, 9):
        heights = Counter()
        for m, t in product(range(1, R+1), repeat=2):
            w = small_graph(m, t, a)
            if 1 <= w <= R:
                heights[max(m, t, w)] += 1
                check((m*m == a and w == 1) if t == 1 else m**3 <= t,
                      "positive graph strata")
        boxes = [sum(1 <= small_graph(m, t, a) <= h
                     for m, t in product(range(1, h+1), repeat=2)) for h in range(R+1)]
        z = sum(Q(heights[h], h**3) for h in range(1, R+1))
        check(all(heights[h] == boxes[h]-boxes[h-1] for h in range(1, R+1))
              and z == sum(Q(boxes[h]-boxes[h-1], h**3) for h in range(1, R+1)),
              "finite height Dirichlet sum")
        if a == 1:
            check((boxes[-1], z) == (5, Q(227, 200)), "reference height sum")
        print(f"small graph a={a} box={boxes[-1]} truncated_zeta_3={z}")


def verify_covers():
    """Auxiliary double cover at t=1. Count both over F_p and over F_(p^2)."""
    for p in PRIMES:
        squares = Counter(x*x % p for x in range(p))
        nu = next(i for i in range(2, p) if i not in squares)

        def square(x, y):
            return (x*x + nu*y*y) % p, 2*x*y % p

        field = list(product(range(p), repeat=2))
        roots = Counter(square(x, y) for x, y in field)
        half = (p+1)//2
        traces = []
        smooth = []
        for a in range(p):
            n1 = 2 + sum(squares[((x*x-a)**2-1) % p] for x in range(p))
            n2 = 2
            for x, y in field:
                r, s = square(x, y)
                u, v = square(r-a, s)
                n2 += roots[((u-1) % p, v)]
            cubic = 1 + sum(squares[(t**3+2*a*t*t+t)*half % p] for t in range(p))
            check(n1 == cubic, "completed quartic versus plane cubic")
            A = p+1-n1
            traces.append(A)
            F = [[0, -p], [1, A]]
            check(det(F) == p and tr(F) == A, "rational companion")
            if a*a % p != 1:
                check(n1*n1+n2 == 2*(p+1)*n1 and tr(mul(F, F)) == p*p+1-n2,
                      "smooth quadratic extension count")
                smooth.append(A)
            else:
                check(A == squares[(-2*a) % p]-1, "nodal correction")
                null(tr(mul(F, F)) != p*p+1-n2 == 1, "singular genus-one extrapolation")
        check(sum(traces) == 0 and sum(t*t for t in traces) == p*p-2*p-1
              and sum(t*t for t in smooth) == p*p-2*p-3, "double cover moments")
        check(all(traces[-a] == (squares[p-1]-1)*traces[a] for a in range(p)),
              "opposite parameter symmetry")
        print(f"covers p={p} smooth={len(smooth)} M2={sum(t*t for t in smooth)}")


def verify_delayed_graph():
    """Factorized enumeration of the padded graph. No infinite series evaluation."""
    P, R, L = 22, 8, prod(PRIMES)
    M, D, k = 2*R+1, P+2, 21+2*P
    check(1+Q(k, 3)-D == Q(-4, 3) and 1+Q(k-2, 3)-(D-1) == -1,
          "strict padding margin")
    for p in PRIMES:
        for e in range(p):
            check((L*e)**2 % p == 0, "same embedded reduction")
    # Even after dropping the other negative terms, the extra tag cannot fit.
    for m, e, h, t in product(range(1, R+1), repeat=4):
        check(1-(h-1-e*(m-M))**2+(t-1)*t <= 0, "same initial height boxes")
    for m in range(1, 83):
        pairs = [(u, m+1-u) for u in range(1, m+1)]
        check(len(pairs) == sum(u+v == m+1 for u, v in
              product(range(1, m+1), repeat=2)), "supplementary pairs")
        # Count n,z,v from z=n^2, v+z^2=m+1 by unique outputs.
        ns = [n for n in range(1, m+1) if 1 <= n*n <= m and 1 <= m+1-n**4 <= m]
        root = len(ns)
        check(root**4 <= m < (root+1)**4, "fourth-root interval")
        totals = []
        for lam in (0, L):
            size = 0
            for e, r in product(range(m), repeat=2):
                if e*(e-1) or r*(r-1) or e*r or lam*e:
                    continue
                for h in range(1, m+1):
                    if h-1 != e*(m-M):
                        continue
                    choices = [sum(r*(u-1-int(i == 0)) == 0 and (i == 0 or e*(u-1) == 0)
                                   for u, _ in pairs) for i in range(4)]
                    size += prod(choices) * sum((1-e)*(n-1) == 0 for n in ns)**3
            totals.append(size * len(pairs)**P)
        base = m**P*(m**4 + int(m >= 2))
        bonus = m**(P+1)*root**3 if m >= M else 0
        check(totals == [base+bonus, base], "tag count")
        check(Q(totals[0]-totals[1], m**D) == (Q(root**3, m) if m >= M else 0),
              "normalized delayed coefficient")
        if m == M:
            null(totals[0] > totals[1] and root == 2, "first differing tagged shell")


def verify_spine():
    null(rank([[2]], 2) == 0 and rank([[1]], 2) == 1,
         "absolute depth versus primitive normalization")
    # A common integral Krylov matrix. Compare lattice depth with Gram determinant.
    v = [[6], [3], [2]]
    for i, volume in ((0, 468), (1, 360)):
        E = diag([int(j != i) for j in range(3)])
        K = transpose([transpose(v)[0], transpose(mul(E, v))[0]])
        H = mul(transpose(K), K)
        check(minor_data(K, 2) == (6, volume) and det(H) == volume
              and rank(K) == 2 and rank(K, 2) == rank(K, 3) == 1,
              "lattice, cut and energy")
        for p in PRIMES:
            check(rank(K, p) == (1 if p == 3 else 2), "reduced rank")
        for p in ((13,) if i == 0 else (5,)):
            null(rank(H, p) < rank(K, p), "isotropic Gram reduction")
        for p in (2, 3):
            for depth in (1, 2, 3):
                modulus = p**depth
                kernel = sum(all((a*x+b*y) % modulus == 0 for x, y in K)
                             for a, b in product(range(modulus), repeat=2))
                check(kernel == p, "one lost digit at every positive depth")
    F = eye(4)[-1:] + eye(4)[:-1]
    x = [[1], [0], [0], [0]]
    orbit = []
    power = eye(4)
    for j in range(1, 9):
        if j <= 4:
            orbit.append(transpose(mul(power, x))[0])
        power = mul(power, F)
        check(tr(power) == _fiber_gcd_counts(3, 1, 2)[(j-1) % 4],
              "four-cycle permutation trace")
    check(minor_data(transpose(orbit), 4) == (1, 1), "unimodular orbit")
    null(rank(eye(2), 2) == 2 and tr(eye(2)) % 2 == 0, "trace modulo p loses rank")
    for j in range(1, 12):
        mass = Q(2*j-1, 2)
        null(prod(mass-k for k in range(j)) > 0 > prod(mass-k for k in range(j+1)),
             "finite falling-factorial tests can miss nonintegrality")


def main():
    for test in (verify_slices, verify_height, verify_flow, verify_fibers,
                 verify_moments, verify_graph, verify_covers, verify_delayed_graph, verify_spine):
        before = counts.copy()
        test()
        delta = counts - before
        print(f"{test.__name__} checks={delta['positive']} matched_nulls={delta['null']}")
    print(f"PASS checks={counts['positive']} matched_nulls={counts['null']} "
          f"total={sum(counts.values())} global_inference=NO_FORCED_LINK")


if __name__ == "__main__":
    main()
