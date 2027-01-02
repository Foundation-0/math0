#!/usr/bin/env python3
"""Independent LPI 618, 619 and 620 certificate. No input or optional paths."""

from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise, permutations, product
from math import comb, gcd, isqrt, lcm, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def exact(n, d):
    q, r = divmod(n, d)
    check(r == 0, ("inexact", n, d))
    return q


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mat(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c, strict=True)) for c in cols] for r in a]


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def newton(s):
    # s[0] is dimension. The output is monic, in ascending order.
    c = [1]
    for k in range(1, s[0] + 1):
        c.append(exact(-sum(c[k - i] * s[i] for i in range(1, k + 1)), k))
    return c[::-1]


def eta_map(ell):
    """Recover the rational j-map on X0(ell) by triangular q-expansion."""
    n = ell + 1

    def times(f, g):
        return mul(f, g)[: n + 1]

    def euler(s, omit):
        v = [1]
        for k in range(1, n + 1):
            if k % omit:
                for _ in range(s):
                    v = times(v, [1] + [0] * (k - 1) + [-1])
        return v

    unit = euler(exact(24, ell - 1), ell)
    delta = euler(24, n + 1)
    e4 = [1] + [240 * sum(d**3 for d in range(1, k + 1) if k % d == 0) for k in range(1, n + 1)]
    powers = [[1]]
    for _ in range(n):
        powers.append(times(powers[-1], unit))
    # delta * sum c_i q^(n-i) (qt)^i = E4^3 (qt)^ell.
    err = times(times(times(e4, e4), e4), powers[ell])
    c = []
    for k in range(n + 1):
        c.append(err[k])
        for j, a in enumerate(times(delta, powers[n - k])[: n + 1 - k]):
            err[k + j] -= a * c[-1]
    check(not any(err) and c[0] == 1, "eta triangular system")
    return c


def supersingular(p, maps):
    """Geometric Brandt module on j-invariants. Pair (a,b) means a+b sqrt(r)."""
    r = next(i for i in range(2, p) if pow(i, p // 2, p) == p - 1)
    zero, one = (0, 0), (1, 0)

    def plus(x, y):
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def scale(k, x):
        return (k * x[0] % p, k * x[1] % p)

    def times(x, y):
        a, b = x
        c, d = y
        return ((a * c + r * b * d) % p, (a * d + b * c) % p)

    def inv(x):
        a, b = x
        norm = (a * a - r * b * b) % p
        check(norm != 0, "field inverse")
        return scale(pow(norm, p - 2, p), (a, -b))

    def eval_at(c, x):
        a = b = 0
        u, v = x
        for d in c:
            a, b = (a * u + r * b * v + d) % p, (a * v + b * u) % p
        return a, b

    field = list(product(range(p), repeat=2))
    hasse = [comb(p // 2, i) ** 2 % p for i in range(p // 2 + 1)]
    roots = [x for x in field if eval_at(hasse, x) == zero]
    check(len(roots) == p // 2, "Hasse polynomial not exhausted")
    js = set()
    for x in roots:
        b = times(x, plus(one, scale(-1, x)))
        a = plus(one, scale(-1, b))
        js.add(scale(256, times(times(a, times(a, a)), inv(times(b, b)))))
    js = sorted(js)
    h = len(js)
    u = [6 if j == zero else 4 if j == (1728 % p, 0) else 2 for j in js]
    check(sum(Fraction(1, w) for w in u) == Fraction(p - 1, 24), "mass")
    frob = [js.index((a, -b % p)) for a, b in js]
    check([frob[i] for i in frob] == list(range(h)), "involution")
    matrices = {}
    for ell, c in maps.items():

        def jmap(t, c=c, ell=ell):
            y = eval_at(c, t)
            recip = inv(t)
            for _ in range(ell):
                y = times(y, recip)
            return y

        b = [[0] * h for _ in js]
        for t in field[1:]:
            source = jmap(t)
            if source not in js:
                continue
            target = jmap(scale(ell ** exact(12, ell - 1), inv(t)))
            i, j = js.index(source), js.index(target)
            f = [(d % p, 0) for d in c]
            f[1] = plus(f[1], scale(-1, source))
            # Count the local degree, including at elliptic points.
            while len(f) > 1:
                q = [f[0]]
                for v in f[1:]:
                    q.append(plus(v, times(t, q[-1])))
                if q[-1] != zero:
                    break
                b[i][j] += 1
                f = q[:-1]
        for i in range(h):
            check(sum(b[i]) == ell + 1, ("incomplete fibre", p, ell, js[i]))
            for j in range(h):
                check(b[i][j] * u[j] == b[j][i] * u[i], "weighted adjoint")
                check(b[frob[i]][frob[j]] == b[i][j], "Frobenius commutation")
        for other in matrices.values():
            check(mat(b, other) == mat(other, b), "Hecke commutation")
        matrices[ell] = b
    print("Brandt", p, "r", r, "j", js, "units", u, "F", frob)
    return matrices, frob, u


def split_cp(a, perm):
    n = len(a)
    signs = {1: [], -1: []}
    power = eye(n)
    for k in range(n + 1):
        t = tr(power)
        w = sum(power[j][i] for i, j in enumerate(perm))
        for s, moments in signs.items():
            moments.append(exact(t + s * w, 2) - (sum(a[0]) ** k if s == 1 else 0))
        power = mat(power, a)
    polynomials = {s: newton(v) for s, v in signs.items()}
    return mul(polynomials[1], polynomials[-1]), polynomials


def det(a):
    # Bareiss elimination with signed row swaps.
    a = [row[:] for row in a]
    prev = sign = 1
    for j in range(len(a) - 1):
        i = next((i for i in range(j, len(a)) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign *= -1
        d = a[j][j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                a[i][k] = exact(d * a[i][k] - a[i][j] * a[j][k], prev)
        prev = d
    return sign * a[-1][-1]


def mod_monic(v, f):
    v = v[:]
    while len(v) >= len(f):
        x = v.pop()
        for j, a in enumerate(f[:-1], len(v) - len(f) + 1):
            v[j] -= x * a
    return v + [0] * (len(f) - 1 - len(v))


def field_traces(f):
    n = len(f) - 1
    s = [n]
    for i in range(1, 2 * n - 1):
        s.append(
            -sum(f[n - j] * s[i - j] for j in range(1, min(i, n + 1)))
            - (i * f[n - i] if i <= n else 0)
        )
    return s


def discriminant(f):
    n = len(f) - 1
    t = field_traces(f)
    return det([t[i : i + n] for i in range(n)])


def integral_basis(f, want):
    n = len(f) - 1
    t = field_traces(f)
    disc = discriminant(f)
    check(disc > 0 and f[-1] == 1, "power basis")
    basis = eye(n)

    def integral(v):
        power = [1]
        traces = [n]
        for _ in range(n):
            power = mod_monic(mul(power, v), f)
            value = sum(x * y for x, y in zip(power, t))
            if value.denominator != 1:
                return False
            traces.append(value.numerator)
        coeff = [1]
        for k in range(1, n + 1):
            a = -sum(coeff[k - i] * traces[i] for i in range(1, k + 1))
            if a % k:
                return False
            coeff.append(a // k)
        return True

    d = disc
    # Intermediate lattices only need to lie in O_K.
    for l in range(2, isqrt(d) + 1):
        if l * l > d:
            break
        if not prime(l):
            continue
        while d % (l * l) == 0:
            for pivot in range(n):
                for tail in product(range(l), repeat=n - pivot - 1):
                    a = (0,) * pivot + (1,) + tail
                    v = [Fraction(sum(x * y for x, y in zip(a, col)), l) for col in zip(*basis)]
                    if integral(v):
                        basis[pivot] = v
                        d = exact(d, l * l)
                        break
                else:
                    continue
                break
            else:
                break
    check(d == want, ("unexpected field discriminant", f, disc, d, want))
    print("Field", f, "disc", disc, "index", isqrt(exact(disc, d)), "DK", d)
    for i, row in enumerate(basis):
        if row != eye(n)[i]:
            print(" basis replacement", i, *(str(x) for x in row))


def cycle(f, l):
    # Distinct degree counts from roots of X^(l^k)-X.
    def clean(v):
        v = [x % l for x in v]
        while v and not v[-1]:
            v.pop()
        return v

    def step(a, b):
        c = pow(b[-1], l - 2, l)
        while len(a) >= len(b):
            v = a[-1] * c % l
            for i, x in enumerate(b, len(a) - len(b)):
                a[i] -= v * x
            a = clean(a)
        return a

    def power(a):
        x, k = [1], l
        while k:
            if k & 1:
                x = clean(mod_monic(mul(x, a), f))
            k //= 2
            a = clean(mod_monic(mul(a, a), f))
        return x

    pattern = []
    y = [0, 1]
    for k in range(1, len(f)):
        y = power(y)
        b = y + [0, 0]
        b[1] -= 1
        a, b = clean(f), clean(b)
        while b:
            a, b = b, step(a, b)
        add = exact(len(a) - 1 - sum(d for d in pattern if k % d == 0), k)
        check(add >= 0, "factor counts")
        pattern += [k] * add
    check(sum(pattern) == len(f) - 1, "non-etale reduction")
    return tuple(pattern)


def galois(f, targets):
    d = discriminant(f)
    found = {}
    for l in range(2, 400):
        if prime(l) and d % l:
            pat = cycle(f, l)
            found.setdefault(pat, l)
            if all(t in found for t in targets):
                break
    check(set(targets) <= set(found), ("cycle search", f))
    print("Cycles", f, [(t, found[t]) for t in targets])


def real_cubic(f):
    # z = twice the real part of a primitive seventh root.
    c = [-1, -2, 1, 1]
    for v in product(range(-4, 5), repeat=3):
        w = [0]
        for d in reversed(f):
            w = mod_monic(mul(w, list(v)), c)
            w[0] += d
        if not any(w) and any(v[1:]):
            print("Cubic in real cyclotomic basis", f, v)
            return
    check(False, "cyclotomic identification")


# Binary CSS calculations. Bit j is coordinate j in a row.
def bits(v):
    while v:
        low = v & -v
        yield low.bit_length() - 1
        v ^= low


def permute(v, sigma):
    return sum(1 << sigma[i] for i in bits(v))


def columns(rows, n):
    out = [0] * n
    for i, r in enumerate(rows):
        for j in bits(r):
            out[j] |= 1 << i
    return out


def residue(v, basis):
    for i in sorted(basis, reverse=True):
        if (v >> i) & 1:
            v ^= basis[i]
    return v


def row_basis(rows):
    b = {}
    for r in rows:
        v = residue(r, b)
        if v:
            b[v.bit_length() - 1] = v
    return b


def kernel_words(rows):
    n = len(rows)
    b = row_basis(rows)
    words = [0]
    for j in range(n):
        if j in b:
            continue
        v = 1 << j
        for i in sorted(b):
            v |= ((b[i] & v).bit_count() % 2) << i
        check(all((x & v).bit_count() % 2 == 0 for x in rows), "null vector")
        words += [x ^ v for x in words]
    return len(words).bit_length() - 1, min(w.bit_count() for w in words[1:])


def small_girth(rows):
    nbr = [set() for r in rows]
    for i, j in combinations(range(len(rows)), 2):
        a = rows[i] & rows[j]
        if a & (a - 1):
            return 4
        if a:
            nbr[i].add(j)
            nbr[j].add(i)
    for i, s in enumerate(nbr):
        for j, k in combinations(sorted(s), 2):
            if k in nbr[j] and not rows[i] & rows[j] & rows[k]:
                return 6
    return None


def binary_distance(h, stabilizers, n, bound):
    # Every kernel word has even weight. Equal syndrome among t-subsets
    # detects all logicals of weight 2t by partition into equal halves.
    synd = columns(h, n)
    check(all(x.bit_count() == 3 for x in synd), "column degree")
    span = row_basis(stabilizers)
    totals = []
    for t in range(1, bound // 2 + 1):
        seen = {}
        for subset in combinations(range(n), t):
            y = x = 0
            for i in subset:
                y ^= synd[i]
                x |= 1 << i
            z = seen.setdefault(y, x) ^ x
            if z and residue(z, span):
                check(z.bit_count() == 2 * t, "smaller logical missed")
                return z, totals
        totals.append((comb(n, t), len(seen)))
    raise ArithmeticError("missing upper witness")


def css_test(tag, a, b, inv, expected):
    m = len(a)
    n = 2 * m
    hx = [x | (y << m) for x, y in zip(a, b, strict=True)]
    hz = [y | (x << m) for x, y in zip(columns(a, m), columns(b, m))]
    check(all((x & z).bit_count() % 2 == 0 for x in hx for z in hz), "CSS")
    check(all(x.bit_count() == 6 for x in hx + hz), "row weight")
    dual = [i + m for i in inv] + inv
    check([dual[i] for i in dual] == list(range(n)), "duality permutation")
    check(all(permute(r, dual) == hz[inv[i]] for i, r in enumerate(hx)), "XZ")
    k = n - len(row_basis(hx)) - len(row_basis(hz))
    joint_dim = m - len(row_basis(a + b))
    check(k == 2 * joint_dim, "common kernel formula")
    print("nullities A1,A2,joint", m - len(row_basis(a)), m - len(row_basis(b)), joint_dim)
    gx, gz = small_girth(hx), small_girth(hz)
    x, counts = binary_distance(hz, hx, n, 8)
    z = permute(x, dual)
    for word, h, s in ((x, hz, hx), (z, hx, hz)):
        check(all((word & r).bit_count() % 2 == 0 for r in h), "syndrome")
        check(residue(word, row_basis(s)), "stabilizer")
    d = x.bit_count()
    print(
        tag,
        "n,k,dX,dZ,gX,gZ",
        n,
        k,
        d,
        z.bit_count(),
        gx,
        gz,
        "BPT",
        Fraction(k * d * d, n),
        "X",
        list(bits(x)),
        "Z",
        list(bits(z)),
        "exhausted",
        counts,
    )
    check((k, d, gx, gz) == expected, tag)


def translation(dims):
    group = list(product(*(range(i) for i in dims)))
    index = {v: j for j, v in enumerate(group)}

    def shift(v, t):
        return index[tuple((a + b) % m for a, b, m in zip(v, t, dims, strict=True))]

    inv = [shift(group[0], tuple(-x for x in v)) for v in group]

    def lift(terms):
        return [sum(1 << shift(v, t) for t in terms) for v in group]

    return lift, inv


def css_37(adj, w):
    # Order the fibres fixed first, then increasing indices in the pair.
    order = sorted(range(len(w)), key=lambda i: w[i] != i)
    f, a, b = order
    check(w[f] == f and w[a] == b and w[b] == a, "orbit structure")
    lift, inv = translation((3, 4))
    m = len(inv)
    invol = [order.index(w[i]) * m + t for i in order for t in range(m)]
    dual = [j * m + t for j in range(3) for t in inv]

    def assemble(table):
        rows = [0] * (3 * m)
        for r, s, terms in table:
            for t, v in enumerate(lift(terms)):
                rows[order.index(r) * m + t] |= v << (m * order.index(s))
        return rows

    def first(aa, ab, ac):
        def labels(i, j):
            if i == j == f:
                return [aa]
            if f in (i, j):
                return [ab if a in (i, j) else ac]
            return [(0, 0), (0, 3)]

        table = []
        for i in order:
            for j in order:
                if adj[i][j]:
                    check(len(labels(i, j)) == adj[i][j], "edge labelling")
                    table.append((i, j, [labels(i, j)[k] for k in range(adj[i][j])]))
        return assemble(table)

    def second(terms, mix):
        return assemble(
            [
                (i, j, [t for k, t in enumerate(terms) if j == (w[i] if mix and k else i)])
                for i in order
                for j in order
            ]
        )

    def equivariant(x):
        return all(permute(row, invol) == x[invol[i]] for i, row in enumerate(x))

    x = first((1, 1), (0, 2), (0, 2))
    terms = [(1, 2), (2, 1), (0, 2)]
    y = second(terms, True)
    check(equivariant(x) and equivariant(y), "W symmetry")
    check(not equivariant(first((1, 1), (0, 2), (1, 2))), "bad voltage accepted")
    fix, pair = kernel_words(y[:m]), kernel_words([r >> m for r in y[m:]])
    check((fix, pair) == ((2, 8), (4, 12)), "orbit codes")
    print("A2 blocks (nullity,d)", fix, pair)
    css_test("W37", x, y, dual, (8, 8, 6, 6))
    css_test(
        "I refit",
        first((2, 1), (1, 2), (1, 1)),
        second([(0, 0), (1, 3), (2, 3)], False),
        dual,
        (4, 8, 6, 6),
    )
    css_test("I fixed shifts", x, second(terms, False), dual, (4, 8, 6, 6))


def test_bicycle_equivalence(dims, x, y, ibm):
    """Try a common embedding of the IBM translation group with two offsets."""
    group = list(product(*(range(m) for m in dims)))

    def combine(a, k, b, j):
        return tuple((k * u + j * v) % m for u, v, m in zip(a, b, dims, strict=True))

    def add(a, b):
        return combine(a, 1, b, 1)

    def diff(a, b):
        return combine(a, 1, b, -1)

    for t, s in product(permutations(x), permutations(y)):
        u = diff(s[2], s[1])
        v = diff(t[2], t[1])
        alpha = diff(t[1], v)
        beta = diff(s[1], u)

        def image(i, j, u=u, v=v):
            return combine(u, i, v, j)

        if any(image(6, 0)) or any(image(0, 6)):
            continue
        if add(image(3, 0), alpha) != t[0] or add(image(0, 3), beta) != s[0]:
            continue
        sub = [image(i, j) for i, j in product(range(6), repeat=2)]
        if len(set(sub)) != 36:
            continue
        # Verify row and column permutations simultaneously for both checks.
        idx = {g: i for i, g in enumerate(group)}
        lift, _ = translation(dims)
        a, b = lift(x), lift(y)
        n = len(a)
        hx = [r | (w << n) for r, w in zip(a, b)]
        hz = [w | (r << n) for r, w in zip(columns(a, n), columns(b, n))]
        used = set()
        reps = []
        for g in group:
            if idx[g] in used:
                continue
            reps.append(g)
            src = [add(g, h) for h in sub]
            used.update(idx[h] for h in src)
            sigma = [idx[add(h, alpha)] for h in src] + [n + idx[add(h, beta)] for h in src]
            for k, h in enumerate(src):
                check(permute(ibm[0][k], sigma) == hx[idx[h]], "X equivalence")
                check(
                    permute(ibm[1][k], sigma) == hz[idx[add(add(h, alpha), beta)]], "Z equivalence"
                )
        check(len(reps) * 36 == len(used) == n, "coset partition")
        print("IBM direct sum", len(reps), "u,v,alpha,beta", u, v, alpha, beta, "reps", reps)
        return
    check(False, "no IBM translation equivalence")


def free_css():
    ibm = None
    for dims, x, y, k in [
        ((6, 6), [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)], 12),
        (
            (2, 2, 3, 3),
            [(0, 0, 0, 0), (1, 0, 2, 1), (0, 1, 1, 2)],
            [(1, 0, 2, 1), (0, 1, 2, 2), (1, 1, 2, 0)],
            12,
        ),
        (
            (2, 2, 3, 6),
            [(0, 0, 2, 2), (1, 0, 2, 1), (0, 1, 2, 0)],
            [(1, 0, 0, 5), (0, 1, 2, 4), (1, 1, 1, 3)],
            24,
        ),
    ]:
        if len(dims) == 4:
            check({v[:2] for v in y} == {(0, 1), (1, 0), (1, 1)}, "zero scalar")
        lift, inv = translation(dims)
        a, b = lift(x), lift(y)
        css_test("abelian " + str(dims), a, b, inv, (k, 6, 6, 6))
        if len(dims) == 2:
            ibm = (
                [r | (w << 36) for r, w in zip(a, b)],
                [w | (r << 36) for r, w in zip(columns(a, 36), columns(b, 36))],
            )
        else:
            test_bicycle_equivalence(dims, x, y, ibm)


def sturm_open(f, bound):
    """Distinct roots strictly between the two square roots of bound."""

    def sign(v):
        return int(v > 0) - int(v < 0)

    def at(g, side):
        a = sum(c * bound ** (i // 2) for i, c in enumerate(g) if not i % 2)
        b = side * sum(c * bound ** (i // 2) for i, c in enumerate(g) if i % 2)
        if a * b >= 0:
            return sign(a + b)
        return sign(a) * sign(a * a - bound * b * b)

    def variations(signs):
        s = [x for x in signs if x]
        return sum(a != b for a, b in pairwise(s))

    seq = [f, [i * f[i] for i in range(1, len(f))]]
    while True:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            c = Fraction(a[-1], b[-1])
            for i, v in enumerate(b, len(a) - len(b)):
                a[i] -= c * v
            while a and not a[-1]:
                a.pop()
        if not a:
            break
        seq.append([-x for x in a])
    check(at(f, -1) * at(f, 1) != 0, "Sturm endpoint")
    return tuple(variations(at(g, side) for g in seq) for side in (-1, 1))


def ihara(f, ell, b, excluded):
    # excluded are eigenvalues outside the block of interest.
    n = len(f) - 1
    left, right = sturm_open(f, 4 * ell)
    check(left - right == n, ("Ramanujan", ell, f, left, right))
    z = [0] * (2 * n + 1)
    for i, c in enumerate(f):
        for j in range(i + 1):
            z[n - i + 2 * j] += c * comb(i, j) * ell**j
    check(all(z[n + i] == z[n - i] * ell**i for i in range(n + 1)), "reciprocity")
    # Identity at more points than the degree, via a different determinant.
    for u in range(2 * len(b) + 1):
        a = [
            [(1 + ell * u * u) * int(i == j) - u * v for j, v in enumerate(row)]
            for i, row in enumerate(b)
        ]
        check(
            det(a)
            == prod(1 - x * u + ell * u * u for x in excluded)
            * sum(x * u**i for i, x in enumerate(z)),
            "determinant identity",
        )
    print("Sturm", ell, f, left, right, "Ihara", z)


def inertia(h):
    # Congruent elimination. A zero diagonal with nonzero off-diagonal
    # is handled by replacing a basis vector by a sum.
    pos = neg = 0
    h = [r[:] for r in h]
    while any(any(r) for r in h):
        k = next((i for i, r in enumerate(h) if r[i]), None)
        if k is None:
            i, k = next((i, j) for i, r in enumerate(h) for j, v in enumerate(r) if v)
            h[k] = [x + y for x, y in zip(h[k], h[i])]
            for row in h:
                row[k] += row[i]
        h[0], h[k] = h[k], h[0]
        for row in h:
            row[0], row[k] = row[k], row[0]
        d = h[0][0]
        check(d != 0, "congruence pivot")
        pos += d > 0
        neg += d < 0
        h = [
            [abs(d) * x - (1 if d > 0 else -1) * row[0] * v for x, v in zip(row[1:], h[0][1:])]
            for row in h[1:]
        ]
        div = gcd(*(v for r in h for v in r)) or 1
        h = [[x // div for x in r] for r in h]
    return pos, neg, len(h)


def joint(a, b, ell):
    n = len(a)

    def powers(m, d):
        ps = [eye(n)]
        for _ in range(d):
            ps.append(mat(ps[-1], m))
        return ps

    exps = list(product(range(4), range(3)))
    t = [[tr(mat(x, y)) for y in powers(b, 6)] for x in powers(a, 8)]

    def local(i, j):
        x, y = 8, 4 * ell
        return (
            t[i][j],
            x * t[i][j] - t[i + 2][j],
            y * t[i][j] - t[i][j + 2],
            x * y * t[i][j] - x * t[i][j + 2] - y * t[i + 2][j] + t[i + 2][j + 2],
        )

    h = [[local(i + r, j + s) for r, s in exps] for i, j in exps]
    signs = [inertia([[entry[k] for entry in row] for row in h]) for k in range(4)]
    check(all(p + q == n for p, q, _ in signs) and signs[0][1] == 0, "joint rank")
    size, x, y, xy = [p - q for p, q, _ in signs]
    counts = [exact(size + r * x + s * y + r * s * xy, 4) for s in (1, -1) for r in (1, -1)]
    print("Joint", 2, ell, signs, "quadrants", counts)
    check(counts == [8, 0, 0, 1], "joint signature")


def elliptic(p, bs, perm):
    a1, a2, a3, a4, a6 = {17: (1, -1, 1, -1, -14), 83: (1, 1, 1, 1, 0), 109: (1, -1, 0, -8, -7)}[p]
    b2, b4, b6 = a1 * a1 + 4 * a2, 2 * a4 + a1 * a3, a3 * a3 + 4 * a6
    b8 = exact(b2 * b6 - b4 * b4, 4)
    delta = 9 * b2 * b4 * b6 - b2 * b2 * b8 - 8 * b4**3 - 27 * b6**2
    c4 = b2 * b2 - 24 * b4
    check(delta == -(p ** (4 if p == 17 else 1)) and c4 % p, "multiplicative reduction")
    eigen = {}
    for l in (*bs, p):
        count = 1 + sum(
            (y * y + a1 * x * y + a3 * y - x**3 - a2 * x * x - a4 * x - a6) % l == 0
            for x, y in product(range(l), repeat=2)
        )
        eigen[l] = l + 1 - count
    check(abs(eigen[p]) == 1, "bad prime coefficient")
    # Find a nonzero vector on the rational T2 line by the adjugate.
    n = len(perm)
    m = [[x - int(i == j) * eigen[2] for j, x in enumerate(row)] for i, row in enumerate(bs[2])]
    for i in range(n):
        v = [(-1) ** j * det([r[:j] + r[j + 1 :] for r in m[:i] + m[i + 1 :]]) for j in range(n)]
        if any(v):
            break
    check(any(v) and [v[j] for j in perm] == [eigen[p] * x for x in v], "rational line")
    for l, b in bs.items():
        check(
            [sum(x * y for x, y in zip(row, v)) for row in b] == [eigen[l] * x for x in v],
            "common rational eigenvector",
        )
    print("Curve", p, delta, "a_l", eigen)
    return eigen


def run_brandt():
    data = {}
    maps = {l: eta_map(l) for l in (2, 3, 5, 7)}
    for p in (*[k for k in range(5, 84) if prime(k)], 97, 109):
        check(prime(p), "prime level")
        bs, perm, u = supersingular(p, maps if p in (17, 41, 83, 97, 109) else {2: maps[2]})
        data[p] = cusp, signs = split_cp(bs[2], perm)
        print("Cuspidal B2 by Frobenius", p, signs)
        if p < 37:
            check(perm == list(range(len(perm))), "smaller non-Ogg prime")
        if p < 83:
            # A single degree-six orbit would need a signed space of size six.
            if p == 71:
                check(
                    cusp == mul([-3, -4, 1, 1], [3, -5, 0, 1]) and discriminant(cusp) != 0,
                    "two distinct proper factors",
                )
            else:
                check(max(map(len, signs.values())) <= 6, "earlier large orbit")
        if p == 59:
            galois(cusp, [(5,), (1, 4), (1, 1, 1, 2)])
        if p in (37, 97, 109):
            check(u == [2] * ((p - 1) // 12), "uniform weights")
        if p in (17, 83, 109):
            eigen = elliptic(p, bs, perm)
        if p == 37:
            css_37(bs[2], perm)
            free_css()
        if p == 41:
            galois(cusp, [(3,)])
        if p == 83:
            f = signs[1]
            check(
                f == [-8, -12, 20, 7, -9, -1, 1]
                and signs[-1] == [1, 1]
                and sorted(u) == [2] * 6 + [4, 6],
                "83 splitting",
            )
            galois(f, [(6,), (1, 5), (1, 1, 1, 1, 2)])
            check(discriminant(f) == 579816704 and prime(197) and prime(11497), "sextic disc")
            integral_basis(f, 4 * 197 * 11497)
            for l in (2, 3):
                ihara(split_cp(bs[l], perm)[1][1], l, bs[l], [l + 1, eigen[l]])
        if p in (97, 109):
            c, f = signs[-1], signs[1]
            if p == 109:
                check(eigen[2] == 1 and not sum(f), "linear factor")
                f = [sum(f[i:]) for i in range(1, len(f))]
                for l, b in bs.items():
                    ihara(split_cp(b, perm)[0], l, b, [l + 1])
                for l in (3, 5):
                    joint(bs[2], bs[l], l)
            galois(c, [(3,)])
            real_cubic(c)
            integral_basis(c, 49)
            galois(f, [(4,), (1, 3), (1, 1, 2), (2, 2)])
            d = 2777 if p == 97 else 7537
            check(prime(d), "quartic prime discriminant")
            integral_basis(f, d)
    return data


# Rational Manin paths, with independent geometric operators at 2 and at p.


def ms_coordinates(p, reflection):
    inv = [pow(d, p - 2, p) for d in range(p)]

    def idx(c, d):
        return c * inv[d % p] % p if d % p else p

    # Sparse equations solved for their highest remaining index.
    rules = {}

    def relate(pairs):
        row = {}
        for i, w in pairs:
            row[i] = row.get(i, 0) + Fraction(w)
        while row:
            i = max(row)
            w = row.pop(i)
            if w:
                if i not in rules:
                    rules[i] = {j: Fraction(-v, w) for j, v in row.items() if v}
                    return
                for j, v in rules[i].items():
                    row[j] = row.get(j, 0) + v * w

    for i in range(p + 1):
        c, d = (i, 1) if i < p else (1, 0)
        relate([(i, 1), (idx(d, -c), 1)])
        relate([(i, 1), (idx(d, -c - d), 1), (idx(-c - d, c), 1)])
        relate([(i, 1), (idx(-c, d), -reflection)])

    free = [i for i in range(p + 1) if i not in rules]
    coord = []
    for i in range(p + 1):
        if i in rules:
            v = ms_combine([(w, coord[j]) for j, w in rules[i].items()], len(free))
        else:
            v = [int(i == j) for j in free]
        coord.append(v)
    return inv, free, coord


def ms_combine(terms, size):
    vec = [0] * size
    for x, v in terms:
        if x:
            for i, y in enumerate(v):
                vec[i] += x * y
    return vec


def ms_apply(cols, v):
    return ms_combine(zip(v, cols), len(cols))


def ms_add_path(hist, p, inv, a, b, w):
    # Convergents from infinity. The two consecutive denominators,
    # with the previous one signed for determinant 1, give the coset.
    prev, curr, sign = 1, 0, -1
    while b:
        quotient, rem = divmod(a, b)
        a, b = b, rem
        prev, curr = curr, quotient * curr + prev
        index = sign * curr * inv[prev % p] % p if prev % p else p
        hist[index] += w
        sign = -sign


def ms_operators(p, reflection):
    inv, free, coord = ms_coordinates(p, reflection)
    n = len(free)

    def push(operators):
        images = []
        for t in range(p + 1):
            start, end = ((0, 1), (1, t)) if t < p else ((1, 0), (0, 1))
            count = [0] * (p + 1)
            for a, b, c, d in operators:
                for s, (x, y) in ((-1, start), (1, end)):
                    ms_add_path(count, p, inv, a * x + b * y, c * x + d * y, s)
            images.append(ms_combine(zip(count, coord), n))
        cols = [images[t] for t in free]
        check(
            all(ms_apply(cols, x) == y for x, y in zip(coord, images)),
            "Manin descent on every path generator",
        )
        return cols

    eye = push([(1, 0, 0, 1)])
    check(eye == [[int(i == j) for i in range(n)] for j in range(n)], "Farey path identity")
    hecke = push([(2, 0, 0, 1), (1, 0, 0, 2), (1, 1, 0, 2)])
    fricke = push([(0, -1, p, 0)])
    check([ms_apply(fricke, x) for x in fricke] == eye, "Fricke square")
    check(
        [ms_apply(fricke, x) for x in hecke] == [ms_apply(hecke, x) for x in fricke],
        "Hecke Fricke commutation",
    )
    return inv, coord, hecke, fricke, eye


def ms_cp(hecke, fricke, eye, root):
    # Newton sums on the projector with numerator (1 - root * Fricke).
    power = eye
    traces = []
    for _ in range(len(eye) + 1):
        projtrace = sum(x[j] - root * ms_apply(fricke, x)[j] for j, x in enumerate(power))
        check(projtrace % 2 == 0, "integral projector trace")
        traces.append(projtrace // 2)
        power = [ms_apply(hecke, x) for x in power]
    deg = int(traces[0])
    check(0 <= deg <= len(eye), "projector dimension")
    desc = [1]
    for k in range(1, deg + 1):
        val = -sum(desc[i] * traces[k - i] for i in range(k))
        check(val % k == 0, "integral Newton coefficients")
        desc.append(val // k)
    return desc[::-1]


def ms_chi(d, a):
    # Kronecker symbol (d | a), a positive, using binary reciprocity.
    out = 1
    while a % 2 == 0:
        if d % 2 == 0:
            return 0
        if d % 8 in (3, 5):
            out = -out
        a //= 2
    d %= a
    while d:
        while d % 2 == 0:
            d //= 2
            if a % 8 in (3, 5):
                out = -out
        if d % 4 == a % 4 == 3:
            out = -out
        d, a = a % d, d
    return out if a == 1 else 0


def ms_winding(p, d, inv, coord):
    hist = [0] * (p + 1)
    # Paired residues give the same contribution in the minus quotient.
    for a in range(1, (1 - d) // 2):
        val = ms_chi(d, a)
        if val:
            ms_add_path(hist, p, inv, a, -d, 2 * val)
    return ms_combine(zip(hist, coord), len(coord[0]))


def ms_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def ms_fundamental(d):
    if d % 4 == 0 and (d // 4) % 4 in (2, 3):
        d //= 4
    elif d % 4 != 1:
        return False
    return all(d % (j * j) for j in range(2, isqrt(-d) + 1))


def ms_class_number(d):
    h = 0
    for a in range(1, isqrt((-d) // 3) + 1):
        for b in range(-a + 1, a + 1):
            c, r = divmod(b * b - d, 4 * a)
            if r == 0 and (c > a or c == a and b >= 0) and gcd(a, b, c) == 1:
                h += 1
    return h


def ms_product(a, b):
    return [
        sum(x * b[k - j] for j, x in enumerate(a) if 0 <= k - j < len(b))
        for k in range(len(a) + len(b) - 1)
    ]


def ms_modulus(p):
    m = (p - 1) // gcd(p - 1, 12)
    den = (2 if p % 4 == 3 else 1) * (3 if p % 3 == 2 else 1)
    check(12 * m == den * (p - 1) and (m % 2 == 0) == (p % 8 == 1), "mass denominator and parity")
    return m


def ms_split_tests(classes):
    # Direct Manin calculations with no Brandt input at 67 or 73.
    for p, d, a, quad in [(67, -24, 2, [-1, 1, 1]), (73, -31, 1, [-3, -1, 1])]:
        check(ms_chi(d, p) == -1 and classes[d] % ms_modulus(p) != 0, "inert test outside modulus")
        disc = quad[1] * quad[1] - 4 * quad[0]
        check(isqrt(disc) ** 2 != disc, "irreducible quadratic")
        for refl in (1, -1):
            inv, coord, t, w, eye = ms_operators(p, refl)
            factor = ms_product([-a, 1], quad)
            if refl == 1:
                factor = ms_product(factor, [-3, 1])
                v = [x - 3 * y for x, y in zip(ms_apply(t, coord[p]), coord[p])]
            else:
                v = ms_winding(p, d, inv, coord)
            check(ms_cp(t, w, eye, 1) == factor, "split even-sign polynomial")
            check(any(v) and ms_apply(w, v) == [-x for x in v], "split test root number")
            tv = ms_apply(t, v)
            line = any(ms_combine([(quad[0], v), (quad[1], tv), (1, ms_apply(t, tv))], len(v)))
            plane = any(x != a * y for x, y in zip(tv, v))
            check(
                (line, plane) == (refl == 1 or p == 73, refl == 1 or p == 67),
                "untwisted and twisted factors",
            )
            if refl == -1:
                print(
                    "Split obstruction",
                    p,
                    d,
                    "m",
                    ms_modulus(p),
                    "h",
                    classes[d],
                    "winding",
                    [str(x) for x in v],
                    "line,plane nonzero",
                    line,
                    plane,
                )


def run_manin(data):
    classes = {d: ms_class_number(d) for d in range(-3, -1500, -1) if ms_fundamental(d)}
    check(len(classes) == 457, "fundamental census")
    for d, h in classes.items():
        u = {-3: 3, -4: 2}.get(d, 1)
        check(
            h * d == u * sum(a * ms_chi(d, a) for a in range(1, -d)),
            "Dirichlet versus reduced forms",
        )
        if ms_prime(-d):
            check(h % 2 == 1, "prime genus")
    for p in range(5, 151):
        if ms_prime(p):
            ms_modulus(p)
    ms_split_tests(classes)
    for p in (67, 73):
        check(
            data[p][1][1]
            == (ms_product([-2, 1], [-1, 1, 1]) if p == 67 else ms_product([-1, 1], [-3, -1, 1])),
            "counterexample Brandt control",
        )
    for p, genus in ((17, 1), (41, 3), (83, 7), (97, 7)):
        cusp, by_root = data[p]
        m = ms_modulus(p)
        check(ms_product(by_root[1], by_root[-1]) == list(cusp), "Brandt signed product")
        for refl in (1, -1):
            inv, coord, t, w, eye = ms_operators(p, refl)
            check(len(eye) == genus + int(refl == 1), "Manin dimension")
            signed = {s: ms_cp(t, w, eye, s) for s in (1, -1)}
            for s, charpoly in signed.items():
                target = list(by_root[s])
                if refl == 1 and s == 1:
                    target = ms_product(target, [-3, 1])
                check(charpoly == target, ("Manin versus Brandt", p, refl, s))
            print(
                "Manin",
                p,
                "reflection",
                refl,
                "dimension",
                len(eye),
                "T2 indexed by minus Fricke",
                signed,
            )
            if refl == 1:
                ordinary = [x - 3 * y for x, y in zip(ms_apply(t, coord[p]), coord[p])]
                check(
                    any(ordinary) and ms_apply(w, ordinary) == [-x for x in ordinary],
                    "untwisted winding in positive-root cusp factor only",
                )
        if p == 41:
            f = by_root[1]
            check(
                len(f) == 4
                and abs(f[0]) == f[3] == 1
                and all(sum(x * a**j for j, x in enumerate(f)) for a in (-1, 1)),
                "41 irreducible cubic",
            )
        # The last reflection above is minus. Each nonempty root part here
        # has one irreducible polynomial, so nonzero vectors are cyclic.
        windows = {-1: [], 1: []}
        for d, h in classes.items():
            split = ms_chi(d, p)
            check(split % p == pow(d, (p - 1) // 2, p), "Euler sign control")
            if split:
                v = ms_winding(p, d, inv, coord)
                check(ms_apply(w, v) == [split * x for x in v], "Fricke twist sign")
                windows[split].append((d, any(v)))
                if split == -1 and not any(v):
                    check(h % m == 0, "simultaneous inert vanishing obstruction")
        inert, split = windows[-1], windows[1]
        iz = [(d, classes[d]) for d, nz in inert if not nz]
        sz = [(d, classes[d]) for d, nz in split if not nz]
        counts = len(inert), len(split), len(iz), len(sz)
        expected = {
            17: (212, 218, 41, 218),
            41: (221, 224, 4, 224),
            83: (222, 229, 0, 45),
            97: (224, 227, 0, 3),
        }
        check(counts == expected[p], ("Manin census", p))
        print("Twist", p, "m", m, "inert split zero-inert zero-split", counts)
        if p in (17, 41):
            primes = [nz for d, nz in inert if d < -4 and ms_prime(-d)]
            comp = [nz for d, nz in inert if d < -4 and not ms_prime(-d)]
            check(len(primes) == 63 and all(primes) and dict(inert)[-3], "prime nonvanishing")
            check(
                len(comp) == (148 if p == 17 else 157) and comp.count(False) == len(iz),
                "inert composite totals",
            )
            witness = -228 if p == 17 else -724
            check(classes[witness] == m and dict(inert)[witness], "converse refutation")
            print(
                "Inert D below -4",
                p,
                len(primes),
                "primes",
                len(comp),
                "composites",
                "zeros (D,h)",
                iz,
                "converse fails at",
                witness,
            )
        if p == 17:
            check(m == 4 and iz[0] == (-39, 4), "level 17 sharp modulus")
        if p == 41:
            check(
                m == 10 and iz == [(d, 20) for d in (-776, -1124, -1284, -1495)],
                "41 zeros and class numbers",
            )
        if p == 83:
            check(
                sz[0] == (-20, 2)
                and all(dict(inert)[d] for d in (-7, -11, -23))
                and all(dict(split)[d] for d in (-8, -19, -24)),
                "83 controls",
            )
            print("83 first split zero (D,h)", sz[0])
        if p == 97:
            check(
                sz == [(-727, 13), (-1412, 16), (-1487, 37)]
                and [ms_prime(-d) for d, _ in sz] == [True, False, True],
                "97 split zeros",
            )
            check(
                all(dict(inert)[d] for d in (-7, -15, -19, -20))
                and all(dict(split)[d] for d in (-3, -4, -8, -11)),
                "97 controls",
            )
            print("97 split zeros (D,h)", sz, "97a twist root number +1")


# Pure Boolean relation calculations on the two CFI encodings.


def cf_bits(w):
    while w:
        low = w & -w
        yield low.bit_length() - 1
        w ^= low


def cf_pair(a, b):
    return (a, b) if a < b else (b, a)


def cf_bases():
    """Construct the finite test families by graph operations."""

    def polygon(*vertices):
        return set(zip(vertices, vertices[1:] + vertices[:1]))

    def complete(*vertices):
        return set(combinations(vertices, 2))

    def biclique(m, n):
        return set(product(range(m), range(m, m + n)))

    tetra = complete(*range(4))
    tri = polygon(0, 1, 2)
    ring = polygon(1, 2, 3, 4)
    spoke = {(0, v) for v in range(1, 5)}
    yield "C3", tri
    yield "C4", polygon(0, 1, 2, 3)
    yield "diamond", tetra - {(2, 3)}
    for d in (3, 4, 6):
        yield "K2" + str(d), biclique(2, d)
    yield (
        "theta",
        {(0, i) for i in (2, 4, 6)} | {(i, i + 1) for i in (2, 4, 6)} | {(i, 1) for i in (3, 5, 7)},
    )
    yield "fan", ring - {(4, 1)} | spoke
    yield "sun", tri | {(i + 3, v) for i in range(3) for v in (i, (i + 1) % 3)}
    yield "K4", tetra
    yield "K33", biclique(3, 3)
    yield "wheel", ring | spoke
    yield "wedge", tetra | complete(0, 4, 5, 6)
    yield "bridge", tetra | complete(4, 5, 6, 7) | {(0, 4)}
    yield "prism", tri | polygon(3, 4, 5) | {(i, i + 3) for i in range(3)}
    yield "oct", complete(*range(6)) - {(i, 5 - i) for i in range(3)}
    yield "cube", {(i, i ^ s) for i in range(8) for s in (1, 2, 4)}
    yield "wagner", polygon(*range(8)) | {(i, i + 4) for i in range(4)}
    yield "petersen", (polygon(*range(5)) | polygon(5, 7, 9, 6, 8) | {(i, i + 5) for i in range(5)})
    for k in (1, 6):
        old = sorted(tetra)[:k]
        yield "sub" + str(k), tetra - set(old) | {(v, i + 4) for i, e in enumerate(old) for v in e}


def cf_width(edges, n, removed=()):
    """Eliminate all possible next vertices. Fill depends only on survivors."""
    base = [0] * n
    for a, b in edges:
        base[a] |= 1 << b
        base[b] |= 1 << a
    memo = {0: 0}

    def optimum(alive, nbr):
        if alive not in memo:
            bound = n
            for v in cf_bits(alive):
                links = nbr[v] & alive
                d = links.bit_count()
                if d < bound:
                    step = nbr.copy()
                    for u in cf_bits(links):
                        step[u] |= links ^ (1 << u)
                    bound = min(bound, max(d, optimum(alive ^ (1 << v), step)))
            memo[alive] = bound
        return memo[alive]

    return optimum(((1 << n) - 1) ^ sum(1 << i for i in removed), base)


class CFGraph:
    """Local even subsets, with edge bits indexed globally."""

    def __init__(self, edges, twist, expanded):
        self.e = edges
        self.twist = twist
        self.n = max(max(x) for x in edges) + 1
        self.F = [[] for _ in range(self.n)]
        self.code = {}
        self.ports = {}
        for u, fiber in enumerate(self.F):
            members = [0]
            for t, e in enumerate(edges):
                if u in e:
                    members += [m | (1 << t) for m in members]
            for m in members:
                if not m.bit_count() % 2:
                    self.code[u, m] = len(self.code)
                    fiber.append(self.code[u, m])
        count = len(self.code)
        if expanded:
            for t in range(len(edges)):
                for b in (0, 1):
                    self.ports[t, b] = count + len(self.ports)
        self.A = [0] * (count + len(self.ports))

        def join(x, y):
            self.A[x] |= 1 << y
            self.A[y] |= 1 << x

        for t, (u, v) in enumerate(edges):
            for b in (0, 1):
                sides = [
                    [j for (x, m), j in self.code.items() if x == y and self.bit(y, m, t) == b]
                    for y in (u, v)
                ]
                if expanded:
                    for j in sides[0] + sides[1]:
                        join(j, self.ports[t, b])
                else:
                    for x, y in product(*sides):
                        join(x, y)
        self.perms = None
        self.cases = {}

    def bit(self, u, m, t):
        return ((m >> t) ^ (self.twist and t == 0 and self.e[t][1] == u)) & 1

    def lift(self, perm, delta):
        # Find actual permutations. Verify each before using it for symmetry.
        edge_image = [self.e.index(cf_pair(perm[i], perm[j])) for i, j in self.e]

        def relabel(m):
            return sum(1 << edge_image[t] for t in cf_bits(m))

        p = [self.code[perm[v], relabel(m ^ delta[v])] for v, m in self.code]
        for t, b in self.ports:
            u = self.e[t][0]
            j = edge_image[t]
            p.append(self.ports[j, b ^ self.bit(perm[u], relabel(delta[u]), j)])
        check(
            sorted(p) == list(range(len(self.A)))
            and all(
                sum(1 << p[j] for j in cf_bits(r)) == self.A[p[i]] for i, r in enumerate(self.A)
            ),
            "invalid CFI symmetry",
        )
        return p

    def generators(self):
        # Cycle flips by elimination of the binary incidence matrix.
        n = self.n
        span = {}
        neighbors = [set() for _ in range(n)]
        for t, (u, v) in enumerate(self.e):
            neighbors[u].add(v)
            neighbors[v].add(u)
            vec = (1 << u) | (1 << v)
            edges = 1 << t
            while vec and vec.bit_length() in span:
                a, b = span[vec.bit_length()]
                vec ^= a
                edges ^= b
            if vec:
                span[vec.bit_length()] = vec, edges
            else:
                yield self.lift(
                    range(n),
                    [sum(1 << j for j in cf_bits(edges) if i in self.e[j]) for i in range(n)],
                )

        def extend(prefix):
            v = len(prefix)
            if v == n:
                return prefix
            for w in range(n):
                if (
                    w not in prefix
                    and len(neighbors[w]) == len(neighbors[v])
                    and all(
                        (a in neighbors[v]) == (b in neighbors[w]) for a, b in enumerate(prefix)
                    )
                ):
                    result = extend(prefix + [w])
                    if result:
                        return result
            return None

        for v, row in enumerate(neighbors):
            for w in range(v + 1, n):
                if len(row) != len(neighbors[w]) or any(
                    (i in row) != (i in neighbors[w]) for i in range(v)
                ):
                    continue
                perm = extend(list(range(v)) + [w])
                if perm:
                    # Move the defect along a path in the line graph.
                    delta = [0] * n
                    if self.twist:
                        paths = {0: delta}
                        todo = [0]
                        for a in todo:
                            u, z = self.e[a]
                            if cf_pair(perm[u], perm[z]) == self.e[0]:
                                delta = paths[a]
                                break
                            for b, e in enumerate(self.e):
                                for i in (u, z):
                                    if b not in paths and i in e:
                                        paths[b] = paths[a].copy()
                                        paths[b][i] ^= (1 << a) | (1 << b)
                                        todo.append(b)
                    yield self.lift(perm, delta)

    def tuples(self, k):
        if k not in self.cases:
            if self.perms is None:
                self.perms = list(self.generators())
            seen = set()
            reps = []
            for a in product(range(len(self.A)), repeat=k):
                if a in seen or len(set(a)) < k:
                    continue
                queue = [a]
                seen.add(a)
                for item in queue:
                    for p in self.perms:
                        b = tuple(p[j] for j in item)
                        if b not in seen:
                            seen.add(b)
                            queue.append(b)
                reps.append((a, len(queue)))
            self.cases[k] = reps
        return self.cases[k]


def cf_atoms(left, right, x=(), y=(), identity=False):
    """Common atom refinement with sets of ordered factor pairs, no counts."""
    n = len(left.A)
    if len(x) == 2 and ((left.A[x[0]] >> x[1]) ^ (right.A[y[0]] >> y[1])) & 1:
        return True, 0, 0
    both = []
    for g, names in ((left, x), (right, y)):
        pins = {v: i + 3 for i, v in enumerate(names)}
        both.append(
            [
                [pins.get(i, 2 * identity) if i == j else ((row >> j) & 1) for j in range(n)]
                for i, row in enumerate(g.A)
            ]
        )
    previous = None
    while True:
        s, t = ({value for row in matrix for value in row} for matrix in both)
        if s != t or len(s) == previous:
            return s != t, len(s), len(t)
        previous = len(s)
        width = max(s).bit_length() + 1
        table = {}
        for index, matrix in enumerate(both):
            cols = list(zip(*matrix))
            step = []
            for row in matrix:
                # The integer tags encode names of colors, never multiplicities.
                shifted = [v << width for v in row]
                step.append(
                    [
                        table.setdefault(
                            (old, frozenset(a | b for a, b in zip(shifted, col))), len(table)
                        )
                        for old, col in zip(row, cols)
                    ]
                )
            both[index] = step


def cf_separates(g, h, pins, identity=False):
    return all(cf_atoms(g, h, pins, target, identity)[0] for target, _ in h.tuples(len(pins)))


def cf_rel_prod(L, R):
    memo = {0: 0}
    result = []
    for r in L:
        if r not in memo:
            value = 0
            for i in cf_bits(r):
                value |= R[i]
            memo[r] = value
        result.append(memo[r])
    return tuple(result)


class CFProgram:
    """No edge colors or equality terminal. Each named base color is unary."""

    def __init__(self, n, pins):
        self.keys = [("A", 0)] + [("C", v) for v in range(n)] + [("P", v) for v in pins]
        self.gates = []
        self.address = {key: i for i, key in enumerate(self.keys)}
        self.trace = []
        na = self.neg(0)
        self.top = self.neg(self.nor(na, 0))
        self.eq = self.nor(self.path(0, na), self.path(na, 0))
        self.d = {v: self.meet(self.address["C", v], self.eq) for v in range(n)}
        self.ends = []

    def gate(self, kind, u, v):
        if (kind, u, v) not in self.address:
            self.address[kind, u, v] = len(self.address)
            self.gates.append((kind, u, v))
        return self.address[kind, u, v]

    def nor(self, u, v):
        return self.gate("NOR", min(u, v), max(u, v))

    def neg(self, u):
        return self.nor(u, u)

    def meet(self, u, v):
        return self.nor(self.neg(u), self.neg(v))

    def path(self, u, *parts):
        for v in parts:
            u = self.gate("COMP", u, v)
        return u

    def same(self, u, v):
        ab = self.nor(u, v)
        return self.nor(self.nor(u, ab), self.nor(v, ab))

    def evaluate(self, graph, choices):
        n = len(graph.A)
        mask = (1 << n) - 1
        data = []
        for kind, v in self.keys:
            if kind == "A":
                data.append(tuple(graph.A))
            elif kind == "C":
                data.append(tuple(mask if i in graph.F[v] else 0 for i in range(n)))
            else:
                check(kind == "P" and choices[v] in graph.F[v], "pin sort")
                data.append(tuple(mask if i == choices[v] else 0 for i in range(n)))
        for op, x, y in self.gates:
            if op == "NOR":
                data.append(tuple(mask ^ (a | b) for a, b in zip(data[x], data[y])))
            else:
                check(op == "COMP", "unlicensed gate")
                data.append(cf_rel_prod(data[x], data[y]))
        check(data[self.eq] == tuple(1 << i for i in range(n)), "twin obstruction")
        result = data[self.result]
        check(result in ((mask,) * n, (0,) * n), "Boolean output")
        return bool(result[0])


def cf_compile(edges, n, pins, exercise_loop=False):
    """Emit two directed gates for each undirected relation as needed."""
    p = CFProgram(n, pins)
    d = p.d
    active = sorted(set(range(n)) - set(pins))
    square = p.path(0, 0)
    for v in pins:
        d[v] = p.meet(d[v], p.address["P", v])
    bundles = []

    def pair(x, y, xy, yx):
        bundles.append((cf_pair(x, y), (xy, yx) if x <= y else (yx, xy)))

    def read(item, x):
        (a, b), (f, r) = item
        return p.path(d[a], f, d[b]) if x == a else p.path(d[b], r, d[a])

    def shrink(x, r):
        d[x] = p.meet(d[x], p.path(r, p.top))

    for u, v in edges:
        if u in pins and v in pins:
            p.ends.append(p.path(d[u], square, d[v]))
        elif u in pins:
            shrink(v, p.path(square, d[u]))
        elif v in pins:
            shrink(u, p.path(square, d[v]))
        else:
            pair(u, v, square, square)
    while active:
        loops = [i for i in bundles if i[0][0] == i[0][1]]
        doubles = [(a, b) for a, b in combinations(bundles, 2) if a[0] == b[0]]
        if loops:
            j = loops[0]
            bundles.remove(j)
            x = j[0][0]
            d[x] = p.meet(d[x], read(j, x))
            p.trace.append("LOOP")
        elif doubles and not exercise_loop:
            i, j = doubles[0]
            bundles.remove(i)
            bundles.remove(j)
            x, y = i[0]
            pair(x, y, *(p.same(read(i, v), read(j, v)) for v in (x, y)))
            p.trace.append("PAR")
        else:

            def incident(x):
                return [j for j in bundles if x in j[0]]

            v = min(active, key=lambda u: len(incident(u)))
            local = incident(v)
            if len(local) > 2:
                core = {j[0] for j in bundles}
                if len(active) == 4:
                    check(core == set(combinations(active, 2)), "K4 core")
                return None, tuple(active)
            active.remove(v)
            nbr = []
            for j in local:
                bundles.remove(j)
                nbr.append(next(x for x in j[0] if x != v))
            if not nbr:
                p.ends.append(d[v])
                p.trace.append("ROOT")
            elif len(nbr) == 1:
                shrink(nbr[0], read(local[0], nbr[0]))
                p.trace.append("D1")
            else:
                a, b = local
                x, y = nbr
                pair(x, y, p.path(read(a, x), read(b, v)), p.path(read(b, y), read(a, v)))
                p.trace.append("D2")
    p.result = p.top
    for j in p.ends:
        p.result = p.meet(p.result, p.path(p.top, j, p.top))
    return p, ()


def cf_check_program(edges, pins, loop=False):
    networks = [CFGraph(edges, t, True) for t in (0, 1)]
    program, core = cf_compile(edges, networks[0].n, pins, loop)
    if program is None:
        return core
    sizes = []
    for net in networks:
        # Independent reference semantics from exhaustive global edge assignments.
        legal = set()
        inc = [sum(1 << t for t, e in enumerate(edges) if v in e) for v in range(net.n)]
        for bits in range(1 << len(edges)):
            labels = [(bits ^ (net.twist and i == edges[0][1])) & a for i, a in enumerate(inc)]
            if all(m.bit_count() % 2 == 0 for m in labels):
                legal.add(tuple(net.code[i, labels[i]] for i in pins))
        total = 0
        for a in product(*(net.F[v] for v in pins)):
            total += 1
            check(program.evaluate(net, dict(zip(pins, a))) == (a in legal), "SP parity")
        check((not legal) == bool(net.twist), "CFI parity switch")
        sizes.append((len(legal), total))
    return len(program.gates), sorted(set(program.trace)), sizes


def cf_twins(graph):
    n = len(graph.A)
    mask = (1 << n) - 1
    a = graph.A
    other = [mask ^ r for r in a]
    f = cf_rel_prod(a, other)
    b = cf_rel_prod(other, a)
    e = [mask ^ (x | y) for x, y in zip(f, b)]
    check(
        all(z == sum(1 << j for j in range(n) if a[i] == a[j]) for i, z in enumerate(e)),
        "open neighborhoods",
    )
    return sum((z >> (i + 1)).bit_count() for i, z in enumerate(e))


def run_cfi():
    cases = {name: sorted({cf_pair(*p) for p in graph}) for name, graph in cf_bases()}
    thin = ("C3", "C4", "diamond", "K23", "K24", "K26", "theta", "fan", "sun")
    sp = {name: () for name in thin}
    sp.update({name: (0,) for name in ("K4", "K33", "wheel", "wedge", "prism")})
    sp.update({name: (0, 1) for name in ("oct", "cube", "wagner")})
    sp.update(bridge=(0, 4), petersen=(0, 2), sub6=(4,), sub1=(4,))
    counts = {name: 0 for name in ("LOOP", "D1", "D2", "PAR", "ROOT")}
    legal_total = pin_total = 0
    for name, edges in cases.items():
        g, h = (CFGraph(edges, t, False) for t in (0, 1))
        n = g.n
        pins = sp[name]
        width = cf_width(edges, n)
        mod = next(
            k
            for k in range(n + 1)
            if any(cf_width(edges, n, r) <= 2 for r in combinations(range(n), k))
        )
        check(cf_width(edges, n, pins) <= 2, "invalid deletion set")
        size, trace, trials = cf_check_program(edges, pins)
        legal_total += trials[0][0]
        pin_total += trials[0][1]
        for op in trace:
            counts[op] += 1
        print("CFI", name, "tw,mod", width, mod, "S", pins, "gates", size, "accepted,total", trials)
        if name in thin:
            check(mod == 0 and cf_atoms(g, h, identity=True)[0], "thin base")
            if name in ("K24", "K26"):
                check(len(g.A) == (24 if name == "K24" else 76), "compact size")
                t = cf_twins(g), cf_twins(h)
                check(t == ((8 if name == "K24" else 32), 0), "twin counts")
                check(cf_atoms(g, h) == (False, 5, 5) and cf_separates(g, h, (0,)), "compact k=1")
                check(cf_atoms(g, h, identity=True) == (True, 5, 4), "identity repair")
                u, v = (CFGraph(edges, bit, True) for bit in (0, 1))
                check(
                    cf_twins(u) == cf_twins(v) == 0 and cf_atoms(u, v) == (True, 26, 30),
                    "incidence repair",
                )
                print(
                    " compact twins",
                    t,
                    "bare 5=5 k*=1, with I 5 vs 4, incidence",
                    len(u.A),
                    "bare 26 vs 30",
                )
            continue
        if name in ("K4", "K33", "cube", "petersen"):
            continue
        check(
            mod == len(pins) and width == (4 if name in ("oct", "wagner") else 3), "width boundary"
        )
        check(cf_twins(g) == cf_twins(h) == 0, "diagonal definability")
        sep0, c0, c1 = cf_atoms(g, h)
        check(not sep0 and c0 == c1, "unexpected k=0 separation")
        if name in ("wheel", "prism"):
            check(c0 == (13 if name == "wheel" else 8), "k=0 atoms")
        single = [
            (a[0], k, [b[0] for b, _ in h.tuples(1) if not cf_atoms(g, h, a, b)[0]])
            for a, k in g.tuples(1)
        ]
        print(" bare k=0 tie", c0, "k=1 (id,size,ties)", single)
        if name == "wedge":
            check(all(bool(tie) == (x not in g.F[0]) for x, _, tie in single), "cut")
        elif name == "bridge":
            check(single == [(0, 8, [4]), (4, 8, [0]), (8, 24, [8])], "bridge orbits")
            check(cf_atoms(g, h, (0, 8), (20, 28)) == (False, 317, 317), "same side")
            check(cf_separates(g, h, (0, 20)), "cross bridge")
        elif name in ("oct", "wagner"):
            check(all(tie for _, _, tie in single), "one-pin blindness")
            check(cf_separates(g, h, (0, g.F[1 if name == "oct" else 4][0])), "two pins")
            if name == "oct":
                anti = (0, g.F[5][0])
                check(cf_atoms(g, h, anti, (0, 1)) == (False, 209, 209), "antipodes")
                u, v = (CFGraph(edges, bit, True) for bit in (0, 1))
                check(cf_separates(u, v, anti), "incidence antipodes")
                print(
                    " oct 209=209 repaired, ordered incidence targets",
                    sum(k for _, k in v.tuples(2)),
                )
        else:
            check(all(not tie for _, _, tie in single), "single-pin witness")
    check((len(cases), legal_total, pin_total) == (21, 129, 241), "SP coverage")
    size, trace, _ = cf_check_program(cases["C3"], (), True)
    check("LOOP" in trace and all(counts[key] for key in counts if key != "LOOP"), "rule coverage")
    print("SP rule use", sorted(counts.items()), "extra C3 schedule", size, trace)
    for name, pins in (("wedge", (1,)), ("bridge", (0, 1)), ("petersen", (0, 1))):
        edges = cases[name]
        core = cf_check_program(edges, pins)
        check(
            len(core) == 4 and cf_width(edges, 1 + max(max(e) for e in edges), pins) > 2,
            "expected obstruction",
        )
        print("SP reject", name, pins, "K4 minor", core)


def pg_frame():
    return [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]


def pg_arcs():
    tails = {
        11: [(5, 6), (9, 4), (6, 2)],
        13: [(6, 7), (3, 11), (4, 10), (12, 3)],
        17: [(13, 5), (15, 16), (11, 13), (2, 8), (12, 11), (16, 7)],
        19: [(9, 3), (6, 9), (3, 6), (4, 12), (10, 2), (11, 8)],
        23: [(13, 4), (9, 19), (21, 16), (4, 21), (8, 3), (20, 6)],
        37: [
            (27, 18),
            (20, 33),
            (7, 5),
            (34, 7),
            (21, 31),
            (5, 24),
            (30, 19),
            (31, 8),
            (32, 14),
            (23, 12),
            (3, 16),
            (18, 27),
        ],
        59: [
            (26, 49),
            (51, 25),
            (12, 34),
            (28, 51),
            (33, 32),
            (2, 28),
            (9, 56),
            (55, 9),
            (7, 33),
            (20, 8),
            (29, 58),
            (50, 40),
            (23, 29),
            (16, 17),
            (32, 54),
            (4, 39),
            (30, 44),
            (36, 10),
        ],
    }
    arcs = {q: pg_frame() + [(1, y, z) for y, z in more] for q, more in tails.items()}
    arcs[29] = [
        (1, y, z)
        for y, z in [
            (0, 0),
            (20, 7),
            (1, 5),
            (14, 24),
            (9, 5),
            (3, 10),
            (17, 26),
            (17, 21),
            (11, 16),
            (11, 25),
        ]
    ]
    arcs[29] += [(0, 1, 6), (1, 9, 27), (1, 18, 7)]
    # Cyclic actions specified by (order, diagonal entries, fixed points, seeds).
    specs = {
        41: (5, 10, 18, [0], [(5, 3), (2, 3), (2, 6)]),
        43: (7, 41, 4, [0, 2], [(1, 1), (3, 41)]),
        47: (
            2,
            46,
            1,
            [2, 0],
            [(3, 2), (4, 12), (9, 35), (16, 11), (20, 10), (6, 9), (12, 38), (18, 5)],
        ),
        53: (
            2,
            52,
            1,
            [2, 0],
            [
                (10, 46),
                (13, 34),
                (18, 20),
                (3, 43),
                (14, 17),
                (20, 15),
                (25, 51),
                (16, 24),
                (6, 40),
            ],
        ),
        61: (5, 9, 58, [], [(6, 32), (1, 41), (1, 51), (26, 5)]),
        67: (11, 64, 9, [], [(1, 1), (1, 9)]),
        71: (10, 14, 66, [1, 2], [(1, 1), (49, 52)]),
    }
    for q, (m, a, b, fixed, seeds) in specs.items():
        points = [pg_frame()[t] for t in fixed]
        for y, z in seeds:
            points.extend((1, y * pow(a, t, q) % q, z * pow(b, t, q) % q) for t in range(m))
        image = [(x, a * y % q, b * z % q) for x, y, z in points]
        # Fixed points on coordinate axes need projective normalization.
        check({pg_norm(v, q) for v in image} == set(points), "cyclic action")
        check(pow(a, m, q) == pow(b, m, q) == 1, "cyclic order")
        check(len(set(points)) == len(points), "disjoint full orbits")
        arcs[q] = points
    return arcs


def pg_norm(v, q):
    c = next(t for t in v if t % q)
    s = pow(c, q - 2, q)
    return tuple(t * s % q for t in v)


def pg_dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def pg_cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def pg_plane(q):
    check(q >= 2 and all(q % d for d in range(2, isqrt(q) + 1)), "prime plane")
    return (
        [(1, y, z) for y, z in product(range(q), repeat=2)]
        + [(0, 1, z) for z in range(q)]
        + [(0, 0, 1)]
    )


def pg_chart(frame, q):
    # Projective coordinates relative to an ordered frame.
    a, b, c, d = frame
    M = []
    for row in (pg_cross(b, c), pg_cross(c, a), pg_cross(a, b)):
        scale = pg_dot(row, d) % q
        check(scale != 0, "bad frame")
        M.append(tuple(t * pow(scale, q - 2, q) % q for t in row))
    return lambda p: pg_norm([pg_dot(r, p) for r in M], q)


def pg_singer(arc):
    first, second = pg_chart(arc[:4], 29), pg_chart(arc[1:5], 29)
    index = {second(p): p for p in pg_plane(29)}

    def act(p):
        return index[first(p)]

    check([act(p) for p in arc] == arc[1:] + arc[:1], "Singer orbit")
    for p in index:
        x = p
        for i in range(1, 14):
            x = act(x)
            check((x == p) == (i == 13), "order 13 on entire plane")


def pg_classify():
    q = 17
    pts = pg_plane(q)
    N = len(pts)
    index = {p: i for i, p in enumerate(pts)}
    beam = [[0] * N for _ in pts]
    for line in pts:
        on = [i for i, p in enumerate(pts) if pg_dot(line, p) % q == 0]
        check(len(on) == 18, "line cardinality")
        mask = sum(1 << i for i in on)
        for i, j in combinations(on, 2):
            check(not beam[i][j], "unique join")
            beam[i][j] = beam[j][i] = mask
    frame = tuple(index[p] for p in pg_frame())
    free = (1 << N) - 1
    for i, j in combinations(frame, 2):
        free &= ~beam[i][j]
    pool = [i for i in range(N) if free >> i & 1]
    charts = [pg_chart(s, q) for s in permutations(pg_frame())]
    five = {min(index[chart(pts[i])] for chart in charts) for i in pool}
    check((len(pool), len(five)) == (210, 11), "frame extras")
    raw = {(i, j) for i, j in combinations(pool, 2) if all(beam[i][v] >> j & 1 == 0 for v in frame)}
    seen = set()
    reps = []
    for pair in sorted(raw):
        if pair in seen:
            continue
        six = frame + pair
        orbit = set()
        for order in permutations(six, 4):
            chart = pg_chart([pts[j] for j in order], q)
            orbit.add(tuple(sorted(index[chart(pts[j])] for j in six if j not in order)))
        check(min(orbit) == pair and orbit <= raw and not (orbit & seen), "six-arc orbit")
        seen.update(orbit)
        reps.append(six)
    check(seen == raw and len(reps) == 74, "complete frame partition")
    visits = [0] * 4
    min_open = [N] * 3
    caps = [0, 0]

    def expand(arc, available, start):
        depth = len(arc) - 6
        visits[depth] += 1
        min_open[depth] = min(min_open[depth], available.bit_count())
        check(available != 0, "unexpected complete small arc")
        eligible = available & -(1 << start)
        if depth == 1:
            # Measure the marginal-gain bound independently of the unpruned search.
            gains = []
            choices = eligible
            while choices:
                bit = choices & -choices
                choices -= bit
                row = beam[bit.bit_length() - 1]
                cover = 0
                for a in arc:
                    cover |= row[a]
                gains.append((bit, cover, (cover & available).bit_count()))
            threshold = available.bit_count() - (q - 1)
            for (_, r, g), (s, _, h) in combinations(gains, 2):
                if r & s:
                    continue
                caps[int(g + h >= threshold)] += 1
        if depth == 2:
            # Intersect all necessary and sufficient sets of closing points.
            visits[3] += eligible.bit_count()
            rest = available
            while eligible and rest:
                bit = rest & -rest
                rest -= bit
                row = beam[bit.bit_length() - 1]
                cover = 0
                for a in arc:
                    cover |= row[a]
                eligible &= cover
            check(not eligible, "complete 9-arc found")
            return
        while eligible:
            bit = eligible & -eligible
            eligible -= bit
            i = bit.bit_length() - 1
            updated = available
            for v in arc:
                updated &= ~beam[i][v]
            expand(arc + (i,), updated, i + 1)

    for arc in reps:
        available = (1 << N) - 1
        for i, j in combinations(arc, 2):
            available &= ~beam[i][j]
        expand(arc, available, 0)
    check(len(raw) == 16485 and visits == [74, 7703, 233312, 2308831], "branch totals")
    check(sum(caps) == visits[3] and caps[1] > 0, "unpruned cover replay")
    print("PG17 rejected and retained pairs rechecked", caps)
    print(
        "PG17 frame pairs, classes, nodes 6..9, minimum free 6..8",
        len(raw),
        len(reps),
        visits,
        min_open,
    )


def pg_syndromes(q, arc):
    k = len(arc)
    singles = [tuple((a * t) % q for t in p) for p in arc for a in range(1, q)]
    check(len(set(singles)) == k * (q - 1), "distinct weight-one syndromes")
    one, two = set(singles), set()
    for i, j in combinations(range(k), 2):
        for x, y, z in singles[i * (q - 1) : (i + 1) * (q - 1)]:
            for u, v, w in singles[j * (q - 1) : (j + 1) * (q - 1)]:
                two.add(((x + u) % q, (y + v) % q, (z + w) % q))
    check(not (one & two) and (0, 0, 0) not in two, "syndrome separation")
    dist = [0] * 4
    for s in product(range(q), repeat=3):
        dist[0 if s == (0, 0, 0) else 1 if s in one else 2 if s in two else 3] += 1
    check(dist[0] == 1 and dist[2] and sum(dist) == q**3, "syndrome partition")
    return dist


def pg_matvec(A, x):
    return [sum(t * u for t, u in zip(row, x)) for row in A]


def pg_positive(A):
    B = [list(row) for row in A]
    last = 1
    for i in range(len(B)):
        lead = B[i][i]
        check(lead > 0, "positive leading minor")
        for a in range(i + 1, len(B)):
            for b in range(i + 1, len(B)):
                v, r = divmod(lead * B[a][b] - B[i][b] * B[a][i], last)
                check(r == 0, "Bareiss division")
                B[a][b] = v
        last = lead


def pg_krylov(A, scale, linear, cubic):
    # A is scale times the rational operator. Compute with integer vectors.
    coeff = [c * linear[0] + d * linear[1] for c, d in zip(cubic + [0], [0] + cubic)]
    for j in range(1, len(A)):
        cols = [[int(t == 0) - int(t == j) for t in range(len(A))]]
        for i in range(4):
            cols.append(pg_matvec(A, cols[-1]))
        if j == 1:
            pg_positive([[sum(t * u for t, u in zip(x, y)) for x in cols[:4]] for y in cols[:4]])
        ev = [sum(row[i] * coeff[i] * scale ** (4 - i) for i in range(5)) for row in zip(*cols)]
        check(not any(ev), "centered annihilator")
    theta = sum(A[0])
    check(
        sum(coeff[i] * theta**i * scale ** (4 - i) for i in range(5)) != 0,
        "polynomial should fail on constants",
    )
    check(
        sum(A[i][i] for i in range(len(A)))
        == theta
        - 2 * scale * Fraction(linear[0], linear[1])
        - 6 * scale * Fraction(cubic[2], cubic[3]),
        "spectral multiplicities",
    )
    d, c, b, a = cubic
    delta = b * b * c * c - 4 * a * c**3 - 4 * b**3 * d - 27 * a * a * d * d + 18 * a * b * c * d
    check(delta > 0 and isqrt(delta) ** 2 != delta, "non-square positive discriminant")
    witness = next(
        p
        for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
        if a % p and all((((a * t + b) * t + c) * t + d) % p for t in range(p))
    )
    print(
        "PG11 Krylov cubic coefficients low to high, disc, irreducibility prime",
        cubic,
        delta,
        witness,
    )


def pg_incidence(q, arc):
    plane = pg_plane(q)
    check(len(set(arc)) == len(arc) and set(arc) <= set(plane), "distinct normalized arc")
    lines = [pg_cross(p, r) for p, r in combinations(arc, 2)]
    check(all(sum(pg_dot(x, h) % q == 0 for x in arc) == 2 for h in lines), "bad triple")
    rows = [
        [j for j, h in enumerate(lines) if pg_dot(h, x) % q == 0] for x in plane if x not in arc
    ]
    k = len(arc)
    check(sum(map(len, rows)) == comb(k, 2) * (q - 1), "degree sum")
    check(sum(comb(len(r), 2) for r in rows) == 3 * comb(k, 4), "degree pairs")
    return rows


def pg_operators(q, k, rows):
    m = comb(k, 2)
    scale = lcm(*range(1, k // 2 + 1))
    W = [[0] * m for _ in range(m)]
    S = [[0] * m for _ in range(m)]
    for r in rows:
        d = len(r)
        for i in r:
            for j in r:
                W[i][j] += scale // d
                S[i][j] += d
    check(sum(W[i][i] for i in range(m)) == scale * (len(rows) - rows.count([])), "corrected trace")
    check(all(sum(row) == (q - 1) * scale for row in W), "regular W")
    pg_positive(W)
    if [] not in rows:
        if q == 11:
            check(all(sum(r) == 46 for r in S), "regular S")
            pg_krylov(S, 1, [-22, 1], [-4897, 947, -55, 1])
            pg_krylov(W, scale, [-13, 2], [-19303, 10455, -1854, 108])
        if q == 23:
            check(sum(len(r) == 5 for r in rows) == 3, "quintuple bisecants")
        v = [1, -1] + [0] * (m - 2)
        moments = []
        for t in range(7):
            moments.append(v[0] - v[1])
            v = pg_matvec(W, v)
        local = [(q - 1) * scale * moments[j + 1] - moments[j + 2] for j in range(5)]
        pg_positive([[local[i + j] for j in range(3)] for i in range(3)])
    return Fraction(sum(t * t for r in W for t in r), scale * scale)


def pg_check_planes():
    arcs = pg_arcs()
    pg_singer(arcs[29])
    check(
        tuple(sorted(arcs)) == (11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71),
        "plane coverage",
    )
    for q in sorted(arcs):
        arc = arcs[q]
        rows = pg_incidence(q, arc)
        check(all(rows), "complete arc")
        check(
            len(arc)
            == {
                11: 7,
                13: 8,
                17: 10,
                19: 10,
                23: 10,
                29: 13,
                37: 16,
                41: 16,
                43: 16,
                47: 18,
                53: 20,
                59: 22,
                61: 20,
                67: 22,
                71: 22,
            }[q],
            "witness size",
        )
        k = len(arc)
        pairs = list(combinations(range(k), 2))
        drops = [1] * k
        for r in rows:
            if len(r) == 1:
                i, j = pairs[r[0]]
                drops[i] += 1
                drops[j] += 1
        check(min(drops) > 1, "single deletion")
        print("PG q k E deletion range", q, k, len(rows), min(drops), max(drops))
        if q == 17:
            print("PG17 deletions in witness order", drops)
        if q > 23:
            continue
        full = pg_syndromes(q, arc)
        check(not full[3], "radius 2")
        for i in range(k):
            smaller = arc[:i] + arc[i + 1 :]
            dist = pg_syndromes(q, smaller)
            check(dist[3] == (q - 1) * drops[i], "deletion radius")
        old = pg_operators(q, k - 1, pg_incidence(q, arc[:-1]))
        new = pg_operators(q, k, rows)
        check(new < old, "energy comparison")
        print(
            "syndromes at weights 1,2,3 and last deletion, energy before after",
            full[1:],
            dist[1:],
            str(old),
            str(new),
        )


def er_shapes():
    # N-shaped poset with edges A<B, C<B, C<D.
    masks = {}
    for a, b, c, d in ((1, 2, 1, 3), (2, 1, 2, 3), (1, 3, 1, 4)):
        top = a + b + c + d
        ranks = (0, a, c, a + c, a + b + c, c + d, a + c + d, top)
        masks[top] = (sum(1 << j for j in set(ranks)), sum(1 << (top - j) for j in set(ranks)))
    return masks


def er_origin(x):
    return x >> ((x & -x).bit_length() - 1) if x else 0


@cache
def er_score(x, slack=None):
    """Exact score on a translated support, clipped at population plus slack."""
    pop = x.bit_count()
    if pop < 3:
        return pop
    limit = 1 << (pop - 1) if slack is None else pop + slack
    span = x.bit_length() - 1
    interior = x - 1 - (1 << span)
    best = pop
    while interior:
        flag = interior & -interior
        lo = er_score(x & (2 * flag - 1), slack)
        hi = er_score(x >> (flag.bit_length() - 1), slack)
        best = max(best, lo + hi - 1)
        if best >= limit:
            return limit
        interior -= flag

    def grow(ideals, next_bit, size, pred, wt):
        # Ideals have unique masks and possibly repeated ranks. Last is full.
        nonlocal best
        admissible = (x >> ideals[-1][1]) & ~1
        if not admissible:
            best = max(best, len(ideals))
            return
        for left, _ in ideals[:-1]:
            h = left.bit_count()
            if h < size or (h == size and left < pred):
                continue
            options = admissible if left != pred else admissible & -(1 << wt)
            if not options:
                continue
            add = []
            for old, rank in ideals:
                if old & left == left:
                    options &= x >> rank
                    if not options:
                        break
                    add.append((old | next_bit, rank))
            while options:
                flag = options & -options
                r = flag.bit_length() - 1
                grow(ideals + [(z, t + r) for z, t in add], 2 * next_bit, h, left, r)
                if best >= limit:
                    return
                options -= flag

    # Least-weight minimal element in a nonsingleton indecomposable poset.
    for r in range(1, span // 2 + 1):
        if x >> r & 1:
            grow([(0, 0), (1, r)], 2, 0, 0, r)
            if best >= limit:
                return limit
    return best


def er_frontier():
    shapes = er_shapes()

    @cache
    def bound(x):
        count = x.bit_count()
        if count < 3:
            return count
        span = x.bit_length() - 1
        edge = 1 << span
        best = count
        if span in shapes and any(x & z == z for z in shapes[span]):
            best = max(best, 8)
        candidates = x - 1 - edge
        while candidates:
            flag = candidates & -candidates
            j = flag.bit_length() - 1
            upper = x >> j
            best = max(best, bound(upper) + bound(x & (2 * flag - 1)) - 1)
            # Product by a two-element chain of ranks zero and j.
            if x & upper & (edge >> j):
                best = max(best, 2 * bound(x & upper))
            if best >= count + 8:
                return count + 8
            candidates -= flag
        return best

    # Direct sublattice oracle on a four-element ground set.
    oracle = [0] * 32
    for family in range(1 << 16):
        members = list(bits(family))
        if all((family >> (i & j)) & (family >> (i | j)) & 1 for i, j in combinations(members, 2)):
            support = sum(1 << i for i in {j.bit_count() for j in members})
            oracle[support] = max(oracle[support], len(members))
    for x in range(32):
        want = max(value for support, value in enumerate(oracle) if support & x == support)
        check(er_score(er_origin(x)) == want, "direct family enumeration")

    for x in [*range(64), *range(1, 512, 2)]:
        b = bound(er_origin(x))
        check(b <= er_score(er_origin(x)), "rank bound exceeds optimum")
        for i in range(9):
            check(b <= bound(er_origin(x | (1 << i))), "nonmonotone lower bound")
    for masks in shapes.values():
        for x in masks:
            check(er_score(x) == 8, "N-pattern mismatch")

    # Both the prefix and the normalized suffix must survive at each length.
    words = {1: (1, 0)}
    counts = []
    for n in range(1, 39):
        cut = (1 << n) - 1
        half = 1 << (n - 1)
        fresh = {}
        for x, (a, b) in words.items():
            for z in (x * 2, x * 2 + 1):
                suffix = (z if z & half else ~z) & cut
                if suffix not in words:
                    continue
                new = (bound(z), b) if z & 1 else (a, bound(z ^ ((2 << n) - 1)))
                if sum(new) <= n + 8:
                    fresh[z] = new
        words = fresh
        counts.append(len(words))
    print("Erdos F7 upper counts n=1..38", counts)
    check(len(words) == 214, "length 39 lower-bound survivors")

    def strengthen(candidates, width):
        @cache
        def local(x):
            if x.bit_length() <= width:
                return er_score(x, 8)
            best = bound(x)
            interior = x - 1 - (1 << (x.bit_length() - 1))
            while interior:
                flag = interior & -interior
                best = max(
                    best, local(x & (2 * flag - 1)) + local(x >> (flag.bit_length() - 1)) - 1
                )
                interior -= flag
            return best

        survivors = [
            z
            for z in candidates
            if local(er_origin(z)) + local(er_origin(z ^ ((1 << 39) - 1))) <= 46
        ]
        local.cache_clear()
        return survivors

    remaining = list(words)
    for width in (13, 23, 29, 35):
        remaining = strengthen(remaining, width)
        print("window length, survivors", width, len(remaining))
    check(not remaining, "rank word below 47")
    bound.cache_clear()


def er_witness():
    def scores(word):
        return tuple(
            er_score(er_origin(sum(1 << i for i, c in enumerate(word) if c == d))) for d in "01"
        )

    for n, word, target in (
        (38, "010110011100101101000111011010001100100", (24, 23)),
        (39, "0101100111010010001110100111000101101001", (24, 24)),
    ):
        pair = scores(word)
        check(len(word) == n + 1 and pair == target, "rank witness")
        print("prk", n, sum(pair), pair)
    check(Fraction(23, 19) > Fraction(47, 39) > Fraction(6, 5), "ratio test")
    for u in ("01", "011", "0011", "00101", "0", "00"):
        series = []
        for k in range(1, 5):
            total = sum(scores(k * u))
            series.append(total)
            check((total >= 2**k) == (len(u) > 1), "periodic boundary")
        print("Periodic", u, series)
    er_score.cache_clear()


def run_geometry():
    pg_classify()
    pg_check_planes()
    er_frontier()
    er_witness()


if __name__ == "__main__":
    run_manin(run_brandt())
    run_cfi()
    run_geometry()
    print("PASS: all repaired statements and negative controls")
