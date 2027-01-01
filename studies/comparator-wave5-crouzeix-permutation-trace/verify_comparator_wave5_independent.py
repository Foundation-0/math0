"""Independent finite audits. No imports from the companion implementation.

All scalar computations use integers and rational numbers. Ordered pairs
represent Gaussian rationals. Finite tests cannot certify universal claims.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def reject(bad_claim, reason):
    require(not bad_claim, "control survived: " + reason)


@dataclass(frozen=True, eq=False)
class G:
    real: int | Q
    imag: int | Q = 0

    def __post_init__(self):
        require(all(type(q) in (int, Q) for q in (self.real, self.imag)), "inexact scalar")

    def __eq__(self, other):
        z = gaussian(other)
        return self.real == z.real and self.imag == z.imag

    def __neg__(self):
        return G(-self.real, -self.imag)

    def __add__(self, other):
        z = gaussian(other)
        return G(self.real + z.real, self.imag + z.imag)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        z = gaussian(other)
        return G(self.real*z.real - self.imag*z.imag, self.real*z.imag + self.imag*z.real)

    __rmul__ = __mul__

    def conjugate(self):
        return G(self.real, -self.imag)

    def sq(self):
        return self.real**2 + self.imag**2

    def reciprocal(self):
        return self.conjugate() * Q(1, self.sq())


def gaussian(q):
    return q if isinstance(q, G) else G(q)


def mat(r, c, entry):
    return tuple(tuple(entry(i, j) for j in range(c)) for i in range(r))


def eye(n):
    return mat(n, n, lambda i, j: int(i == j))


def trn(a):
    return tuple(zip(*a, strict=True))


def adj(a):
    return tuple(tuple(x.conjugate() for x in row) for row in trn(a))


def mul(a, b):
    if not a:
        return ()
    require(len(a[0]) == len(b), "incompatible product")
    t = trn(b)
    return tuple(tuple(sum(x*y for x, y in zip(u, v, strict=True)) for v in t) for u in a)


def scale(k, a):
    return tuple(tuple(k*x for x in row) for row in a)


def plus(a, b):
    return tuple(tuple(x+y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def minus(a, b):
    return plus(a, scale(-1, b))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def gram(a):
    return mul(adj(a), a)


def invert(a):
    """Gauss-Jordan, checking both sides even in dimension zero."""
    n = len(a)
    aug = [list(r + s) for r, s in zip(a, eye(n), strict=True)]
    for i in range(n):
        j = next((k for k in range(i, n) if aug[k][i] != 0), None)
        require(j is not None, "singular matrix")
        aug[i], aug[j] = aug[j], aug[i]
        c = gaussian(aug[i][i]).reciprocal()
        aug[i] = [v*c for v in aug[i]]
        for k in range(n):
            if k != i and aug[k][i] != 0:
                coeff = aug[k][i]
                aug[k] = [x - coeff*y for x, y in zip(aug[k], aug[i], strict=True)]
    b = tuple(tuple(r[n:]) for r in aug)
    require(mul(a, b) == mul(b, a) == eye(n), "inverse law")
    return b


def kron(a, b):
    return tuple(tuple(x*y for x in u for y in v) for u in a for v in b)


def pair(u, v):
    return sum(x.conjugate()*y for x, y in zip(u, v, strict=True))


def act(a, x):
    return tuple(sum(s*t for s, t in zip(row, x, strict=True)) for row in a)


def bloch_and_resolvent():
    imaginary = G(0, 1)
    nil = ((0, 2), (0, 0))
    diag = ((G(2, 1), 0), (0, G(-3, 2)))
    general = ((1, G(0, -3)), (G(2, 1), -4))
    require(gram(nil) == ((0, 0), (0, 4)) and mul(nil, nil) == scale(0, eye(2)), "Jordan norm")
    reject(mul(nil, adj(nil)) == gram(nil), "normality")
    require(kron(nil, ((1,),)) == nil, "one-dimensional coefficient amplification")
    count = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        v = (G(a, b), G(c, d))
        t = a*a+b*b+c*c+d*d
        if not t:
            continue
        count += 1
        x, y, z = Q(2*(a*c+b*d), t), Q(2*(a*d-b*c), t), Q(a*a+b*b-c*c-d*d, t)
        require(x*x+y*y+z*z == 1, "Bloch sphere")
        projector = scale(Q(1, t), mul(trn((v,)), adj(trn((v,)))))
        lift = scale(Q(1, 2), ((1+z, G(x, -y)), (G(x, y), 1-z)))
        require(lift == projector == gram(lift) and trace(lift) == 1, "rank-one lift")
        for op in (nil, diag, general):
            (p, q), (r, s) = op
            value = pair(v, act(op, v))*Q(1, t)
            linear = (p+s+(p-s)*z + (q+r)*x + (q-r)*imaginary*y)*Q(1, 2)
            require(value == linear == trace(mul(op, lift)), "Bloch affine symbol")
            require(pair(act(adj(op), v), v) == pair(v, act(op, v)), "adjoint convention")
        w = pair(v, act(nil, v))*Q(1, t)
        require(w == G(x, y) and w.sq() == 1-z*z and w.sq() <= 1, "numerical radius")
        for pole in (G(3, 4), G(0, -2)):
            for op, point in ((nil, pole), (adj(nil), pole.conjugate())):
                shifted = minus(scale(point, eye(2)), op)
                image = act(shifted, v)
                lower = (5 if pole.real else 2) - 1
                require(pair(image, image).real * t >= pair(v, image).sq() >= (t*lower)**2,
                        "two-sided resolvent lower estimate")
    require(pair((1, 1), act(nil, (1, 1))) == 2, "attainment after normalizing")
    require(pair((1, imaginary), act(nil, (1, imaginary))) == 2*imaginary, "phase")
    reject(pair((1, imaginary), act(nil, (1, imaginary))) == -2*imaginary, "wrong Bloch sign")
    normal = ((1, 0), (0, -1))
    require(gram(normal) == eye(2) and pair((1, 0), act(normal, (1, 0))) == 1,
            "diagonal ratio one")
    reject(Q(199, 100)**2 >= 4, "constant smaller than two")
    # Interior point of a chord, lifted by moving along the kernel of the disk projection.
    require(pair((2, 1), act(nil, (2, 1))) * Q(1, 5) == Q(9, 10)-Q(1, 10), "chord lift")
    for pole in (G(2), G(3, 4), G(0, -2), G(1)):
        r = pole.reciprocal()
        shifted = minus(scale(pole, eye(2)), nil)
        require(invert(shifted) == plus(scale(r, eye(2)), scale(r*r, nil)), "resolvent sign")
        reject(invert(shifted) == minus(scale(r, eye(2)), scale(r*r, nil)), "wrong inverse")
    # Three factors with a repeated root, independently evaluated by the nilpotent Taylor rule.
    p, q = G(0, 2), G(-3, 4)
    f, g = (minus(nil, scale(a, eye(2))) for a in (p, q))
    polynomial = plus(scale(-p*p*q, eye(2)), scale(p*p+2*p*q, nil))
    require(mul(f, mul(f, g)) == polynomial, "factorization")
    require(invert(polynomial) == mul(invert(g), mul(invert(f), invert(f))), "polynomial unit")
    require(invert(eye(2)) == eye(2), "constant denominator")
    require(act(nil, (1, 0)) == (0, 0), "root at zero gives a kernel")
    reject(act(nil, (1, 0)) != (0, 0), "dropping pole exclusion")
    require(eye(0) == invert(()) == scale(0, ()) == (), "zero ring is unital")
    for m in range(5):
        require(kron((), eye(m)) == () == kron(eye(m), ()), "zero tensor factor")
    return count


def compressed(a, columns):
    embed = trn(columns)
    pull = mul(invert(gram(embed)), adj(embed))
    proj = mul(embed, pull)
    require(proj == gram(proj) and mul(pull, embed) == eye(len(columns)), "orthogonal compression")
    return embed, mul(pull, mul(a, embed))


def operator_sum(a, coeffs):
    n, m = len(a), len(coeffs[0])
    out = scale(0, eye(n*m))
    power = eye(n)
    for coeff in coeffs:
        out = plus(out, kron(power, coeff))
        power = mul(power, a)
    return out


def flat(a):
    return tuple(x for row in a for x in row)


def compression():
    j = G(0, 1)
    coeffs = (((2, j), (0, -1)), ((1, 0), (-2, 1)), ((0, 1), (j, 1)), ((1, 1), (2, 0)))
    # Two length-four chains in a nonorthogonal basis. A leaves the last retained layer.
    n = 8
    basis = mat(n, n, lambda r, s: int(r == s) + (j if s == r+1 else 0))
    shift = mat(n, n, lambda r, s: int(r == s+2))
    a = mul(mul(basis, shift), invert(basis))
    cols = trn(basis)
    x = trn(cols[:2])
    require(gram(x) != eye(2), "nonorthogonal input")
    for d in range(3):
        r = 2*(d+1)
        embed, c = compressed(a, cols[:r])
        coordinates = mat(r, 2, lambda s, t: int(s == t))
        inclusion = kron(embed, eye(2))
        require(act(inclusion, flat(coordinates)) == flat(x), "input inclusion")
        require(mul(inclusion, operator_sum(c, coeffs[:d+1])) !=
                mul(operator_sum(a, coeffs[:d+1]), inclusion) or d == 0, "whole-space trap")
        body = scale(0, x)
        for block in reversed(coeffs[:d+1]):
            body = plus(mul(x, trn(block)), mul(a, body))
        result = act(inclusion, act(operator_sum(c, coeffs[:d+1]), flat(coordinates)))
        require(result == flat(body) == act(operator_sum(a, coeffs[:d+1]), flat(x)), "tensor Horner")
        reject(act(inclusion, act(operator_sum(c, coeffs[:d+2]), flat(coordinates))) ==
               act(operator_sum(a, coeffs[:d+2]), flat(x)), "Krylov block one step short")
        reject(result == act(operator_sum(a, tuple(adj(b) for b in coeffs[:d+1])), flat(x)),
               "conjugate-transposed coefficients")
        require(operator_sum(c, ((),)) == (), "coefficient dimension zero")
    # Minimal one-chain endpoint loss.
    s = ((0, 0, 0), (1, 0, 0), (0, 1, 0))
    embed, c = compressed(s, eye(3)[:2])
    require(act(mul(s, s), (1, 0, 0)) == (0, 0, 1), "last Krylov direction")
    require(act(mul(embed, mul(c, c)), (1, 0)) == (0, 0, 0), "truncated shift")
    return 3


def psd2(a):
    (p, q), (r, s) = a
    return (adj(a) == a and p.real >= 0 and s.real >= 0 and
            p.real*s.real >= gaussian(q).sq() and q == r.conjugate())


def le2(a, b):
    return psd2(minus(b, a))


def norm_dominates(x, y):
    """Check (xy)*xy ≤ λ y*y at the larger root λ of the Gram polynomial."""
    def det(a):
        return (a[0][0]*a[1][1]-a[0][1]*a[1][0]).real
    xx, base, target = gram(x), gram(y), gram(mul(x, y))
    t, c = trace(xx).real, det(xx)
    disc = t*t-4*c
    require(disc >= 0, "Gram discriminant")
    def nonneg(a, b):
        # a λ + b ≥ 0 iff a sqrt(disc) + (at + 2b) ≥ 0.
        u = a*t+2*b
        if a >= 0:
            return u >= 0 or a*a*disc >= u*u
        return u >= 0 and a*a*disc <= u*u
    for k in range(2):
        require(nonneg(base[k][k].real, -target[k][k].real), "operator bound diagonal")
    cross = det(plus(base, target))-det(base)-det(target)
    require(nonneg(t*det(base)-cross, det(target)-c*det(base)), "operator bound determinant")


def trace_order():
    # The binomial series is tested in Q[t]/(t^65), including the endpoint tail identity.
    coeff = [Q(1)]
    tail = Q(1)
    for n in range(1, 65):
        coeff.append(coeff[-1]*Q(2*n-3, 2*n))
        tail *= Q(2*n-1, 2*n)
        require(sum(coeff) == tail and coeff[n] < 0, "binomial tail")
        require(sum(x*y for x, y in zip(coeff, reversed(coeff), strict=True)) == -int(n == 1),
                "formal square root")
        require((n+1)*tail*tail <= 1, "tail estimate")
    one = eye(2)
    zero = scale(0, one)
    j = G(0, 1)
    unit = scale(Q(1, 5), ((3, 4*j), (4*j, 3)))
    require(gram(unit) == one, "basis rotation")
    tests = (zero, one, unit, ((1, 1), (0, 0)), ((0, 1), (0, 0)),
             ((j, 1), (G(1, 2), -1)), ((Q(3, 5), G(0, Q(-4, 5))), (0, 0)))
    for x, y in product(tests, repeat=2):
        xx, yy, xy = gram(x), gram(y), mul(x, y)
        require(psd2(xx) and trace(xx) == trace(gram(adj(x))), "trace of star square")
        require((xx == zero) == (x == zero), "faithful square")
        require(plus(gram(plus(x, y)), gram(minus(x, y))) == scale(2, plus(xx, yy)),
                "parallelogram")
        require(le2(gram(plus(x, y)), scale(2, plus(xx, yy))), "addition bound")
        norm_dominates(x, y)
        require(le2(gram(xy), scale(trace(xx), yy)), "trace upper bound")
        require(gram(xy) == mul(adj(y), mul(xx, y)), "multiplication order")
        require(gram(scale(G(-2, 3), x)) == scale(13, xx), "complex scale")
        require(gram(scale(0, x)) == zero, "zero scale")
        require((plus(xx, yy) == zero) == (x == y == zero), "proper cone")
    reject(le2(gram(plus(one, one)), plus(one, one)), "drop factor two")
    reject(le2(gram(mul(tests[4], adj(tests[4]))), gram(tests[4])), "swap multiplication order")
    reject(plus(one, scale(-1, one)) != zero, "allow nonpositive summands")
    diagonal = lambda a: a[0][1] == 0 and a[1][0] == 0
    require(diagonal(gram(tests[4])) and not diagonal(tests[4]), "nonideal diagonal subalgebra")
    # A noncommuting sandwich and the exact sharp scalar bound on left multiplication.
    c = ((1, 0), (0, Q(1, 4)))
    y = ((Q(1, 2), Q(1, 4)), (0, 0))
    require(le2(gram(y), c) and mul(gram(y), c) != mul(c, gram(y)), "genuine sandwich")
    u, power, geometric = minus(one, c), one, zero
    for m in range(25):
        residual = gram(mul(y, power))
        bound = mul(power, mul(c, power))
        require(le2(residual, bound) and le2(scale(2*m+1, bound), one), "closed ideal estimate")
        require(minus(one, power) == mul(c, geometric), "ideal approximant")
        require(minus(y, mul(y, minus(one, power))) == mul(y, power), "approximation error")
        geometric, power = plus(geometric, power), mul(power, u)
    for x, y0 in ((0, 1), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (1, 0)):
        h = mul(adj(unit), mul(((x, 0), (0, y0)), unit))
        b = mul(adj(unit), mul(((y0, 0), (0, x)), unit))
        require(psd2(h) and psd2(b) and plus(gram(h), gram(b)) == one, "commuting roots")
        require(gram(plus(h, scale(j, b))) == one, "unitary dilation")
        require(le2(gram(minus(one, h)), one), "positive contraction")
        for v in tests:
            require(le2(gram(mul(h, v)), gram(v)), "operator norm left ideal")
    # Positivity is indispensable for square-root uniqueness.
    reject(one == scale(-1, one), "signed root unique")
    require(gram(one) == gram(scale(-1, one)), "opposite roots have equal square")
    require(gram(plus(one, one)) == scale(2, plus(gram(one), gram(one))), "addition equality")
    require(gram(mul(scale(3, one), unit)) == scale(9, gram(unit)), "product equality")
    reject(le2(gram(mul(scale(3, one), unit)), scale(3, gram(unit))), "omit square on norm")
    # Diagonal truncations of diag(1/k). Norm tails shrink, but trace increments persist.
    for k in (2, 4, 8, 16, 32, 64):
        require(Q(1, k+1) < Q(1, k) and sum(Q(1, t) for t in range(k+1, 2*k+1)) >= Q(1, 2),
                "closure vs pointwise finiteness")
    return len(tests)**2


# A formal infinity, disjoint from all finite weights.
INF = None


def eplus(a, b):
    return INF if a is INF or b is INF else a + b


def times(a, b):
    if a == 0 or b == 0:
        return 0
    return INF if a is INF or b is INF else a*b


def join(x, y):
    return tuple(eplus(a, b) for a, b in zip(x, y, strict=True))


def evaluate(t, positive):
    out = 0
    for a, x in zip(t, positive, strict=True):
        out = eplus(out, times(a, x))
    return out


def trace_transport():
    # On four matrix summands, e_i denotes a rank-one projection in summand i.
    probes = tuple(product((0, 1), repeat=4))
    ideals = tuple(frozenset(i for i, x in enumerate(v) if x) for v in probes)
    def weight(ideal):
        return tuple(0 if i in ideal else INF for i in range(4))
    def recover(t):
        vals = [evaluate(t, p) for p in eye(4)]
        return (frozenset(i for i, a in enumerate(vals) if a is not INF),
                frozenset(i for i, a in enumerate(vals) if a == 0))
    def phi(t):
        return tuple(times(c, t[k]) for c, k in zip((3, Q(1, 2), 5, Q(3, 7)), (2, 0, 3, 1), strict=True))
    def inverse(t):
        return (times(2, t[1]), times(Q(7, 3), t[3]), times(Q(1, 3), t[0]), times(Q(1, 5), t[2]))
    transported = {i: recover(phi(weight(i)))[0] for i in ideals}
    require(len(set(transported.values())) == len(ideals), "ideal bijection")
    for i, k in product(ideals, repeat=2):
        w, v = weight(i), weight(k)
        require(join(w, v) == weight(i & k), "sum of idempotents")
        require((join(w, v) == w) == (i <= k) == (transported[i] <= transported[k]), "orientation")
        require(recover(w) == (i, i), "finite and zero ideal of weight")
        require(phi(w) == weight(transported[i]), "weight intertwining")
    for t in product((0, Q(2, 3), 2, INF), repeat=4):
        finite, zero = recover(t)
        require(inverse(phi(t)) == t == phi(inverse(t)), "additive bijection")
        require(recover(phi(t)) == (transported[finite], transported[zero]), "transport")
        require((join(t, t) == t) == (t == weight(finite)), "idempotent classification")
        support = tuple(0 if x == 0 else INF for x in t)
        require(support == weight(zero) and recover(support)[0] == zero, "support weight")
        for i, p in zip(ideals, probes, strict=True):
            w = weight(i)
            require((join(t, w) == t) == (finite <= i), "finite absorption")
            require((join(t, w) == w) == (i <= zero), "zero absorption")
            require(phi(join(t, w)) == join(phi(t), phi(w)), "additive transport")
            expected = sum(t[j] for j in i) if i <= finite else INF
            require(evaluate(w, p) == 0 and evaluate(t, p) == expected, "finite square probe")
            require((evaluate(t, p) == 0) == (evaluate(support, p) == 0) == (i <= zero),
                    "support probe")
            require(evaluate(t, tuple(3*x for x in p)) == times(3, evaluate(t, p)), "homogeneity")
    t = (0, Q(2, 3), INF, 0)
    f, z = recover(t)
    require(z < f and join(t, weight(f)) == t and join(t, weight(z)) == weight(z), "strict ideals")
    reject(join(t, weight(z)) == t or join(t, weight(f)) == weight(f), "swapped absorption")
    reject(phi(weight(z)) == weight(z), "keep coordinates fixed")
    require(times(0, INF) == 0, "infinite weight annihilated by zero")
    witness = (0, 1, INF)
    for a, b, c in product((0, Q(1, 3), 1), repeat=3):
        value = evaluate(witness, (a, b, c))
        require((value == 0) == (b == c == 0) and (value is INF) == (c != 0),
                "three-summand separation")
        require(value == eplus(b, times(INF, c)), "three-summand evaluation")
    return 4**4 * len(ideals)


# Coordinates in Z[z]/(z^4-z^2+1) for the twelfth roots of unity.
def rotate(v):
    a, b, c, d = v
    return (-d, a, b+d, c)


def phase_sum(exponents):
    counts = Counter(k % 12 for k in exponents)
    value = (0, 0, 0, 0)
    for k in reversed(range(12)):
        a, b, c, d = rotate(value)
        value = (a + counts[k], b, c, d)
    return value


def phase_audit():
    null = phase_sum(())
    require(phase_sum((0, 4, 8)) == phase_sum((0, 6)) == null, "cyclotomic relation")
    require(len({phase_sum((k,)) for k in range(12)}) == 12, "primitive root")
    def ratio(x, y):
        return tuple((a-b) % 12 for a, b in zip(x, y, strict=True))
    def good(h, power):
        return all(phase_sum(power*r for r in ratio(x, y)) ==
                   ((6, 0, 0, 0) if i == k else null)
                   for i, x in enumerate(trn(h)) for k, y in enumerate(trn(h)))
    def check_pair(v):
        require(phase_sum(v) == null == phase_sum(2*r for r in v), "row moments")
        labels = {3*r % 12 for r in v}
        for a in range(12):
            for b in range(12):
                if a == b or not labels <= {a, b}:
                    continue
                s = tuple(r for r in v if (3*r) % 12 == a)
                before = phase_sum([2*r for r in v] + [6+b-r for r in v])
                after = phase_sum([a-r for r in s] + [6+b-r for r in s])
                require(before == after == phase_sum(s) == null, "cube cancellation")
                if len(labels) == 2:
                    require(len(s) == 3 and len(set(s)) == 3, "three cube roots per fibre")
    tao = tuple(tuple(4*int(d) for d in row)
                for row in ("000000", "001122", "010221", "012012", "022101", "021210"))
    rotated = mat(6, 6, lambda i, k: (tao[i][k]+i+3*k) % 12)
    for h in (tao, rotated):
        for k in (1, 2):
            require(good(h, k) and good(trn(h), k), "both column and row Gram matrices")
        for i, k in permutations(range(6), 2):
            check_pair(ratio(h[i], h[k]))
    check_pair((0, 4, 8, 6, 10, 2))
    counts = Counter()
    for v in combinations_with_replacement(range(12), 6):
        if phase_sum(v) != null or phase_sum(2*r for r in v) != null:
            continue
        labels = {3*r % 12 for r in v}
        counts[len(labels)] += 1
        check_pair(v)
    require(counts == {1: 4, 2: 6}, "two occupied labels and empty fibre tested")
    fourier = mat(6, 6, lambda i, k: 2*i*k % 12)
    negated = mat(6, 6, lambda i, k: (tao[i][k]+6*int(i == k == 0)) % 12)
    for h, j, validity in ((fourier, 3, (True, False)), (negated, 1, (False, True))):
        require((good(h, 1), good(h, 2)) == validity, "exactly one Gram hypothesis removed")
        v = ratio(h[0], h[j])
        require({3*r % 12 for r in v} == {0, 6}, "control cube cover")
        reject(phase_sum(r for r in v if 3*r % 12 == 0) == null, "one Gram sufficient")
        if validity[0]:
            require(phase_sum(r for r in v if 3*r % 12 == 0) == (3, 0, 0, 0) and
                    phase_sum(2*r for r in v) == (6, 0, 0, 0), "Fourier bad fibre")
        else:
            require(phase_sum(r for r in v if 3*r % 12 == 6) == (-1, 0, 0, 0),
                    "sign-twisted bad fibre")
    require(phase_sum(ratio(tao[0], tao[0])) == (6, 0, 0, 0), "equal rows")
    reject(phase_sum(ratio(tao[0], tao[0])) == null, "drop distinct indices")
    return counts[1], counts[2]


@cache
def partitions(n, bound):
    if not n:
        return ((),)
    return tuple((a,)+tail for a in range(min(n, bound), 0, -1)
                 for tail in partitions(n-a, a))


@cache
def branching(shape):
    if not shape:
        return 1
    return sum(branching(tuple(x for x in shape[:i]+(a-1,)+shape[i+1:] if x))
               for i, a in enumerate(shape) if i+1 == len(shape) or a > shape[i+1])


def diagram(shape):
    return tuple((i, j) for i, a in enumerate(shape) for j in range(a))


def sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def young_shapes():
    checked = 0
    for n in range(1, 23):
        shapes = partitions(n, n)
        classes = Counter()
        sumsq = 0
        for shape in shapes:
            checked += 1
            cells = diagram(shape)
            hooks = prod(shape[i]-j + sum(a > j for a in shape[i+1:]) for i, j in cells)
            degree = branching(shape)
            require(hooks*degree == factorial(n), "hook vs corner recurrence")
            sumsq += degree*degree
            size = max(shape[0], len(shape))
            k = n-size
            classes[k] += 1
            diagonal = Counter(i+j+1 for i, j in cells)
            last = max(diagonal)
            require(set(diagonal) == set(range(1, last+1)), "diagonal gaps")
            require(2*last <= max(2*size, n+2) and 2*(n-last) >= k, "diagonal index")
            require(degree >= prod(factorial(m) for m in diagonal.values()) >=
                    2**(n-last) and degree*degree >= 2**k, "tableau lower bound")
        require(sumsq == factorial(n), "regular decomposition")
        require(all(count <= 2*len(partitions(k, k)) for k, count in classes.items()), "partition tail")
        for u in (2, 4):
            zeta = sum(Q(1, branching(s)**u) for s in shapes)
            q = Q(1, 2**(u//2))
            partial = sum(len(partitions(k, k))*q**k for k in range(n+1))
            euler = prod(Q(1)/(1-q**k) for k in range(1, n+1))
            require(zeta <= 2*partial <= 2*euler, "zeta majorant")
    # The box at (2,2) already rules out replacing L by the longer side.
    reject(branching((2, 2)) >= 2**(4-2), "longest side in place of diagonal index")
    return checked


def polytabloids(n):
    """Tabloids as words indexed by labels, with letter equal to the row."""
    symmetric = tuple(permutations(range(n)))
    shapes = partitions(n, n)
    words = {s: set(permutations(tuple(i for i, j in diagram(s)))) for s in shapes}
    inspected = 0
    for shape in shapes:
        cells = diagram(shape)
        rows = tuple(i for i, j in cells)
        cols = tuple(j for i, j in cells)
        group = [(p, sign(p)) for p in symmetric if tuple(cols[i] for i in p) == cols]
        def antisym(w):
            terms = Counter()
            for p, sgn in group:
                terms[tuple(w[t] for t in p)] += sgn
            return {key: a for key, a in terms.items() if a}
        base = antisym(rows)
        require(base[rows] == 1 and len(base) == len(group), "identity term")
        square = Counter()
        for w, a in base.items():
            for v, b in antisym(w).items():
                square[v] += a*b
        require(dict(square) == {t: len(group)*k for t, k in base.items()}, "antisymmetrizer square")
        require({perm_inverse(p): s for p, s in group} == dict(group), "antisymmetrizer adjoint")
        for other in shapes:
            nonzero = False
            for w in words[other]:
                inspected += 1
                terms = antisym(w)
                collision = len(set(zip(w, cols, strict=True))) < n
                require(bool(terms) != collision, "column transposition cancellation")
                if terms:
                    nonzero = True
                    if shape == other:
                        require(terms[rows] in (-1, 1) and
                                terms == {t: terms[rows]*value for t, value in base.items()},
                                "column antisymmetrizer rank one")
            if nonzero:
                require(all(sum(shape[:k]) >= sum(other[:k]) for k in range(1, n+1)),
                        "dominance direction")
        leads = set()
        for labels in symmetric:
            if any(labels[i] > labels[k] for i, (r, c) in enumerate(cells)
                   for k, (s, d) in enumerate(cells) if (s == r and d > c) or (d == c and s > r)):
                continue
            inverse = tuple(labels.index(i) for i in range(n))
            leading = tuple(rows[t] for t in inverse)
            require(min(tuple(w[t] for t in inverse) for w in base) == leading,
                    "standard tableau triangular term")
            leads.add(leading)
        require(len(leads) == branching(shape), "independence count")
    return inspected


def compose(p, q):
    return tuple(p[i] for i in q)


def perm_inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def permutation_sum(f, n):
    """Natural permutation representation with the constant line removed."""
    a = [[0]*n for _ in range(n)]
    for g, coeff in f.items():
        for k, i in enumerate(g):
            a[i][k] += coeff
    c = Q(sum(f.values()), n)
    return mat(n, n, lambda i, k: a[i][k]-c)


def block_characters(h):
    # S_1 to S_4 from concrete permutation actions, including the three pairings.
    n = len(h)
    if n == 1:
        return (1,)
    eps = sign(h)
    if n == 2:
        return (1, eps)
    standard = sum(i == j for i, j in enumerate(h))-1
    if n == 3:
        return (1, eps, standard)
    require(n == 4, "block size")
    fixed = 0
    for k in (1, 2, 3):
        pair = {0, k}
        mapped = {h[0], h[k]}
        fixed += int(mapped == pair or not (mapped & pair))
    return (1, eps, standard, eps*standard, fixed-1)


def central_kernel(n, start, length, b, d, ranks=None):
    hs = tuple(permutations(range(length)))
    values = {h: block_characters(h) for h in hs}
    deg = values[hs[0]]
    require(sum(r*r for r in deg) == len(hs), "block regular dimension")
    chars = trn(tuple(values.values()))
    require(mul(chars, trn(chars)) == scale(len(hs), eye(len(deg))), "character orthogonality")
    keep = tuple(i for i, r in enumerate(deg) if (r**b <= d if ranks is None else r in ranks))
    charge = sum(deg[i]**2 for i in keep)
    kernel = {}
    for h in hs:
        g = tuple((start+h[k-start]) if start <= k < start+length else k for k in range(n))
        kernel[g] = sum(deg[i]*values[perm_inverse(h)][i] for i in keep)
    require(max(map(abs, kernel.values())) == charge, "sharp diagonal kernel")
    for g in kernel:
        require(kernel[perm_inverse(g)] == kernel[g], "involution")
        require(sum(kernel[h]*kernel[compose(perm_inverse(h), g)] for h in kernel) ==
                len(hs)*kernel[g], "central idempotent convolution")
    return kernel, charge, deg


def convolve(f, kernel):
    # Integer numerators only. Denominator gains one factor of subgroup order.
    out = defaultdict(int)
    for g, a in f.items():
        for h, k in kernel.items():
            out[compose(g, h)] += a*k
    return {g: x for g, x in out.items() if x}


def cap(f, hs, reverse=False):
    return max(sum(f.get(compose(h, g) if reverse else compose(g, h), 0) for h in hs) for g in f)


def hs2(a):
    return sum(x*x for row in a for x in row)


def permutation_test(lengths, f, denom, reverse_trap=False):
    n, b = sum(lengths), len(lengths)
    d, size = n-1, factorial(n)
    require(d > 0 and min(f.values()) >= 0 and sum(f.values()) <= denom, "standard type and mass")
    total = permutation_sum(f, n)
    proj = permutation_sum({tuple(range(n)): 1}, n)
    require(gram(proj) == proj and trace(proj) == d, "standard space")
    # Independent character calculation on the support of f^* f.
    require(hs2(total) == sum(a*c*(sum(i == k for i, k in zip(g, h, strict=True))-1)
                              for g, a in f.items() for h, c in f.items()), "standard HS character")
    losses, covered, low = proj, 0, []
    B = 0
    start = 0
    for length in lengths:
        kernel, charge, degrees = central_kernel(n, start, length, b, d)
        start += length
        m = len(kernel)
        bound = cap(f, kernel)
        if reverse_trap and start == length:
            reject(bound == cap(f, kernel, True), "coset side invisible")
            require(bound < cap(f, kernel, True), "left coset cap need not bound right cosets")
        B = max(B, Q(size*bound, m*denom))
        e = scale(Q(1, m), permutation_sum(kernel, n))
        require(gram(e) == e == adj(e), "orthogonal isotypic projection")
        require(mul(losses, e) == mul(e, losses), "commuting block projections")
        losses = mul(losses, minus(proj, e))
        out = convolve(f, kernel)
        image = mul(total, e)
        require(scale(m, image) == permutation_sum(out, n), "convolution side")
        if reverse_trap and start == length:
            reject(image == mul(e, total), "wrong-side matrix projection")
        l2 = sum(a*a for a in out.values())
        require(l2 == m*sum(c*out.get(g, 0) for g, c in f.items()), "orthogonal projection energy")
        require(max(map(abs, out.values()), default=0) <= charge*bound, "pointwise cap")
        require(d*m*m*hs2(image) <= size*l2 <= size*m*charge*bound*sum(f.values()),
                "Plancherel and cap")
        require(hs2(image) <= Q(charge*bound*size*sum(f.values()), d*m), "projected HS")
        covered += hs2(image)
        low.append((charge, degrees, trace(e)))
    require(losses == scale(0, proj) and hs2(total) <= covered, "block coverage")
    require(Q(hs2(total), denom**2)*d <= B*sum(t[0] for t in low), "sum over blocks")
    if reverse_trap:
        require(all(r == 4 and q == 6 for q, _, r in low), "proper projections on S8")
        require(B == 560, "index normalization")
    for u in (1, 2, 3):
        # Compare positive rational expressions after raising to b. No real power calls.
        finite_max = max(sum(Q(1, r**u) for r in deg) for _, deg, _ in low)
        for charge, deg, _ in low:
            z = sum(Q(1, r**u) for r in deg)
            require(charge**b <= z**b*d**(u+2), "rank cutoff exponent")
        require((Q(hs2(total), denom**2)*d)**b <= (b*B*finite_max)**b*d**(u+2),
                "Fourier bound with block maximum")
    # Squared operator norm is bounded by squared HS via rowwise Cauchy-Schwarz.
    for a in (tuple(range(n)), tuple((-1)**i for i in range(n)), *eye(n)):
        y = act(total, a)
        require(pair(y, y) <= hs2(total)*pair(a, a), "operator to HS")
    return B


def group_audit():
    s3 = tuple(permutations(range(3)))
    std, q, _ = central_kernel(3, 0, 3, 1, 2, {2})
    require(q == 4, "standard kernel")
    for g, h in product(s3, repeat=2):
        a, b = (permutation_sum({p: 1}, 3) for p in (g, h))
        require(mul(a, b) == permutation_sum({compose(g, h): 1}, 3) and
                adj(a) == permutation_sum({perm_inverse(g): 1}, 3), "unitarity and product")
    for weights in product(range(3), repeat=6):
        if not any(weights):
            continue
        f = dict(zip(s3, weights, strict=True))
        energy = sum(c*c for c in weights)
        trivial, parity = sum(weights), sum(c*sign(g) for g, c in f.items())
        fourier = permutation_sum(f, 3)
        require(6*energy == trivial**2 + parity**2 + 2*hs2(fourier), "full S3 Plancherel")
        out = convolve(f, std)
        require(sum(c*c for c in out.values()) == 12*hs2(fourier), "single-component equality")
    delta = {s3[0]: 1}
    require(hs2(permutation_sum(delta, 3)) == 2 == Q(q, 2), "single-rank sharpness")
    reject(hs2(permutation_sum(delta, 3)) <= Q(q, 2**2), "extra factor of degree")
    signed = {s3[0]: 1, s3[1]: -1}
    reject(max(map(abs, convolve(signed, std).values())) <= q*cap(signed, std),
           "remove positivity at fixed cap")
    scaled = {s3[0]: 2}
    reject(hs2(permutation_sum(scaled, 3)) <= Q(q*cap(scaled, std), 2), "remove mass limit")
    require(permutation_test((3,), delta, 1) == 1, "one block")
    permutation_test((2, 1), {s3[0]: 2, s3[2]: 1, s3[4]: 3}, 7)
    def swap(n, i, k):
        a = list(range(n))
        a[i], a[k] = a[k], a[i]
        return tuple(a)
    g = swap(8, 0, 4)
    sparse = {compose(h, g): 1 for h in (tuple(range(8)), swap(8, 0, 1), swap(8, 0, 2))}
    permutation_test((4, 4), sparse, 3, reverse_trap=True)
    permutation_test((2, 2, 2, 2), sparse, 4)
    permutation_test((3, 3), {tuple(range(6)): 2, swap(6, 0, 3): 1}, 3)
    return 3**6-1


def spectral_witnesses():
    # Every coordinate subspace containing both chain starts. P is represented on the ambient space.
    n = 8
    shift = mat(n, n, lambda i, k: int(i == k+2))
    starts = eye(n)[:2]
    winners = []
    for mask in product((0, 1), repeat=n-2):
        keep = (1, 1)+mask
        p = mat(n, n, lambda i, k: int(i == k)*keep[i])
        c = mul(p, shift)
        current = starts
        for k in range(1, 4):
            for x in current:
                y = act(shift, x)
                z = act(c, x)
                err = tuple(s-t for s, t in zip(y, z, strict=True))
                require(pair(x, x) >= pair(y, y) == pair(z, z)+pair(err, err), "endpoint contraction")
            current = tuple(act(c, x) for x in current)
        if current == eye(n)[-2:]:
            winners.append(keep)
    require(winners == [(1,)*n], "compression equality requires each intermediate direction")
    # Equality for a scalar operator, and finite sections of the positive diagonal example.
    alpha, z = G(1, 2), G(4, -2)
    inv = invert(scale(z-alpha, eye(2)))
    require(gram(inv) == scale(Q(1, 25), eye(2)), "resolvent distance equality")
    for r in (1, 2, 4, 8):
        a = mat(r, r, lambda i, k: Q(int(i == k), 1+i))
        require(invert(a) == mat(r, r, lambda i, k: (1+i)*int(i == k)), "inverse growth")
        require(pair(eye(r)[-1], act(a, eye(r)[-1])) == Q(1, r), "closure sequence")
        reject(pair(eye(r)[-1], act(a, eye(r)[-1])) == 0, "zero attained on a finite section")
    # Parallelogram estimate in a complex line, with the distance minimizer known.
    y = (G(1, 2), G(3, 4))
    a, b = (G(0, 3), 0), (G(1, 1), 0)
    def distance_sq(x, y):
        return sum(gaussian(s-t).sq() for s, t in zip(x, y, strict=True))
    midpoint = tuple((p+q)*Q(1, 2) for p, q in zip(a, b, strict=True))
    require(distance_sq(a, b) == 2*distance_sq(y, a)+2*distance_sq(y, b)-4*distance_sq(y, midpoint)
            <= 2*distance_sq(y, a)+2*distance_sq(y, b)-4*25, "projection estimate")
    return len(winners), 2**(n-2)


def fourier_witnesses():
    kernel, rank, _ = central_kernel(1, 0, 1, 1, 1)
    require(kernel == {(0,): 1} and rank == cap(kernel, kernel) == 1, "singleton equality")
    require(block_characters((0,)) == (1,), "singleton degree")
    g, s = (1, 2, 0), (1, 0, 2)
    f = {g: 1, compose(g, s): 1}
    t = scale(Q(1, 2), permutation_sum(f, 3))
    left, right = gram(t), gram(adj(t))
    require(gram(left) == left and gram(right) == right and trace(left) == trace(right) == 1,
            "rank-one partial isometry")
    reject(left == right, "normal transform")
    require(hs2(t) == 1 and act(t, (1, 1, -2)) == (-2, 1, 1), "operator and HS equality")
    require(permutation_test((3,), f, 2) == 1, "sharpness cap")
    require(permutation_test((1, 1, 1), {p: 1 for p in permutations(range(3))}, 6) == 1,
            "singleton blocks")
    # Bessel in a complex orthogonal model, avoiding any square roots via a common scalar.
    # D conjugates the real plane representation and leaves the HS norm unchanged.
    j = G(0, 1)
    twist = ((j, 0, 0), (0, 1, 0), (0, 0, -1))
    require(gram(twist) == eye(3), "unitary change")
    values = [G(k+1, k*k-2) for k in range(6)]
    matrices = [mul(twist, mul(permutation_sum({p: 1}, 3), adj(twist))) for p in permutations(range(3))]
    operator = mat(3, 3, lambda i, k: sum(v*m[i][k] for v, m in zip(values, matrices, strict=True)))
    even, odd = sum(values), sum(v*sign(p) for v, p in zip(values, permutations(range(3)), strict=True))
    require(6*pair(values, values) == even.sq()+odd.sq()+2*trace(gram(operator)), "complex Bessel")
    reject(gram(operator) == mul(trn(operator), operator), "ordinary transpose for adjoint")
    # Conjugation in the central kernel matters for a non-real character of C4.
    character = (1, j, -1, -j)
    require(pair(character, character) == 4 and sum(v*v for v in character) == 0, "conjugated character")
    return trace(left)


def main():
    print("HilbertCrouzeix | Bloch vectors", bloch_and_resolvent(),
          "| compression degrees", compression(), "| endpoint winners/tested", spectral_witnesses())
    print("PartialPermutation | shapes", young_shapes(), "| tabloid tests",
          sum(polytabloids(n) for n in range(1, 6)), "| S3 weights", group_audit(),
          "| S3 norm squared", fourier_witnesses())
    print("TraceIdealTransportSupport | matrix pairs", trace_order(), "| absorptions", trace_transport())
    print("HadamardCubeFiber | one/two occupied cube labels", phase_audit())
    print("DirectCrouzeix | uniform_sharpness only | radius 1 | norm 2")
    print("PASS | exact finite witnesses and negative controls | NO_FORCED_LINK")


if __name__ == "__main__":
    main()
