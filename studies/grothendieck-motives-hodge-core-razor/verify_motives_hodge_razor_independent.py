"""Exact independent tests of finite rational examples. Run with python3 -I -B.

Matrices are tuples of columns. Relations track the original column labels.
The checks use congruence for inertia and traces of powers for separability.
No imports from, or subprocess calls to, the other verifier.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement, permutations, product
from math import factorial
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def same(actual, expected, message):
    if actual != expected:
        raise ArithmeticError(f"{message}: got {actual!r}, expected {expected!r}")


def pairs(x, y):
    return zip(x, y, strict=True)


def comparison_runs():
    """Check the path order on short strings in the one-object groupoid S3."""
    def after(left, right):
        return tuple(left[v] for v in right)

    group = tuple(permutations(range(3)))
    unit = group[0]
    inv = {x: tuple(x.index(i) for i in unit) for x in group}
    wrong_order = False
    count = 0
    for size in range(3):
        for word in product(group, repeat=2*size + 1):
            a, b, p = unit, unit, word[0]
            for x, y in pairs(word[1::2], word[2::2]):
                square = after(y, p)
                p = after(square, inv[x])
                same(after(p, x), square, "square orientation")
                a, b = after(x, a), after(y, b)
                same(after(inv[b], after(p, a)), word[0], "constant run")
                wrong_order |= after(a, after(p, inv[b])) != word[0]
            count += 1
    same(count, 7998, "exhaustive short runs")
    require(wrong_order, "order reversal must be detectable")
    print("Comparisons: 7998 noncommutative groupoid runs of lengths 0-2 OK")


def add(x, y):
    return tuple(a + b for a, b in pairs(x, y))


def times(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in pairs(x, y))


def eye(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def flip(a):
    width = len(a[0]) if a else 0
    require(all(len(v) == width for v in a), "ragged matrix")
    return tuple(tuple(col[i] for col in a) for i in range(width))


def rows(*r):
    return flip(r)


def diag(entries):
    return tuple(times(c, x) for c, x in pairs(entries, eye(len(entries))))


def apply(a, x):
    return tuple(dot(r, x) for r in flip(a))


def compose(a, b):
    return tuple(apply(a, x) for x in b)


def scale(c, a):
    return tuple(times(c, x) for x in a)


def flat(a):
    return tuple(c for col in a for c in col)


def trace(a):
    return sum(col[j] for j, col in enumerate(a))


def iterate(a, x, n):
    require(n >= 0, "negative exponent")
    for _ in range(n):
        x = apply(a, x)
    return x


def relations(a):
    """Kernel basis. Each dependent column has its own free coordinate."""
    pivots = {}
    free = []
    for v, tag in pairs(a, eye(len(a))):
        for i, (p, t) in pivots.items():
            v, tag = add(v, times(-v[i], p)), add(tag, times(-v[i], t))
        i = next((i for i, c in enumerate(v) if c), None)
        if i is None:
            free.append(tag)
        else:
            c = Q(1, 1) / v[i]
            pivots[i] = times(c, v), times(c, tag)
    return tuple(free)


def rank(a):
    return len(a) - len(relations(a))


def coordinates(basis, x):
    kernel = relations((*basis, x))
    require(len(kernel) == 1 and kernel[0][-1] == 1, "nonbasis or outside span")
    return times(-1, kernel[0][:-1])


def inverse(a):
    return tuple(coordinates(a, x) for x in eye(len(a)))


def gram(basis, form):
    return tuple(tuple(form(x, y) for x in basis) for y in basis)


def inertia(a):
    """Symmetric elimination, including the all-isotropic basis case."""
    same(flip(a), a, "symmetry")
    if not any(flat(a)):
        return (0, 0, len(a))
    basis = eye(len(a))
    for i, j in combinations_with_replacement(range(len(a)), 2):
        v = basis[i] if i == j else add(basis[i], basis[j])
        w = apply(a, v)
        pivot = dot(v, w)
        if pivot:
            rest = tuple(add(e, times(-Q(c) / pivot, v))
                         for k, (c, e) in enumerate(pairs(w, basis)) if k != i)
            p, m, z = inertia(compose(flip(rest), compose(a, rest)))
            return p + int(pivot > 0), m + int(pivot < 0), z
    raise ArithmeticError("missed a nonzero symmetric form")


def spectral(a):
    """Return monic minimal polynomial (ascending) and semisimplicity.

    The trace pairing on Q[A] has rank the number of distinct eigenvalues:
    over a splitting field its matrix is Vandermonde times the diagonal
    of positive integer multiplicities times transposed Vandermonde.
    Its size equals the first dependency degree of I,A,... .
    """
    powers = [eye(len(a))]
    for d in range(1, len(a) + 1):
        powers.append(compose(a, powers[-1]))
        kernel = relations(tuple(map(flat, powers)))
        if kernel:
            poly, = kernel
            same(poly[-1], 1, "nonmonic dependency")
            same(any(apply(tuple(map(flat, powers)), poly)), False, "annihilator")
            pairing = gram(powers[:-1], lambda x, y: trace(compose(x, y)))
            return poly, rank(pairing) == d
    raise ArithmeticError("missing polynomial dependency")


def dagger(g, a):
    return compose(inverse(g), compose(flip(a), g))


def centralizer(ops):
    units = matrix_units(len(ops[0]))
    tests = tuple(tuple(x - y for b in ops for x, y in
                        pairs(flat(compose(a, b)), flat(compose(b, a))))
                  for a in units)
    return tuple(tuple(apply(tuple(m[j] for m in units), coefficients)
                       for j in range(len(ops[0]))) for coefficients in relations(tests))


def matrix_units(n):
    return tuple(tuple(times(c, u) for c in v) for u, v in product(eye(n), repeat=2))


def operators():
    g = diag((1, 2))
    ident = eye(2)
    units = matrix_units(2)
    e11, e12, e21, e22 = units
    same(compose(e12, e21), e11, "matrix unit convention")
    same(compose(e21, e12), e22, "reversed product")
    same(trace(e11), trace(e22), "trace collision")
    require(trace(compose(e11, e11)) != trace(compose(e11, e22)), "third trace")
    same(dagger(g, e12), scale(Q(1, 2), e21), "weighted adjoint")
    for x, y in product(units, repeat=2):
        same(dagger(g, dagger(g, x)), x, "involutivity")
        same(dagger(g, compose(x, y)), compose(dagger(g, y), dagger(g, x)),
             "opposite products")
    positive = gram(units, lambda x, y: trace(compose(x, dagger(g, y))))
    same(positive, diag((1, Q(1, 2), 2, 1)), "trace metric on all maps")
    same(inertia(positive), (4, 0, 0), "Rosati positivity")
    same(inertia(gram(units, lambda x, y: trace(compose(x, y)))), (3, 1, 0),
         "ordinary trace pairing")
    for basis, radical in [((ident,), ()), ((ident, e12), ((0, 1),)),
                           ((e11, e12, e22), ((0, 1, 0),)), (units, ())]:
        vectors = tuple(map(flat, basis))
        coordinates(vectors, flat(ident))
        for x, y in product(basis, repeat=2):
            coordinates(vectors, flat(compose(x, y)))
        pairing = gram(basis, lambda x, y: trace(compose(x, y)))
        same(relations(pairing), radical, "trace radical")
        closed = all(rank((*vectors, flat(dagger(g, a)))) == len(basis) for a in basis)
        same(closed, not radical, "adjoint closure in the displayed examples")
        if radical:
            same(compose(e12, e12), scale(0, ident), "square-zero ideal")
            for x in basis:
                for y in (compose(e12, x), compose(x, e12)):
                    coordinates((flat(e12),), flat(y))
    f = rows((1, -4), (2, 1))
    s = rows((0, 2), (1, 0))
    scalar = scale(3, ident)
    bad = rows((3, 3), (0, 3))
    same(dagger(g, s), s, "self-adjoint")
    same(spectral(s), ((-2, 0, 1), True), "nonsplit self-adjoint")
    same(spectral(f), ((9, -2, 1), True), "similitude")
    same(compose(dagger(g, f), f), scale(9, ident), "F*F")
    same(spectral(bad), ((9, -6, 1), False), "repeated minimal root")
    same(spectral(scalar), ((-3, 1), True), "repeated characteristic root only")
    require(compose(dagger(g, bad), bad) != compose(bad, dagger(g, bad)), "bad normality")
    same(compose(bad, e12), compose(e12, bad), "central in dual numbers")
    same(len(centralizer((bad, dagger(g, bad)))), 1, "adjoint pair centralizer")
    for a, dim, fixed in [(f, 2, 0), (bad, 2, 1), (scalar, 4, 2)]:
        comm = centralizer((a,))
        same(rank(tuple(map(flat, comm))), dim, "commutant dimension")
        require(all(compose(x, a) == compose(a, x) for x in comm), "commutant equations")
        same(len(relations(tuple(add(x, times(-1, y)) for x, y in pairs(a, scalar)))),
             fixed, "Tate space")
    same(len(centralizer(units)), 1, "full action has scalar centralizer")
    for m in range(1, 10):
        power = tuple(iterate(bad, v, m) for v in ident)
        same(trace(power), 2 * 3**m, "power traces agree")
        same(power[1][0], m * 3**m, "Jordan growth")
    hyperbolic = rows((0, 1), (1, 0))
    same(inertia(hyperbolic), (1, 1, 0), "split form")
    same(dagger(hyperbolic, e12), e12, "indefinite self-adjoint")
    same(spectral(e12), ((0, 0, 1), False), "nilpotent")
    same(trace(compose(e12, dagger(hyperbolic, e12))), 0, "lost positivity")
    for y in ident:
        same(apply(e12, y), times(dot(ident[0], apply(hyperbolic, y)), ident[0]),
             "isotropic rank-one construction")
    generated = (e12, dagger(g, e12))
    products = tuple(compose(x, y) for x, y in product(generated, repeat=2))
    same(rank(tuple(map(flat, generated+products))), 4, "repair by adjoining adjoint")
    same(gram((ident, e12), lambda x, y: trace(compose(x, y))), diag((2, 0)),
         "dual number trace")
    for t in (e12, f, s, bad):
        a = rows((1, 2), (0, 1))
        ai = inverse(a)
        moved = compose(ai, compose(t, a))
        new_g = compose(flip(a), compose(g, a))
        same(dagger(new_g, moved), compose(ai, compose(dagger(g, t), a)), "sheared metric")
        same(spectral(moved), spectral(t), "spectral change of basis")
    alternating = rows((0, 1), (-1, 0))
    same(compose(dagger(alternating, bad), bad), scale(9, ident), "alternating null")
    half = Q(1, 2)
    shear_metric = rows((1, half), (half, Q(9, 4)))
    normal_count = defective_count = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        x = rows((a, b), (c, d))
        star = dagger(g, x)
        norm = compose(star, x)
        poly, ss = spectral(x)
        scalar_case = a == d and b == c == 0
        same(poly, (-a, 1) if scalar_case else (a*d - b*c, -a-d, 1), "quadratic")
        same(ss, scalar_case or (a-d)**2 + 4*b*c != 0, "discriminant check")
        # Either the skew part vanishes or the whole map commutes with
        # the skew generator, forcing equal diagonals and opposite weights.
        normal = b == 2*c or (a == d and b == -2*c)
        same(norm == compose(x, star), normal, "plane normality criterion")
        normal_count += int(normal)
        defective_count += int(not ss)
        moved = rows((a-half*c, b+half*(a-d)-half**2*c), (c, d+half*c))
        same(trace(compose(dagger(shear_metric, moved), moved)), trace(norm),
             "trace in sheared coordinates")
        if b == -2*c:
            same(dagger(diag((1, -2)), x), x, "indefinite anisotropic adjoint")
            require(ss, "anisotropic self-adjoint")
        same(trace(norm), a*a + Q(b*b, 2) + 2*c*c + d*d, "positive trace")
        if star == x or norm == compose(x, star) or norm == scale(norm[0][0], ident):
            require(ss, "nondiagonalizable positive normal map")
    same((normal_count, defective_count), (85, 56), "plane census")
    print("Operators: weighted adjoint, trace radicals, commutants, 625 matrices OK")
    return f, bad


def rectangular():
    source, target = diag((1, 2)), diag((3, 5, 7))
    examples = (rows((0, 0), (0, 0), (0, 0)), rows((1, 2), (2, 4), (0, 0)),
                rows((1, 2), (1, -1), (3, 0)))
    for expected_rank, f in enumerate(examples):
        adj = compose(inverse(source), compose(flip(f), target))
        a = compose(adj, f)
        same(rank(f), expected_rank, "rectangular rank")
        same(relations(a), relations(f), "kernel of adjoint product")
        same(trace(a), sum(Q(target[i][i], source[j][j])*c*c
                           for j, col in enumerate(f) for i, c in enumerate(col)),
             "rectangular trace positivity")
        require(spectral(a)[1], "self-adjoint product")
        # In dimension two, interpolate by rank. On im(a) at rank one
        # the sole eigenvalue is tr(a), so a/tr(a)^2 is the partial inverse.
        p = (inverse(a) if expected_rank == 2 else
             scale(Q(1)/trace(a)**2, a) if expected_rank else a)
        rev = compose(p, adj)
        same(compose(f, compose(rev, f)), f, "image splitting")
        same(compose(rev, compose(f, rev)), rev, "inverse on summand")
        for projector, form in [(compose(f, rev), target), (compose(rev, f), source)]:
            same(compose(projector, projector), projector, "idempotent")
            same(dagger(form, projector), projector, "orthogonal summand")
    print("Rectangular trace tests and rational splittings in ranks 0-2 OK")


def local_tests():
    # Arithmetic and geometric Frobenius act inversely in this example.
    n = matrix_units(3)[1]
    inertia_generator = diag((1, 1, -1))
    arithmetic = diag((3, 1, 2))
    geometric = inverse(arithmetic)
    same(compose(n, n), scale(0, eye(3)), "monodromy")
    same(compose(arithmetic, n), scale(3, compose(n, arithmetic)), "arithmetic degree")
    same(compose(geometric, n), scale(Q(1, 3), compose(n, geometric)), "geometric degree")
    require(spectral(arithmetic)[1] and spectral(geometric)[1], "semisimple Frobenius")
    fixed_kernel = relations(tuple(x + add(y, times(-1, z))
                                   for x, y, z in zip(n, inertia_generator, eye(3), strict=True)))
    same(fixed_kernel, eye(3)[:1], "inertia invariants in monodromy kernel")
    restricted = tuple(coordinates(fixed_kernel, apply(geometric, v)) for v in fixed_kernel)
    same(restricted, ((Q(1, 3),),), "local reciprocal factor denominator 1-T/3")
    print("Local example: nonzero N, inverse conventions, invariant kernel OK")


class GradedRing:
    """A rational multiplication table in increasing codimension."""

    def __init__(self, degrees, product_rule, ample):
        self.n = degrees[-1]
        self.degree = degrees
        self.basis = b = eye(len(degrees))
        self.pieces = tuple(tuple(v for v, d in pairs(b, degrees) if d == i)
                            for i in range(self.n + 1))
        self.table = tuple(tuple(product_rule(i, j) for j in range(len(b)))
                           for i in range(len(b)))
        for i, (x, line) in enumerate(pairs(b, self.table)):
            same(line[0], x, "unit")
            for j, xy in enumerate(line):
                same(xy, self.table[j][i], "commutativity")
                require(all(c == 0 or k == degrees[i] + degrees[j]
                            for c, k in pairs(xy, degrees)), "grading")
                for k, yz in enumerate(self.table[j]):
                    same(apply(self.table[k], xy), apply(line, yz), "associativity")
                for c in xy:
                    require(type(c) in (int, Q), "inexact structure coefficient")
        same(rank(gram(b, self.pairing)), len(b), "perfect pairing")
        self.h = ample
        self.l = tuple(self.cup(ample, x) for x in b)

    def cup(self, x, y):
        return apply(tuple(apply(line, y) for line in self.table), x)

    def pairing(self, x, y):
        return self.cup(x, y)[-1]

    def hl_ranks(self):
        return tuple(rank(tuple(iterate(self.l, x, self.n - 2*i) for x in vs))
                     for i, vs in enumerate(self.pieces[:self.n//2 + 1]))

    def polarize(self, raw_signatures):
        n, l = self.n, self.l
        same(self.hl_ranks(), tuple(map(len, self.pieces[:n//2 + 1])), "Hard Lefschetz")
        same(len(raw_signatures), n//2 + 1, "number of tested degrees")
        strings = []
        weights = []
        for i, signature in enumerate(raw_signatures):
            vs, dual = self.pieces[i], self.pieces[n-i]
            top = tuple(iterate(l, v, n-2*i) for v in vs)
            same(rank(dual), len(vs), "complementary dimensions")
            same(rank(dual + top), len(vs), "HL image")
            primitive = tuple(apply(vs, c) for c in relations(compose(l, top)))
            same(len(primitive), len(vs) - (len(self.pieces[i-1]) if i else 0),
                 "primitive multiplicity")
            raw = gram(primitive, lambda x, y: self.pairing(iterate(l, x, n-2*i), y))
            same(inertia(raw), signature, "primitive signature before sign correction")
            signed = scale((-1)**i, raw)
            same(inertia(signed), (len(primitive), 0, 0), "primitive definiteness")
            for r in range(n - 2*i + 1):
                for j, v in enumerate(primitive):
                    strings.append(iterate(l, v, r))
                    weights.append((i, r, j, signed))
        same(len(strings), len(self.basis), "string count")
        same(rank(tuple(strings)), len(strings), "Lefschetz direct sum")
        change = inverse(tuple(strings))
        # Test both the predecessor and the sl2-normalized lowering.
        down = []
        lower = []
        reflection = []
        for k, (p, r, j, form) in enumerate(weights):
            length = n - 2*p
            prev = strings[k-len(form)] if r else times(0, strings[k])
            down.append(prev)
            lower.append(times(r*(length-r+1), prev))
            reflection.append(times((-1)**p, strings[k+(length-2*r)*len(form)]))
        self.down = compose(tuple(down), change)
        self.lower = compose(tuple(lower), change)
        self.star = compose(tuple(reflection), change)
        same(compose(self.star, self.star), self.basis, "reflection involution")
        bracket = tuple(add(a, times(-1, b)) for a, b in
                        pairs(compose(self.lower, l), compose(l, self.lower)))
        same(bracket, diag(tuple(n-2*d for d in self.degree)), "lowering bracket")
        metric = gram(weights, lambda a, b: a[3][b[2]][a[2]] if a[:2] == b[:2] else 0)
        g = compose(flip(change), compose(metric, change))
        same(inertia(g), (len(strings), 0, 0), "transported polarization")
        same(compose(gram(self.basis, self.pairing), self.star), g, "reflected metric")
        same(dagger(g, l), self.down, "adjoint of L for unweighted strings")
        # Independent closed formula for the weighted metric in the report.
        factors = tuple(factorial(r)*factorial(n-2*p)//factorial(n-2*p-r)
                        for p, r, _, _ in weights)
        weight = compose(tuple(strings), compose(diag(factors), change))
        self.s = compose(self.star, weight)
        self.metric = compose(g, weight)
        pairing = gram(self.basis, self.pairing)
        same(compose(pairing, self.s), self.metric, "weighted reflection")
        same(inertia(self.metric), (len(strings), 0, 0), "weighted positive metric")
        same(dagger(self.metric, l), self.lower, "weighted adjoint of L")
        sinv = inverse(self.s)
        for t in (l, self.lower, self.s, matrix_units(len(strings))[1 % len(strings)]):
            same(dagger(self.metric, t), compose(sinv, compose(dagger(pairing, t), self.s)),
                 "conversion of transposes")
        ll = compose(l, self.lower)
        for d in range(n+1):
            # Recover string projectors from L Lambda and grade alone.
            roots = tuple((d-p)*(n-d-p+1) for p in range(min(d, n-d)+1))
            same(len(set(roots)), len(roots), "distinct possible eigenvalues")
            for index, root in enumerate(roots):
                projection = diag(tuple(int(s == d) for s in self.degree))
                for other in roots:
                    if root != other:
                        shifted = tuple(add(v, times(-other, x)) for v, x in pairs(ll, self.basis))
                        projection = scale(Q(1, root-other), compose(shifted, projection))
                for v, (p, r, _, _) in pairs(strings, weights):
                    same(apply(projection, v), times(int(p == index and p+r == d), v),
                         "interpolated string projector")
        for i, v in enumerate(strings):
            for j, w in enumerate(strings):
                p, r, a, form = weights[i]
                q, s, b, _ = weights[j]
                target = (-1)**p * form[b][a] if p == q and r+s == n-2*p else 0
                same(self.pairing(v, w), target, "string pairing")
        return g

    def substitutions(self, f, multiplicative, ss):
        same(rank(f), len(self.basis), "invertibility")
        same(f[0], self.basis[0], "fixed unit")
        same(apply(f, self.h), times(3, self.h), "ample scaling")
        same(compose(f, self.l), scale(3, compose(self.l, f)), "L covariance")
        same(spectral(f)[1], ss, "full operator semisimplicity")
        same(all(apply(f, self.table[i][j]) == self.cup(x, y)
                 for i, x in enumerate(f) for j, y in enumerate(f)), multiplicative,
             "ring homomorphism test")
        for d, col in pairs(self.degree, f):
            require(all(not c or e == d for e, c in pairs(self.degree, col)), "graded F")

    def cycles(self, indices, radical_indices, missing, f):
        sub = tuple(self.basis[i] for i in indices)
        coordinates(sub, self.h)
        coordinates(sub, self.basis[0])
        for x in sub:
            coordinates(sub, apply(f, x))
            for y in sub:
                coordinates(sub, self.cup(x, y))
        radical = tuple(apply(sub, v) for v in relations(gram(sub, self.pairing)))
        same(radical, tuple(self.basis[i] for i in radical_indices), "cycle radical")
        self.criteria(sub, not radical)
        for i, vs in enumerate(self.pieces):
            fixed = relations(tuple(add(apply(f, x), times(-3**i, x)) for x in vs))
            tate = tuple(apply(vs, c) for c in fixed)
            chosen = tuple(self.basis[j] for j in indices if self.degree[j] == i)
            same(rank(chosen + tate), len(tate), "cycle eligibility")
            same(len(tate) - len(chosen), missing.get(i, 0), "eligible class defect")

    def criteria(self, sub, perfect):
        same(rank(sub), len(sub), "independent cycle basis")
        split = tuple(tuple(x for x in sub if x in vs or rank((*vs, x)) == len(vs))
                      for vs in self.pieces)
        same(sum(map(len, split)), len(sub), "graded basis")
        sizes = tuple(map(len, split))
        same(sizes == sizes[::-1], perfect, "symmetric profile")
        same(rank(gram(sub, self.pairing)) == len(sub), perfect, "perfect testing")
        internal = True
        for i in range(self.n//2 + 1):
            image = tuple(iterate(self.l, x, self.n-2*i) for x in split[i])
            target = split[self.n-i]
            same(rank(target + image), len(target), "internal L power")
            internal &= rank(image) == len(target)
        same(internal, perfect, "internal HL")
        for operator in (self.lower, self.down, self.star, self.s):
            same(rank(sub + compose(operator, sub)) == len(sub), perfect,
                 "lowering and reflection tests")

    def tensor_rule(self, weights, parity):
        def ok(src, dst):
            return (dst-src) % 2 == 0 if parity else dst >= src

        def allowed(t):
            return all(not c or ok(i, j) for col, i in pairs(t, weights)
                       for c, j in pairs(col, weights))

        same(tuple(i for i, d in enumerate(weights) if not ok(0, d)), (2,),
             "exactly e is excluded")
        for i, j in product(range(len(weights)), repeat=2):
            z = weights[i] + weights[j]
            require(all(not c or ok(z, d) for c, d in pairs(self.table[i][j], weights)),
                    "multiplication rule")
            same(ok(weights[i], weights[j]), ok(-weights[j], -weights[i]), "dual rule")
        pairing = gram(self.basis, self.pairing)
        for t in (pairing, inverse(pairing)):
            require(all(not c or (ok(weights[i]+weights[j], 0) and ok(0, weights[i]+weights[j]))
                        for i, col in enumerate(t)
                        for j, c in enumerate(col)), "pairing and inverse pairing")
        require(allowed(self.l), "L must be permitted")
        same(allowed(self.lower), parity, "lowering admissibility")
        if parity:
            u = diag(tuple((-1)**d for d in weights))
            same(compose(u, u), self.basis, "involution")
            same(dagger(self.metric, u), u, "orthogonal involution")
            for sign in (-1, 1):
                proj = scale(Q(1, 2), tuple(add(x, times(sign, y)) for x, y in pairs(self.basis, u)))
                same(compose(proj, proj), proj, "parity splitting")
                same(rank(proj), 1 if sign < 0 else 3, "parity dimensions")
        else:
            same(apply(self.lower, self.basis[4]), self.basis[2], "forbidden map")


def pencil(n, norms):
    # Basis h^d, h^(d-1)e_i in interior degrees. Distinct e_i multiply to 0.
    require(0 <= n <= 3 and (n >= 2 or not norms), "pencil dimensions")
    labels = [(d, j) for d in range(n+1)
              for j in range(1 + (len(norms) if 0 < d < n else 0))]
    basis = eye(len(labels))
    zero = times(0, basis[0])

    def rule(i, j):
        a, u = labels[i]
        b, v = labels[j]
        if u and v and u != v:
            return zero
        key = (a+b, 0 if u and v else u+v)
        return (times(-norms[u-1] if u and v else 1, basis[labels.index(key)])
                if key in labels else zero)

    return GradedRing(tuple(d for d, j in labels), rule, basis[1] if n else zero)


def square(ample):
    # Non-monomial Lefschetz strings in Q[x,y]/(x^3,y^3).
    labels = sorted(product(range(3), repeat=2), key=sum)
    basis = eye(len(labels))

    def rule(i, j):
        key = add(labels[i], labels[j])
        return basis[labels.index(key)] if key in labels else times(0, basis[0])

    return GradedRing(tuple(map(sum, labels)), rule, apply(basis[1:3], ample))


def graded_examples(good, bad):
    plus, minus, empty = (1, 0, 0), (0, 1, 0), (0, 0, 0)
    for n in range(4):
        h_only = pencil(n, ())
        same(h_only.polarize([plus] + [empty]*(n//2)), eye(n+1), "pure ample chain")
        h_only.cycles(range(n+1), (), {}, diag(tuple(3**i for i in range(n+1))))
    for n in (2, 3):
        ring = pencil(n, (1,))
        same(ring.polarize((plus, minus)), eye(2*n), "positive string metric")
        ring.tensor_rule((0, 0, 1, 0) if n == 2 else (0, 0, -1, 0, 1, 0), n == 2)
        scalar = diag(tuple(3**d for d in ring.degree))
        ring.substitutions(scalar, True, True)
        ring.cycles(tuple(i for i in range(2*n) if i != 2),
                    (4,) if n == 3 else (), {1: 1}, scalar)
        ring.cycles(range(2*n), (), {}, scalar)
        same(ring.cup(ring.basis[2], ring.basis[2]), times(-1, ring.basis[3]), "e squared")
        if n == 3:
            same(apply(ring.l, ring.basis[2]), ring.basis[4], "lost predecessor")
            same(ring.pairing(ring.basis[2], ring.basis[4]), -1, "missing dual")
            ring.cycles((0, 1, 3, 5), (), {1: 1, 2: 1}, scalar)
    surface = pencil(2, (1, 2))
    g = surface.polarize((plus, (0, 2, 0)))
    same(g, diag((1, 1, 1, 2, 1)), "rank-five metric")
    for a, valid in [(good, True), (bad, False), (scale(3, eye(2)), True)]:
        b = surface.basis
        f = (b[0], times(3, b[1]), *(apply(b[2:4], v) for v in a), times(9, b[4]))
        surface.substitutions(f, valid, valid)
        norm = compose(dagger(surface.metric, f), f)
        same(norm == diag((1, 9, 9, 9, 81)), valid, "degreewise similitude")
        if valid:
            surface.cycles((0, 1, 4), (), {1: 0 if a == good else 2}, f)
    wrong = pencil(2, (1, -1))
    same(wrong.hl_ranks(), (1, 3), "HL without HR")
    same(inertia(gram(wrong.basis[2:4], wrong.pairing)), (1, 1, 0), "HR obstruction")
    u, v = wrong.basis[2:4]
    hyperbolic_frame = (add(u, v), times(Q(1, 2), add(u, times(-1, v))))
    same(gram(hyperbolic_frame, wrong.pairing), rows((0, -1), (-1, 0)),
         "indefinite middle products in isotropic basis")
    isotropic = add(*wrong.basis[2:4])
    sub = (wrong.basis[0], wrong.h, isotropic, wrong.basis[-1])
    same(relations(gram(sub, wrong.pairing)), ((0, 0, 1, 0),), "surface fails without HR")
    same(wrong.cup(isotropic, isotropic), (0,)*5, "isotropic square")
    for direction in ((1, 1), (2, 3), (Q(1, 2), 1)):
        square(direction).polarize((plus, minus, plus))
    box = square((1, 1))
    box.polarize((plus, minus, plus))
    powers = tuple(iterate(box.l, box.basis[0], j) for j in range(5))
    p = add(box.basis[1], times(-1, box.basis[2]))
    q = add(add(box.basis[3], box.basis[5]), times(-1, box.basis[4]))
    same(tuple(dot(v, apply(box.metric, v)) for v in (powers[0], p, q)), (6, 2, 3),
         "square primitive norms")
    for extra, perfect in [((q,), True), ((add(apply(box.l, p), q), iterate(box.l, p, 2)), False)]:
        sub = powers + extra
        for a, b in product(sub, repeat=2):
            coordinates(sub, box.cup(a, b))
        box.criteria(sub, perfect)
    same(square((1, 0)).hl_ranks(), (0, 1, 3), "singular Lefschetz map")
    print("Rings: degrees 0-4, HL and HR, strings, cycle defects and repairs OK")


def doubles():
    i = eye(2)
    e = matrix_units(2)[1]
    unipotent = rows((1, 1), (0, 1))
    zero = (0, 0)
    monodromy = (zero+zero, zero+zero, i[0]+zero, i[1]+zero)
    same(compose(monodromy, monodromy), scale(0, eye(4)), "N squared")
    for u, ss in [(i, True), (unipotent, False)]:
        f = tuple(times(3, x)+zero for x in u) + tuple(zero+x for x in u)
        same(rank(tuple(add(x, times(-1, y)) for x, y in pairs(u, i))), int(not ss), "rank U-I")
        for j in range(1, 10):
            power = tuple(iterate(u, v, j) for v in i)
            same(power, rows((1, 0 if ss else j), (0, 1)), "U powers")
            same(trace(tuple(iterate(f, v, j) for v in eye(4))), 2*(3**j+1), "tensor traces")
        same(compose(f, monodromy), scale(3, compose(monodromy, f)), "FN=3NF")
        same(spectral(f), ((3, -4, 1) if ss else (9, -24, 22, -8, 1), ss),
             "tensor Frobenius")
        kernel = relations(monodromy)
        same(kernel, eye(4)[:2], "ker N with trivial inertia")
        geo = tuple(coordinates(kernel, apply(inverse(f), v)) for v in kernel)
        same(geo, scale(Q(1, 3), inverse(u)), "geometric inverse")
        same(spectral(geo)[1], ss, "restricted Jordan block")
        same(trace(geo), Q(2, 3), "Euler trace")
        same(geo[0][0]*geo[1][1] - geo[0][1]*geo[1][0], Q(1, 9), "Euler determinant")
        same(len(centralizer((u,))), 4 if ss else 2, "U commutant")
        same(len(centralizer((f, monodromy))), 4 if ss else 2, "pair commutant")
        for a in (i, e):
            same(compose(a, u), compose(u, a), "common test algebra")
    for a, defect in [(rows((1, 0), (1, 0)), 1), (i, 0)]:
        same(tuple(rank((r,)) for r in flip(a)), (1, 1), "individual rows")
        same(rank(a[1:]), 1-defect, "test on second coordinate")
        same(len(relations(a)), defect, "row test kernel")
        same(2 - rank(a), defect, "row test cokernel")
        same(len(relations(a)) - (2 - rank(a)), 0, "unchanged index")
    print("Tensor pair: Jordan defect, same local determinant, row tests and commutant OK")


SOURCES = {
    "ComparatorChallenges/GrothendieckElementaryExpansion.lean":
        "9b2e52c8286079d5bea2dcc70cf382e4f6de44e324780e665d38377129553056",
    "curve389/V/paper.tex":
        "6e377b2af655f9e9fdc2ff28e91159015dcbe25c2a7e9b3cac6c4a0c6e3f53d8",
    "curve389/XII/paper.tex":
        "c755fc38722e68ba072f05f5400d12bf85cff6110086258d231c9c3cf18d02bb",
    "curve389/XIII/paper.tex":
        "d016daa861e80d09fa1c0259fcf2f788bbf99bd60d2be41b826c61cf4c066d7a",
    "curve389/XXIX/paper.tex":
        "5c3720acd47668582b47cf4de974f9964e5a2c82bb23f27d8337ea90666c4e75",
}


def quotations():
    root = Path(__file__).resolve().parent
    if not (root / "refs").is_dir():
        print("Sources: refs/ absent, quotation checks skipped")
        return
    sources = {}
    for key, fingerprint in SOURCES.items():
        raw = (root / "refs" / key).read_bytes()
        same(sha256(raw).hexdigest(), fingerprint, key)
        sources[key] = raw.splitlines(keepends=True)
    lead = re.compile(rb"`refs/([A-Za-z0-9_./]+):([1-9][0-9]*)(?:-([1-9][0-9]*))?`\n")
    quoted = set()
    counts = [0, 0]
    for name in ("GROTHENDIECK_HODGE_MOTIVES_RAZOR.md",
                 "RECURSIVE_WHY_PEEL_MOTIVES_RAZOR.md",
                 "MOTIVES_RAZOR_ADVERSARIAL_AUDIT.md", "MOTIVES_RAZOR_RECEIPT.md"):
        path = root / name
        if not path.exists() and name != "GROTHENDIECK_HODGE_MOTIVES_RAZOR.md":
            continue
        lines = path.read_bytes().splitlines(keepends=True)
        for i, line in enumerate(lines):
            if b".tex:" not in line and b".lean:" not in line:
                continue
            location = f"{name} line {i+1}"
            match = lead.fullmatch(line)
            require(match is not None, f"unparsed source at {location}")
            key = match[1].decode("ascii")
            start = int(match[2])
            end = int(match[3] or match[2])
            require(key in sources and start <= end <= len(sources[key]), location)
            fence = [b"```\n"]
            expected = fence + sources[key][start-1:end] + fence
            same(lines[i+1:i+1+len(expected)], expected, location)
            if name == "GROTHENDIECK_HODGE_MOTIVES_RAZOR.md":
                quoted.add(key)
            counts[int(key.endswith(".tex"))] += 1
    same(quoted, set(SOURCES), "source coverage")
    print(f"Sources: 5 digests, {counts[0]} Lean and {counts[1]} TeX blocks byte-exact")


if __name__ == "__main__":
    comparison_runs()
    graded_examples(*operators())
    rectangular()
    local_tests()
    doubles()
    quotations()
    if (Path(__file__).resolve().parent / "refs").is_dir():
        print("PASS: finite rational tests and source excerpts only. NO_FORCED_LINK")
    else:
        print("PASS: finite rational tests only (refs/ absent). NO_FORCED_LINK")
