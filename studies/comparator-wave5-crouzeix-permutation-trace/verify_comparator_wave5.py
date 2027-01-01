"""Deterministic finite checks for the proofs. No Lean elaboration is performed."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
import json
from math import comb, factorial
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
REF = BASE / 'refs' / 'ComparatorChallenges'


def check(condition, label):
    if not condition:
        raise ValueError(label)


def sources():
    if not REF.is_dir():
        print('source SKIP | refs/ComparatorChallenges absent | standalone mode')
        return
    pins = {
        'HilbertCrouzeix': ('23841ffc513082acb9bb26c50733c4efa852c41f94ec018d8271c0a74feae099',
                            [(1, 143)], [115, 121, 131, 136]),
        'PartialPermutation': ('b4a79c0885d12cac3b96953267880e30366e7a0d99b29aadd05e45b00805431f',
                               [(1, 116)], [110]),
        'TraceIdealTransportSupport': ('d6c228b57bb7df92e03b09d12d23e0d3d9dda330a165e986fecfc2aabd4a2b05',
                                       [(1, 237)], [61, 71, 72, 74, 76, 79, 91, 92, 94,
                                                    134, 157, 158, 159, 164, 193, 225, 229]),
        'HadamardCubeFiber': ('9f412781be8b38c88a6efb3a4528d4c990071a233cd931612d4710213d6366a1',
                              [(1, 37)], [28]),
        'DirectCrouzeix': ('6aff79e03dee428cf5a677dba39da0fe14fe3d9a989a7e6d4bc0f3bf2a148d22',
                           [(7, 32), (37, 38)], [37]),
    }
    doc = (BASE / 'COMPARATOR_WAVE5_FULL_SOLVES.md').read_bytes()
    total = 0
    for name, (pin, spans, lines) in pins.items():
        data = (REF / (name + '.lean')).read_bytes()
        check(sha256(data).hexdigest() == pin, name + ' source changed')
        text = data.splitlines(True)
        decl = set()
        for start, end in spans:
            code = b''.join(text[start - 1:end])
            marker = f'### `{name}.lean:{start}–{end}`\n\n```lean\n'.encode()
            check(doc.count(marker + code + b'```\n') == 1, name + ' literal source block')
            check(marker + code.replace(b'sorry', b'changed', 1) + b'```\n' not in doc
                  or b'sorry' not in code, name + ' altered quotation')
            decl.update(re.findall(r'^(?:lemma|theorem) (\w+)', code.decode(), re.M))
        listed = json.loads((REF / (name + '.json')).read_bytes())['theorem_names']
        expected = {goal.split('.')[-1] for goal in listed}
        if name == 'DirectCrouzeix':
            expected.remove('complete_crouzeix')
        check(decl == expected and len(expected) == len(lines), name + ' declaration coverage')
        check({text[i-1].decode().split()[1] for i in lines} == expected, name + ' locator')
        total += len(expected)
    check(total == 24, 'goal count')
    print('source PASS | 4 whole files + 1 separate theorem | 24 declarations | 6 literal blocks')


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    cols = transpose(b)
    check(len(a[0]) == len(b), 'product dimensions')
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def plus(a, b, sign=1):
    check(len(a) == len(b) and len(a[0]) == len(b[0]), 'sum dimensions')
    return [[x + sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def zero(n, m):
    return [[0]*m for _ in range(n)]


def hs(a):
    return sum(x*x for row in a for x in row)


def power(a, k):
    p = eye(len(a))
    for _ in range(k):
        p = mul(p, a)
    return p


def polynomial(a, x, blocks):
    # Coefficient columns package a tensor. The second factor acts by right transpose.
    result = zero(len(x), len(blocks[0]))
    for k, b in enumerate(blocks):
        result = plus(result, mul(mul(power(a, k), x), transpose(b)))
    return result


def hilbert():
    # Real coordinate pairs for complex arithmetic in the sphere formula.
    def cmul(z, w):
        a, b = z
        c, d = w
        return a*c - b*d, a*d + b*c

    def conj(z):
        return z[0], -z[1]

    def sq(z):
        return z[0]**2 + z[1]**2

    def add(*v):
        return tuple(map(sum, zip(*v)))

    a, b, c, d = (1, -1), (2, 3), (0, -2), (-1, 4)
    cases = mismatches = 0
    for p, q, r in product(range(-2, 3), repeat=3):
        n = p*p + q*q + r*r
        u, v = (F(1-n, 1+n), F(2*p, 1+n)), (F(2*q, 1+n), F(2*r, 1+n))
        s = sq(u)-sq(v)
        t, w = cmul((2, 0), cmul(conj(u), v))
        check(s*s+t*t+w*w == 1 and sq(u)+sq(v) == 1, 'sphere identity')
        direct = add(cmul(conj(u), add(cmul(a, u), cmul(b, v))),
                     cmul(conj(v), add(cmul(c, u), cmul(d, v))))
        diag = add(cmul(a, (1+s, 0)), cmul(d, (1-s, 0)))
        image = add(diag, cmul(b, (t, w)), cmul(c, (t, -w)))
        check(image == add(direct, direct), 'real affine projection')
        mismatches += int(image != add(diag, cmul(b, (t, -w)), cmul(c, (t, w))))
        cases += 1
    check(mismatches > 0, 'conjugation mutant must fail')
    # N=2E12 maps sphere to (t,w), killing s. Two poles map to zero.
    n = [[0, 2], [0, 0]]
    ident = eye(2)
    check(mul(n, n) == zero(2, 2) and mul(transpose(n), n) == [[0, 0], [0, 4]],
          'non-normal nilpotent and squared norm')
    check(mul(n, transpose(n)) != mul(transpose(n), n), 'normality mutant')
    check(2*1*1 == 1**2 + 1**2 and 2*1*2 < 1**2 + 2**2, 'Rayleigh saturation and slack')
    check(polynomial(n, ident, [zero(2, 2), ident]) == n, 'linear polynomial evaluation')
    check(polynomial(n, [[0], [1]], [[[0]], [[1]]]) == [[2], [0]], 'singleton witness')
    for z in [-3, -2, 1, 2, 5]:
        tmat = plus(scale(ident, z), n, -1)
        inverse = plus(scale(ident, F(1, z)), scale(n, F(1, z*z)))
        check(mul(tmat, inverse) == mul(inverse, tmat) == ident, 'two-sided resolvent')
        check(mul(tmat, transpose(inverse)) != ident, 'inverse orientation mutant')
        if abs(z) > 1:
            gram = plus(mul(transpose(tmat), tmat), scale(ident, (abs(z)-1)**2), -1)
            check(gram[0][0] >= 0 and gram[1][1] >= 0 and
                  gram[0][0]*gram[1][1] >= gram[0][1]**2, 'distance lower bound')
    check(mul(n, [[1], [0]]) == [[0], [0]], 'pole at zero obstructs invertibility')
    for bound in range(1, 50):
        check(0 < bound*F(1, bound+1) < 1, 'diagonal inverse obstruction')
    # Nontrivial projection onto a proper coordinate subspace, with complex scalar
    # multiplication represented by two real coordinates when needed above.
    a5 = [[0, 2, 1, 0, 1], [1, 1, 2, 0, -1], [0, 3, 1, 1, 1],
          [0, 0, 4, 1, 0], [0, 0, 0, 5, -1]]
    incl = [row[:4] for row in eye(5)]
    comp = mul(transpose(incl), mul(a5, incl))
    x = [[2, 0], [1, -1], [0, 0], [0, 0]]
    blocks = [[[0, 2], [1, 1]], [[1, -1], [4, 0]], [[3, 1], [2, 1]]]
    for deg in range(3):
        check(mul(incl, polynomial(comp, x, blocks[:deg+1])) ==
              polynomial(a5, mul(incl, x), blocks[:deg+1]), 'compression on powers')
    check(mul(incl, polynomial(comp, x, blocks+[eye(2)])) !=
          polynomial(a5, mul(incl, x), blocks+[eye(2)]), 'invariance mutant')
    for m, deg in product(range(1, 4), range(5)):
        size = m*(deg+1)
        shift = [[int(i == j + m) for j in range(size)] for i in range(size)]
        seed = [row[:m] for row in eye(size)]
        chains = [row for k in range(deg+1) for row in transpose(mul(power(shift, k), seed))]
        check(chains == eye(size), 'sharp dimension')
        if deg:
            cut = [row[:-m] for row in eye(size)]
            short = mul(transpose(cut), mul(shift, cut))
            check(mul(power(short, deg), mul(transpose(cut), seed)) == zero(size-m, m)
                  and hs(mul(power(shift, deg), seed)) == m, 'drop last power mutant')
    check(not any(sum(x*x for x in point) == 1 for point in [()]), 'empty unit sphere')
    print(f'Hilbert PASS | {cases} sphere points | {mismatches} swapped-conjugation failures | '
          '15 shift chains | pole, endpoint, normality controls | sharp ratio 2')


def diagrams(n, top):
    if not n:
        yield ()
    for a in range(min(n, top), 0, -1):
        for tail in diagrams(n-a, a):
            yield (a,) + tail


@lru_cache(None)
def dimension(shape):
    if not shape:
        return 1
    # Remove the largest label at an outer corner.
    return sum(dimension(shape[:i] + ((a-1,) if a > 1 else ()) + shape[i+1:])
               for i, a in enumerate(shape) if i+1 == len(shape) or a > shape[i+1])


def degrees():
    p = [1]
    total = 0
    failures = 0
    generating, truncated = F(1), F(1)
    for n in range(1, 20):
        shapes = list(diagrams(n, n))
        total += len(shapes)
        p.append(len(shapes))
        truncated += F(p[n], 2**n)
        generating *= F(2**n, 2**n-1)
        check(truncated <= generating, 'finite partition product')
        by_k = Counter()
        regular, zeta = 0, F(0)
        for shape in shapes:
            r = dimension(shape)
            layers = Counter(i+j+1 for i, width in enumerate(shape) for j in range(width))
            k = n - max(shape[0], len(shape))
            by_k[k] += 1
            L = max(layers)
            check(len(layers) == L, 'antidiagonal support')
            lower = 1
            for size in layers.values():
                lower *= factorial(size)
            check(r >= lower >= 2**(n-L) and 2*(n-L) >= k, 'degree estimate')
            failures += int(r < 2**(n-max(layers.values())))
            regular += r*r
            zeta += F(1, r*r)
        check(regular == factorial(n), 'regular dimension')
        check(all(count <= 2*p[k] for k, count in by_k.items()), 'row stripping')
        check(zeta <= 2*truncated <= 2*generating, 'zeta with u=2')
    check(failures, 'index versus length mutant')
    print(f'degrees PASS | {total} shapes n=1..19 | {failures} wrong-layer failures | u=2')


def compose(g, h):
    return tuple(g[j] for j in h)


def subgroup(n, start, length):
    return [tuple(range(start)) + t + tuple(range(start+length, n))
            for t in permutations(range(start, start+length))]


def standard(weights, n):
    # Matrix on the permutation space, extended by zero on constants.
    mat = zero(n, n)
    for perm, w in weights.items():
        for j, i in enumerate(perm):
            mat[i][j] += w
    return plus(mat, [[F(sum(weights.values()), n)]*n for _ in range(n)], -1)


def permutations_check():
    s3 = subgroup(3, 0, 3)
    g, s = (1, 2, 0), (1, 0, 2)
    pair = {g: F(1, 2), compose(g, s): F(1, 2)}
    a = standard(pair, 3)
    initial, final = mul(transpose(a), a), mul(a, transpose(a))
    check(hs(a) == 1 and mul(initial, initial) == initial and initial != final,
          'rank-one non-normal transform')
    # Test orthogonality in the full counting norm including the two 1D types.
    def sign(perm):
        return (-1)**sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])

    for weights in product(range(2), repeat=6):
        data = dict(zip(s3, weights))
        total = sum(weights)
        signed = sum(sign(h)*w for h, w in data.items())
        check(total**2 + signed**2 + 2*hs(standard(data, 3)) ==
              6*sum(w*w for w in weights), 'S3 counting identity')
    # Four-point character from action on the three matchings minus one.
    # The composite low projection at d=7, b=2 omits the two degree-3 types.
    n = 8
    d = n-1
    identity = eye(n)
    subgroups = [subgroup(n, start, 4) for start in (0, 4)]
    t = (4, 1, 2, 3, 0, 5, 6, 7)
    weights = {compose(t, h): w for h, w in zip(subgroups[0][::3], range(1, 9))}
    W = sum(weights.values())
    mat = standard(weights, n)
    energy, low_sum = hs(mat), 0
    left_different, projection_different = False, False
    G = factorial(n)
    index = G//24
    B = F(0)
    cap_energy = F(0)
    for start, H in zip((0, 4), subgroups):
        left = max(sum(weights.get(compose(g, h), 0) for h in H) for g in weights)
        right = max(sum(weights.get(compose(h, g), 0) for h in H) for g in weights)
        left_different |= left > right
        B = max(B, F(index*left, W))
        block = list(range(start, start+4))
        matchings = set()
        for i, j, k, l in permutations(block):
            matchings.add(frozenset((frozenset((i, j)), frozenset((k, l)))))
        check(len(matchings) == 3, 'matching count')
        V = []
        for h in H:
            fixed = sum(frozenset(frozenset(h[j] for j in pair) for pair in matching)
                        == matching for matching in matchings)
            numerator = 1 + sign(h) + 2*(fixed-1)
            check(numerator in (0, 6), 'kernel values')
            if numerator:
                V.append(h)
        check(len(V) == 4 and all(compose(x, y) in V for x in V for y in V), 'kernel subgroup')
        p = [row[:] for row in identity]
        for i, j in product(block, repeat=2):
            p[i][j] = F(1, 4)
        # Integer numerator for 4Q applied on the right, and the wrong side.
        def project(data, swap=False):
            ans = defaultdict(int)
            for g, w in data.items():
                for h in V:
                    ans[compose(h, g) if swap else compose(g, h)] += w
            return dict(ans)
        q = project(weights)
        check(project(q) == {g: 4*w for g, w in q.items()}, 'idempotence')
        fourier = standard(q, n)
        check(fourier == scale(mul(mat, p), 4), 'right projector')
        projection_different |= standard(project(weights, True), n) != fourier
        l2 = F(sum(w*w for w in q.values()), 16)
        check(l2 == F(sum(w*q[g] for g, w in weights.items()), 4), 'projection energy')
        check(l2 <= F(left*W*6, 24), 'left coset bound')
        check(d*hs(fourier) <= 16*G*l2, 'Bessel normalization')
        low_sum += F(hs(fourier), 16)
        cap_energy += F(index*left*W*6, d)
    check(energy <= low_sum <= cap_energy <= 2*B*W*W*F(6, d), 'projection cover')
    z4 = sum(F(1, dimension(shape)**2) for shape in diagrams(4, 4))
    check(energy <= 2*B*z4*d*W*W, 'final local bound u=2')
    check(left_different and projection_different, 'side mutants')
    check(1 < 2 and sum(F(1, dimension(shape)**2) for shape in diagrams(2, 2)) == 2,
          'supremum cannot use singleton alone')
    print(f'permutations PASS | 64 S3 sums | S8 HS^2={F(energy,W*W)} '
          f'projected={F(low_sum,W*W)} B={B} | both side mutants rejected')


def trace_ideals():
    # Extended nonnegative numbers represented by exact rationals and an integer sentinel.
    inf = -1

    def add(x, y):
        return inf if inf in (x, y) else x + y

    def times(x, y):
        if not x or not y:
            return 0
        return inf if inf in (x, y) else x*y

    def plus_trace(t, u):
        return tuple(add(x, y) for x, y in zip(t, u))

    def evaluate(t, a):
        r = 0
        for x, y in zip(t, a):
            r = add(r, times(x, y))
        return r

    def ideal(t, predicate):
        return frozenset(i for i, x in enumerate(t) if predicate(x))

    def weight(J):
        return tuple(0 if i in J else inf for i in range(3))

    def fin(t):
        return ideal(t, lambda x: x != inf)

    def null(t):
        return ideal(t, lambda x: x == 0)

    def permute(t, p):
        return tuple(t[i] for i in p)

    def move(J, p):
        return frozenset(i for i, old in enumerate(p) if old in J)

    ideals = [frozenset(i for i in range(3) if mask & (1 << i)) for mask in range(8)]
    traces = list(product((0, F(1, 3), 2, inf), repeat=3))
    wrong = reverse = 0
    for I, J in product(ideals, repeat=2):
        w = weight(I)
        check(fin(w) == I == null(w) and plus_trace(w, w) == w, 'ideal bijection')
        check((plus_trace(w, weight(J)) == w) == (I <= J), 'weight order')
    for t in traces:
        check((plus_trace(t, t) == t) == (weight(fin(t)) == t), 'idempotent classification')
        for vec in product((-2, 0, 1), repeat=3):
            a = tuple(x*x for x in vec)
            supp = ideal(a, bool)
            value = evaluate(t, a)
            check((value != inf) == (supp <= fin(t)), 'finite square carrier')
            check((value == 0) == (supp <= null(t)), 'zero carrier')
            check(evaluate(weight(null(t)), a) == (0 if value == 0 else inf),
                  'support weight')
            for c in (0, F(2, 3)):
                check(evaluate(t, tuple(x*c for x in a)) == times(value, c), 'extended scaling')
        for I in ideals:
            w = weight(I)
            combined = plus_trace(t, w)
            check((combined == t) == (fin(t) <= I), 'finite absorption')
            check((combined == w) == (I <= null(t)), 'zero absorption')
            wrong += int((combined == t) != (combined == w))
            reverse += int((combined == t) != (I <= fin(t)))
            for p in permutations(range(3)):
                u = permute(t, p)
                check(permute(combined, p) == plus_trace(u, weight(move(I, p))), 'additive transport')
                check(move(fin(t), p) == fin(u) and move(null(t), p) == null(u), 'ideal transport')
    check(wrong and reverse and null((0, 1, inf)) < fin((0, 1, inf)), 'two absorption mutants')
    # Fractional binomial coefficients and the finite geometric order estimate.
    coeff = [F(1)]
    for j in range(1, 25):
        coeff.append(-F(comb(2*j, j), 4**j*(2*j-1)))
        check(sum(coeff) == F(comb(2*j, j), 4**j), 'binomial telescoping')
        check(sum(coeff[i]*coeff[j-i] for i in range(j+1)) == -int(j == 1), 'binomial square')
    for numerator in range(11):
        c = F(numerator, 10)
        u = 1-c
        for m in range(1, 15):
            check((2*m+1)*u**(2*m)*c <= sum(u**j*c for j in range(2*m+1))
                  == 1-u**(2*m+1) <= 1, 'ideal approximation')
    check(3*F(1, 2)**2*2 > 1, 'removing y*y <= c must fail for c=1/2, m=1')
    check(sum(F(1, j) for j in range(1, 257)) >= 5, 'unbounded harmonic prefix control')
    # Real subfamily in a noncommutative matrix algebra. Squared operator norm of x is 25.
    x = [[3, 4], [0, 0]]
    y = [[3, 0], [4, 0]]
    check(hs(mul(x, y)) == 25*hs(y) and hs(plus(y, y)) == 4*hs(y), 'sharp trace estimates')
    check(mul(y, x) != mul(x, y) and hs(mul(y, x)) == hs(mul(x, y)), 'adjoint products')
    z0 = [[1, 0], [0, 0]]
    check(hs(mul(z0, x)) != hs(mul(x, z0)), 'noncommuting product control')
    for a, b, c, d in product(range(-2, 3), repeat=4):
        z = [[a, b], [c, d]]
        star = transpose(z)
        check(hs(z) == hs(star) and hs(mul(x, z)) <= 25*hs(z), 'trace sandwich')
        check(hs(plus(x, z)) + hs(plus(x, z, -1)) == 2*(hs(x)+hs(z)), 'additive square')
        check(hs(mul(x, z)) + (4*a-3*c)**2 + (4*b-3*d)**2 == 25*hs(z), 'square remainder')
    print(f'trace PASS | 64 traces x 8 ideals x 6 permutations | {wrong} absorption swaps '
          f'and {reverse} order reversals detected | 625 sandwiches')


def cubic():
    # Roots are represented by exponents modulo six, then evaluated in Z[z]/(z^2-z+1).
    roots = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))

    def total(seq):
        a = b = 0
        for e in seq:
            x, y = roots[e % 6]
            a += x
            b += y
        return a, b

    def ratio(x, y):
        return [(i-j) % 6 for i, j in zip(x, y)]

    def gram(h, power):
        return all(total(power*t for t in ratio(x, y)) == (6*int(i == j), 0)
                   for i, x in enumerate(h) for j, y in enumerate(h))

    def fiber(z, a):
        return total(t for t in z if 3*t % 6 == a)

    tao = [[2*int(i) for i in row] for row in
           ('000000', '001122', '010221', '012012', '022101', '021210')]
    fourier = [[j*k % 6 for j in range(6)] for k in range(6)]
    flip = [row[:] for row in tao]
    flip[0][0] = 3
    for h, flags in ((tao, (True, True)), (fourier, (True, False)), (flip, (False, True))):
        for power in (1, 2):
            check(gram(h, power) == gram(transpose(h), power) == flags[power-1],
                  'row and column Gram')
    check(fiber(ratio(fourier[3], fourier[0]), 0) == (3, 0), 'square Gram mutant')
    check(fiber(ratio(flip[0], flip[1]), 3) == (-1, 0), 'first Gram mutant')
    counts = Counter()
    for z in product(range(6), repeat=6):
        p, q = total(z)
        r, s = total(2*t for t in z)
        x, y = fiber(z, 0)
        # S2 + conjugate(S1) = 2 conjugate(A_1).
        check((r+p+q, s-q) == (2*(x+y), -2*y), 'moment interpolation')
        if (p, q, r, s) == (0, 0, 0, 0):
            check((x, y) == fiber(z, 3) == (0, 0), 'conditional cubic sum')
            counts[sum(t % 2 == 0 for t in z)] += 1
    check(counts == {0: 90, 3: 720, 6: 90}, 'fiber sizes')
    print('cubic PASS | 46656 lists | 900 with both moments zero | two Gram controls')


def main():
    sources()
    hilbert()
    degrees()
    permutations_check()
    trace_ideals()
    cubic()
    print('PASS | exact finite witnesses and controls | no infinite or Lean inference')


if __name__ == '__main__':
    main()

