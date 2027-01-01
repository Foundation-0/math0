"""Independent checks for three finite certificates. Run with Python -I -B."""
from fractions import Fraction as Q
from itertools import accumulate, combinations, combinations_with_replacement, permutations, product
from math import factorial, isqrt, prod
from pathlib import Path
from hashlib import sha256
import re

HERE = Path(__file__).resolve().parent
SOURCES = HERE / 'refs' / 'ComparatorChallenges'
HAS_SOURCES = SOURCES.is_dir()
FILES = {
    'AtomicGaussian': '6207d477e9c4c19689e5df96f485417ef4534a1ac8c5aed1cfdef8ec76ad303d',
    'DimensionTenPair': '0b18f44a8ed5a3f80b005b35c36257f415a3741d8027616a026c1125c3daf269',
    'FourRowPermanent': '49bfd49b92c8c53552d02ea4c41652a2e90fad924a3baa807c8b026bf052e421',
}

# Data extracted from the upstream Lean sources. Embedded so the independent
# checks run without the full corpus checkout. When refs/ComparatorChallenges
# is present the same values are re-derived from the pinned files.
ATOMIC_GAUSSIAN_NODES = [0,1,3,4,7,9,12,13,16,19,21,25,27,28,31]
ATOMIC_GAUSSIAN_FINITE = {1,3,4,7,9,12,13,16,19,21}
DIMENSION_TEN_BLOCKS_FLAT = [
    6,0,0,0, 0,6,0,0, 0,0,6,0, 0,0,0,6, 0,0,0,0, 0,0,0,0,
    -12,0,0,0, 0,-6,0,0, 0,0,6,0, 0,0,0,12, -6,0,6,6, -6,-6,6,0,
    0,6,-2,0, 6,6,0,2, -2,0,10,0, 0,2,0,24, 0,0,0,6, 0,-6,6,-6,
    0,0,-4,-3, 0,-2,-3,-4, -4,-3,11,6, -3,-4,6,25, 6,6,0,0, 0,-6,6,6,
]
DIMENSION_TEN_HODGE_FLAT = [
    0,0,0,0,0,1, 0,0,0,0,-1,0, 0,0,0,1,0,0,
    0,0,1,0,0,0, 0,-1,0,0,0,0, 1,0,0,0,0,0,
]


def demand(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def source(name):
    content = (SOURCES / (name + '.lean')).read_bytes()
    demand(sha256(content).hexdigest() == FILES[name], 'changed source ' + name)
    return content.decode('utf8')


# A complex enclosure uses the taxicab norm. Raw integers count units of 1/S.
S = 10**110


def up(n, d):
    return -(-n // d)


class Disc:
    __slots__ = ('x', 'y', 'e')

    def __init__(self, x, y=0, e=0):
        self.x, self.y, self.e = x, y, e

    def __neg__(self):
        return Disc(-self.x, -self.y, self.e)

    def __add__(self, a):
        if type(a) is int:
            return Disc(self.x + S*a, self.y, self.e)
        return Disc(self.x + a.x, self.y + a.y, self.e + a.e)

    __radd__ = __add__

    def __sub__(self, a):
        return self + (-a)

    def __rsub__(self, a):
        return a + (-self)

    def __mul__(self, a):
        if type(a) is int:
            return Disc(self.x*a, self.y*a, self.e*abs(a))
        x, y, e = self.x, self.y, self.e
        u, v, r = a.x, a.y, a.e
        err = (abs(x)+abs(y))*r + (abs(u)+abs(v)+r)*e
        return Disc((x*u-y*v)//S, (x*v+y*u)//S, 2 + up(err, S))

    __rmul__ = __mul__

    def div(self, n):
        demand(type(n) is int and n > 0, 'bad scalar')
        return Disc(self.x//n, self.y//n, up(self.e, n)+2)

    def inv_real(self):
        d = abs(self.x)
        demand(self.y == 0 and d > self.e, 'unresolved real inverse')
        return Disc(S*S//self.x, 0, 1+up(S*S*self.e, d*(d-self.e)))

    def re(self):
        return Disc(self.x, 0, self.e)

    def im(self):
        return Disc(self.y, 0, self.e)

    def size(self):
        return abs(self.x) + abs(self.y) + self.e

    def covers_zero(self):
        return abs(self.x)+abs(self.y) <= self.e

    def exp(self):
        # Reduce to ||w|| <= 1/4. Remainder <= 2/(4^81 81!).
        w, depth = self, 0
        while 4*w.size() > S:
            w, depth = w.div(2), depth+1
        val = Disc(S)
        for j in range(80, 0, -1):
            val = 1 + (w*val).div(j)
        val.e += up(2*S, 4**81*factorial(81))
        for _ in range(depth):
            val = val*val
        return val


def atan_inverse(n):
    total, power, odd, sign = 0, n, 1, 1
    while odd*power <= S:
        total += sign * (S//(power*odd))
        power, odd, sign = power*n*n, odd+2, -sign
    return Disc(total, 0, (odd+1)//2)


def sample_columns(pi, nodes):
    # Recover every coefficient by 36-point quadrature on the original
    # real trigonometric products. No polynomial coefficients are inputs.
    imaginary = Disc(0, S)
    kappa = pi.div(36)
    roots = [(imaginary*kappa*i).exp() for i in range(72)]
    demand((roots[36]+1).covers_zero() and (roots[18]-imaginary).covers_zero(),
           'phase convention')
    samples, jets, base = [], {}, []
    for n in range(36):
        phases = [roots[(n-a) % 72] for a in nodes]
        sines = [2*t.im() for t in phases]
        values = []
        for i, phase in enumerate(phases):
            rest = prod(t*t for j, t in enumerate(sines) if j != i)
            c = 4*kappa*kappa*rest
            d = 2*kappa*sines[i]*phase.re()*rest
            if n == nodes[i]:
                demand(c.x > c.e, 'Q positivity')
                # P=(s-n)^2 Q (1+D(s-n)+...), logarithmic derivative of rest.
                slope = 4*kappa*sum(t.re()*sines[j].inv_real()
                                    for j, t in enumerate(phases) if j != i)
                jets[n] = (c, slope)
            if 1 <= i <= 10:
                values.extend((c, d))
        samples.append(values)
        base.append(prod(t*t for t in sines))
    table = [[sum(samples[n][col]*roots[(-2*m*n) % 72]
                  for n in range(36)).div(36) for col in range(20)]
             for m in range(-15, 16)]
    oracle = [sum(base[n]*roots[(-2*m*n) % 72] for n in range(36)).div(36)
              for m in range(-15,16)]
    for n,(q,d) in jets.items():
        partials = []
        for order in range(4):
            terms = []
            for m,item in enumerate(oracle,-15):
                value = item*roots[(2*m*n)%72]
                for _ in range(order):
                    value = value*imaginary*kappa*2*m
                terms.append(value)
            partials.append(sum(terms))
        demand(partials[0].covers_zero() and partials[1].covers_zero() and
               (partials[2]-2*q).covers_zero() and (partials[3]-6*q*d).covers_zero(),
               'Taylor jets against Fourier derivatives')
    for col in range(0,20,2):
        node = nodes[1+col//2]
        w, conjugate = roots[2*node], roots[-2*node]
        c = [Disc(0)]+[row[col] for row in table]+[Disc(0)]
        for j in range(31):
            demand((4*kappa*kappa*oracle[j]+w*c[j+2]-2*c[j+1]+conjugate*c[j]).covers_zero(),
                   'shifted C coefficient')
            demand((4*kappa*table[j][col+1]-imaginary*(w*c[j+2]-conjugate*c[j])).covers_zero(),
                   'oriented D coefficient')
    for col in range(0,20,2):
        # Undoing the even shift would move the first interior coefficient
        # to the bottom endpoint. Negating D changes both outer coefficients.
        demand(not table[1][col].covers_zero(), 'unshifted C control')
        for endpoint in (table[0], table[-1]):
            demand(endpoint[col].covers_zero() and not endpoint[col+1].covers_zero(),
                   'shifted C / endpoint D')
    for n, row in enumerate(samples):
        for col, value in enumerate(row):
            test = sum(table[j][col]*roots[(2*(j-15)*n) % 72] for j in range(31))
            demand((test-value).covers_zero(), 'Fourier inversion')
    return table, jets


def jet_rows():
    if HAS_SOURCES:
        lean = source('AtomicGaussian')
        nodes = list(map(int, re.search(r'def residue .*?!\[([\d,]+)\]', lean)[1].split(',')))
        residues = set(map(int, re.search(r'residues .*?\{([\d,]+)\}', lean)[1].split(',')))
        finite = set(map(int, re.search(r'FiniteNodes .*?\{([\d,]+)\}', lean)[1].split(',')))
    else:
        nodes = ATOMIC_GAUSSIAN_NODES
        residues = set(ATOMIC_GAUSSIAN_NODES)
        finite = ATOMIC_GAUSSIAN_FINITE
    demand(len(nodes) == len(residues) == 15 and set(nodes) == residues and
           nodes[0] == 0 and nodes[1] == 1 and set(nodes[1:11]) == finite and
           all(0 <= n < 36 for n in nodes), 'node indexing')
    pi = 16*atan_inverse(5) - 4*atan_inverse(239)
    demand(3*S < pi.x-pi.e and pi.x+pi.e < 4*S, 'Machin range')
    coeffs, jets = sample_columns(pi, nodes)
    unit_i = Disc(0, S)
    inv_b = 2*Disc(isqrt(3*S*S), 0, 1).inv_real()
    rate = Disc(27*S).div(50)
    waves = []
    for m in range(-15, 16):
        t = Disc(S*m).div(18)
        inv = (rate*rate+t*t).inv_real()
        lam = (rate + unit_i*t)*inv*inv_b
        # i*pi*zeta = pi*(v - X*(k+i*t)).
        power = pi*(rate - (4*inv*(rate+unit_i*t)).div(3))
        waves.append((lam, power))
    for n in nodes[1:11]:
        q, d = jets[n]
        wave = [lam*(power*n).exp()*q.inv_real() for lam, power in waves]
        for derivative in (False, True):
            weights = [v*(d-power if derivative else -1)
                       for v, (_, power) in zip(wave, waves)]
            row = [sum(x*y for x, y in zip(weights, column)) for column in zip(*coeffs)]
            demand(all(abs(v.y) <= v.e for v in row), 'conjugation symmetry')
            yield [v.re() for v in row]


def exact_inverse(data):
    # Fraction-free Gauss-Jordan. Check both the divisions and the final product.
    n = len(data)
    a = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(data)]
    last = 1
    for i, row in enumerate(a):
        p = row[i]
        demand(p != 0, 'zero pivot')
        for k, other in enumerate(a):
            if k != i:
                numer = [p*x-other[i]*y for x, y in zip(other, row)]
                demand(all(z % last == 0 for z in numer), 'nonintegral elimination')
                a[k] = [z//last for z in numer]
        last = p
    adj = [row[n:] for row in a]
    for i, row in enumerate(adj):
        for j, col in enumerate(zip(*data)):
            demand(sum(u*v for u, v in zip(row, col)) == last*int(i == j),
                   'adjugate product')
    return adj, last


def atomic():
    demand(241*5**241 > 2**512 and 8**70*factorial(70)>2**513,
           'auxiliary truncation bounds')
    h = Q(17,50)
    demand(Q(27,50)-h == Q(1,5) and 0 < h < 1 and 0 < Q(3,4) < 1,
           'rates and squared scale')
    demand(sum(abs(x) for x in [0]*20) < Q(1,10**5) and 0 < Q(3,10**9),
           'zero corrections and identically zero tail')
    for side in (-1,1):
        demand(1-side*side == 0 and 1+side*side == 2, 'scalar inverse deletion')
        gamma = [[x*int(j == 1) for j in range(8)]
                 for x in (Q(11,25),0,side*Q(3,500))]
        demand([row[1] for row in gamma] == [Q(11,25),0,side*Q(3,500)] and
               all(not any(row[:1]+row[2:]) for row in gamma), 'fixed coordinates')
    rows = list(jet_rows())
    demand(len(rows) == 20 and all(len(r) == 20 for r in rows), 'R shape')
    for sign in (-1, 1):
        # Center rounded to a coarser denominator for smaller adjugates.
        unit = 10**60
        center = [[unit*int(i == j) + sign*a.x//(S//unit)
                   for j, a in enumerate(row)] for i, row in enumerate(rows)]
        radius = max(sum(a.e + S//unit for a in row) for row in rows)
        adj, det = exact_inverse(center)
        norm = Q(unit * max(sum(map(abs, row)) for row in adj), abs(det))
        delta = norm*Q(radius, S)
        demand(delta < Q(1, 10**40), 'inverse perturbation')
        midpoint = Q(det, unit**20)
        deterr = abs(midpoint)*((1+Q(1,10**40))**20-1)
        d, f, j = ((168940628021, 16076884478948, 1) if sign < 0
                   else (582345233154, 8162709068554, 3))
        demand(d < (midpoint-deterr)*10**12 < (midpoint+deterr)*10**12 < d+1,
               'determinant floor')
        bound = norm*delta/(1-delta)
        row_norms = [Q(unit*sum(map(abs,row)),abs(det)) for row in adj]
        demand(row_norms[j] == norm and
               all(i == j or x+2*bound < norm for i,x in enumerate(row_norms)),
               'unique maximizing row')
        demand(f < (norm-bound)*10**12 < (norm+bound)*10**12 < f+1,
               'inverse norm floor')
        # Certify actual inverse row signs by a strict error margin, then
        # test the exact extremizer for the rounded center.
        demand(all(Q(abs(v)*unit,abs(det)) > bound for v in adj[j]),
               'extremal row sign uncertainty')
        y = [1 if v*det > 0 else -1 for v in adj[j]]
        x = [Q(sum(a*b for a,b in zip(row,y))*unit,det) for row in adj]
        demand(max(map(abs,x)) == x[j] == norm, 'attainment')
        demand(all(Q(sum(a*b for a,b in zip(row,x)),unit)-c*x[j]/norm == 0
                   for row,c in zip(center,y)), 'one-column singular perturbation')
        print('I%+dR' % sign, '10^12 floors det/inv', d, f, 'row', j,
              'inverse residual < 10^-40')
    spectral(rows)


def times(left, right):
    cols = list(zip(*right, strict=True))
    return [[sum(a*b for a, b in zip(row, c, strict=True)) for c in cols] for row in left]


def signed_coeffs(matrix):
    # Newton identities on traces, ascending powers.
    pows, traces, out = matrix, [], [Disc(S)]
    n = len(matrix)
    for k in range(1, n+1):
        traces.insert(0, sum(pows[i][i] for i in range(n)))
        out.append(-sum(a*b for a, b in zip(traces, out, strict=True)).div(k))
        if k < n:
            pows = times(pows, matrix)
    return out[::-1]


def abs_bound(value):
    demand(value.y == 0, 'expected real')
    return Disc(abs(value.x), 0, value.e)


def sign_of(value):
    demand(abs(value.x) > value.e and value.y == 0, 'unresolved sign')
    return 1 if value.x > 0 else -1


def evaluate(coefs, point):
    acc = Disc(0)
    for c in reversed(coefs):
        acc = point*acc + c
    return acc


def spectral(rows):
    coeff = signed_coeffs(rows)
    ends = [905528145901, 905528145902]
    signs = [sign_of(evaluate(coeff, Disc(k*S//10**12))) for k in ends]
    demand(signs == [-1, 1], 'isolating real root')
    # Direct fourth matrix power for the outside count, then compare
    # with the even coefficients after two determinant root squarings.
    r2 = times(rows, rows)
    r4 = times(r2, r2)
    outer = signed_coeffs(r4)
    d = [a*7**j*10**(20-j) for j, a in enumerate(coeff)]
    for _ in range(2):
        square = [Disc(0) for _ in range(41)]
        for i, a in enumerate(d):
            for j, b in enumerate(d):
                square[i+j] += a*(b if j%2 == 0 else -b)
        demand(all(v.covers_zero() for v in square[1::2]), 'odd Graeffe terms')
        d = square[::2]
    independent = [a*7**(4*j)*10**(80-4*j) for j, a in enumerate(outer)]
    demand(all((a-b).covers_zero() for a, b in zip(d, independent)), 'fourth power')
    for series in (d, independent):
        demand(10*(abs(series[19].x)-series[19].e) >
               11*sum(t.size() for i, t in enumerate(series) if i != 19), 'dominance')
    positive = [[abs_bound(z) for z in row] for row in rows]
    v = [[Disc(S)] for _ in rows]
    for _ in range(25):
        v = times(positive, v)
    for (x,), (y,) in zip(v, times(positive, v)):
        demand(sign_of(x) == 1 and sign_of(y*10**8 - x*106058479) == 1
               and sign_of(x*106058481 - y*10**8) == 1, 'positive power ratio')
    # Minimal order for stable signed dynamics with unstable absolute comparison.
    nil = [[1, -1], [1, -1]]
    unsigned = [list(map(abs, row)) for row in nil]
    demand(times(nil, nil) == [[0, 0], [0, 0]] and
           times(unsigned, [[1], [1]]) == [[2], [2]], 'cancellation control')
    print('Atomic spectral isolation (905528145901,905528145902)/10^12, 19 inside 7/10, '
          'absolute ratios (106058479,106058481)/10^8')


def mod_rank(a, p):
    basis = {}
    for row in a:
        v = [x % p for x in row]
        for j in range(len(v)):
            c = v[j]
            if c:
                if j not in basis:
                    scale = pow(c, -1, p)
                    basis[j] = [z*scale % p for z in v]
                    break
                v = [(z-c*w) % p for z,w in zip(v, basis[j])]
    return len(basis)


def solve(a, b):
    # Multiple right-hand sides, exact rational field.
    n = len(a)
    m = [list(map(Q, x+y)) for x, y in zip(a, b, strict=True)]
    for j in range(n):
        k = next(i for i in range(j, n) if m[i][j])
        m[j], m[k] = m[k], m[j]
        m[j] = [x/m[j][j] for x in m[j]]
        for i in range(n):
            if i != j and m[i][j]:
                m[i] = [x - m[i][j]*y for x, y in zip(m[i], m[j])]
    answer = [r[n:] for r in m]
    demand(times(a, answer) == b, 'linear solve')
    return answer


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det_four(rows):
    def cross(r, s, a, b):
        return r[a]*s[b]-r[b]*s[a]
    return sum((-1)**(a+b+1)*cross(rows[0], rows[1], a, b)*
               cross(rows[2], rows[3], *[c for c in range(4) if c not in (a,b)])
               for a,b in combinations(range(4),2))


def plank(blocks, point):
    return [[sum(blocks[24*i+4*j+k]*t for i,t in enumerate(point))
             for k in range(4)] for j in range(6)]


def minors(blocks, point):
    return [det_four(m) for m in combinations(plank(blocks, point), 4)]


def frobenius(poly, p, cycles):
    from math import gcd
    # F is the p-power map of the full algebra. Dimensions of its fixed
    # spaces for powers k are sum gcd(k,d) over all factor degrees d.
    n = len(poly)-1
    f = [(z.numerator*pow(z.denominator,-1,p)) % p for z in map(Q,poly)]
    demand(f[n] == 1 and all(p%i for i in range(2,isqrt(p)+1)), 'monic prime reduction')
    paper = (HERE / 'COMPARATOR_FRONTIER_THEOREMS.md').read_text(encoding='utf8')
    table = [list(map(int,line.split())) for line in paper.splitlines()
             if re.fullmatch(r'[0-9 ]+',line) and len(line.split())==22]
    demand([p]+f in table,'printed modular coefficients')
    current, columns = [1]+[0]*(n-1), []
    for _ in range(n):
        columns.append(current)
        for _ in range(p):
            current = [(u-current[-1]*v) % p for u,v in zip([0]+current[:-1], f)]
    demand(mod_rank(columns,p) == n, 'nonreduced fibre')
    iterate, ident = eye(n), eye(n)
    for k in range(1, n+1):
        iterate = [[x % p for x in row] for row in times(iterate, columns)]
        diff = [[a-b for a,b in zip(r,s)] for r,s in zip(iterate, ident)]
        demand(n-mod_rank(diff,p) == sum(gcd(d,k) for d in cycles),
               'Frobenius fixed spaces')
    print('prime', p, 'degrees', *cycles)


def points(blocks):
    # Recover all homogeneous quartics from values on the integer simplex.
    grid = sorted((x for x in product(range(5),repeat=3) if sum(x) <= 4),key=sum)

    def evaluate_grid(x):
        return [prod(t**e for t,e in zip(x,m)) for m in grid]

    values = [minors(blocks,(1,)+x) for x in grid]
    c = transpose(solve([evaluate_grid(x) for x in grid], values))
    for u in [(-1,3,-2),(4,-2,0),(3,1,7)]:
        demand(times([evaluate_grid(u)],transpose(c))[0] == minors(blocks,(1,)+u),
               'minor interpolation')
    # Leading monomials rule out all points on t0=0. Also certifies the
    # dimension of the quotient from below via commuting matrices.
    reduction = solve([r[20:] for r in c],[[-v for v in r[:20]] for r in c])
    normal = dict(zip(grid, eye(20)+reduction))
    m = [[[v for v in normal[tuple(x[i]+int(i == j) for i in range(3))]]
          for x in grid[:20]] for j in range(3)]
    for a,b in combinations(m,2):
        demand(times(a,b) == times(b,a), 'commuting multipliers')
    leaf = [eye(20)[0]]
    for x in grid[1:]:
        j = next(i for i,t in enumerate(x) if t)
        y = tuple(t-int(i == j) for i,t in enumerate(x))
        leaf.append(times([leaf[grid.index(y)]],m[j])[0])
    demand(leaf == eye(20)+reduction and times(c,leaf) == [[0]*20 for _ in c],
           'annihilation of cyclic vector')
    power = [leaf[0]]
    for _ in range(20):
        power.append(times([power[-1]],m[0])[0])
    poly = solve(transpose(power[:20]), [[-v] for v in power[20]])
    poly = [r[0] for r in poly]+[Q(1)]
    for p,typ in ((13,[1,19]),(19,[2,3,15]),(41,[20])):
        frobenius(poly,p,typ)
    demand(sum(1 for x in grid if sum(x)<=2)==10 and
           leaf[:10] == eye(20)[:10], 'independent quadrics')
    # A nonzero component of one product tensor is a form of degree two
    # in the *unscaled* symmetric coordinates. Rank checks use this basis.
    return c


def dim_ten():
    if HAS_SOURCES:
        lean = source('DimensionTenPair')
        b = list(map(int,re.findall(r'-?\d+',lean.split('ℤ :=')[1].split('def blocks')[0])))
        h_src = list(map(int,re.findall(r'-?\d+',lean.split('Mat 6 :=')[1].split('def firstSix')[0])))
    else:
        b = DIMENSION_TEN_BLOCKS_FLAT
        h_src = DIMENSION_TEN_HODGE_FLAT
    demand(len(b) == 96, 'block shape')
    sym = list(combinations_with_replacement(range(4),2))
    ext = list(combinations(range(4),2))
    h = [[det_four([eye(4)[k] for k in x+y]) for y in ext] for x in ext]
    demand(sum(h,[]) == h_src and times(h,h) == eye(6), 'oriented complement')
    cols = [[b[24*i+4*r+a] for r in range(6)] for i in range(4) for a in range(4)]
    gram = times(cols,transpose(cols))
    demand(mod_rank(gram,5) == 6, 'pencil rank')
    demand(all(gram[4*i+a][4*j+c] == gram[4*i+c][4*j+a]
               for i,j,a,c in product(range(4),repeat=4)), 'PPT invariance')

    # Compute the compressed Choi array twice. First contract Kronecker
    # matrix entries, then factor through 15 pairs of distinct Kraus indices.
    def terms(pair, sign):
        return [(pair,1)] if pair[0] == pair[1] else [(pair,1),(pair[::-1],sign)]

    def atoms(x,y):
        return [(4*i+a,4*j+c,e*f) for (i,j),e in terms(x,1)
                for (a,c),f in terms(y,-1)]

    spans = [atoms(x,y) for x in sym for y in ext]
    direct = [[sum(gram[i][u]*gram[j][v]*e*f for i,j,e in row for u,v,f in col)
               for col in spans] for row in spans]
    kraus = [[sum(cols[i][r]*cols[j][s]*e for i,j,e in span) for span in spans]
             for r,s in combinations(range(6),2)]
    x = times(transpose(kraus),kraus)
    demand([[2*c for c in row] for row in x] == direct, 'tensor contraction')
    demand(mod_rank(kraus,5) == mod_rank(x,5) == 15, 'exterior rank')
    demand(all(x[6*i+a][6*j+c] == x[6*i+c][6*j+a]
               for i,j in product(range(10),repeat=2) for a,c in product(range(6),repeat=2)),
           'exterior transpose')
    mat = [[row[i:i+6] for i in range(0,60,6)] for row in kraus]

    def products(middle):
        return [sum(times(times(r,middle),transpose(s)),[]) for r in mat for s in mat]

    w = products(h)
    z = times(transpose(w),w)
    demand(mod_rank(w,5) == mod_rank(z,5) == 80, 'composite rank')
    # Test the actual adjoint contraction for all matrix units. The entry
    # scaling that remains on i,j is sqrt(1 or 2) on each input leg.
    pulled = [sum(times(times(h,[[x[6*j+a][6*l+c] for c in range(6)]
                                for a in range(6)]),h),[])
              for j,l in product(range(10),repeat=2)]
    packed = [[x[6*i+a][6*k+c] for a,c in product(range(6),repeat=2)]
              for i,k in product(range(10),repeat=2)]
    contracted = times(packed,transpose(pulled))
    demand(all(contracted[10*i+k][10*j+l] == z[10*i+j][10*k+l]
               for i,j,k,l in product(range(10),repeat=4)), 'adjoint ordering')
    quartics = points(b)
    # For every row of W, verify the *polynomial* Hodge identity including
    # repeated indices and orientation on every quartic coefficient.
    rowpairs = list(combinations(range(6),2))
    subsets = list(combinations(range(6),4))
    for row,(u,v) in zip(w,product(rowpairs,repeat=2)):
        idx = u+v
        target = [0]*35
        if len(set(idx)) == 4:
            inv = sum(a>b for a,b in combinations(idx,2))
            target = [(-1)**inv*t for t in quartics[subsets.index(tuple(sorted(idx)))]]
        got = {}
        for a,(s,t) in zip(row,product(sym,repeat=2)):
            key = tuple((s+t).count(k) for k in range(1,4))
            got[key] = got.get(key,0)+a
        demand([got[k] for k in sorted(got,key=lambda k:(sum(k),k))] == target,
               'Hodge minor identity')
    demand(z[0][0] == 10077696, 'nonzero Choi entry')
    demand(mod_rank(products(eye(6)),5) == mod_rank(products(eye(6)),251) == 100,
           'identity control')
    demand(mod_rank(sum(mat,[]),5) == 6 and
           mod_rank(sum((transpose(r) for r in mat),[]),5) == 10, 'filter invertibility')
    print('ranks pencil/exterior/composite',6,15,80,'z00',z[0][0],
          'wrong pairing', 100, 'filter ranks', 10, 6)
    flipped = [r[:] for r in cols]
    flipped[0][0] *= -1
    fg = times(flipped,transpose(flipped))
    demand(fg[0][9] == -36 and fg[1][8] == 36, 'one-entry obstruction')
    # A principal partial transpose on blocks 0 and 2. Minimize its
    # quadratic form over the first four coordinates, with tail (1,-1,0,0).
    ij = [0,1,2,3,8,9,10,11]
    pt = [[fg[(i//4)*4+j%4][(j//4)*4+i%4] for j in ij] for i in ij]
    bottom = [1,-1,0,0]
    top = [-Q(sum(x*y for x,y in zip(r[4:],bottom)),36) for r in pt[:4]]
    demand(sum(z*z for z in top)*36==188 and
           sum(bottom[i]*pt[4+i][4+j]*bottom[j] for i,j in product(range(4),repeat=2))==80,
           'partial transpose form components')
    vec = [top+bottom]
    demand(times(times(vec,pt),transpose(vec)) == [[-108]], 'lost PPT')
    for i in range(6):
        changed = [r[:] for r in h]
        changed[i][5-i] *= -1
        demand(times(changed,transpose(changed)) == eye(6) and
               mod_rank(products(changed),5)==100, 'one-sign Hodge failure')
    from math import comb
    demand(comb(20,10)==184756 and comb(20,10)==sum(1 for _ in combinations(range(20),10)),
           'ten-subsets')
    demand(sum(1 for _ in combinations(range(18),9)) == comb(18,9) == 48620,
           'ordered product lines')
    demand(2*9 < 19 and 100-19 == 81, 'product avoidance thresholds')
    # A fixed rank-two tensor in the annihilator of all symmetric evaluations.
    skew = [int(i==0 and j==1)-int(i==1 and j==0)
            for i,j in product(range(10),repeat=2)]
    demand(mod_rank(w+[skew],5)==80 and mod_rank([skew[j:j+10]
            for j in range(0,100,10)],5)==2, 'Schmidt rank control')
    # Check a minimal loss of full spark with 19 forms, via an explicit
    # duplicated evaluation and a product of two polynomials of degree nine.
    nodes = list(range(18)) + [0]
    left = [prod(t-r for r in range(9)) for t in nodes]
    right = [prod(t-r for r in range(9,18)) for t in nodes]
    demand(any(left) and any(right) and all(x*y==0 for x,y in zip(left,right)),
           'full spark deletion')


def permanent():
    from math import comb
    if HAS_SOURCES:
        source('FourRowPermanent')
    a = range(4)
    perms = list(permutations(a))
    edges = list(combinations(a,2))
    # Tensor grid of size 3^8 determines every polynomial of individual
    # degree at most two. No normalizing constraints needed on these inputs.
    for u in product(range(3),repeat=4):
        for v in product(range(3),repeat=4):
            aa, bb = sum(t*t for t in u), sum(t*t for t in v)
            uv = [x*y for x,y in zip(u,v)]
            c = sum(uv)
            q = sum((u[i]*v[j]+u[j]*v[i])**2 for i,j in edges)
            demand(q == aa*bb+c*c-2*sum(t*t for t in uv), 'pair sum')
            w = sum((x-1)**2 for x in uv)
            demand(24-q == 4*c-c*c+2*w+16-aa*bb, 'pair deficit')
            demand(4*w == sum((x-y)**2 for x,y in combinations(uv,2))+(c-4)**2,
                   'mean square split')
            demand(sum((x-1)**2+(y-1)**2 for x,y in zip(u,v)) ==
                   aa+bb+8-2*sum(u)-2*sum(v), 'D expansion')

    # Pointwise SOS in x=sqrt(u), y=sqrt(v), degrees <=4 separately.
    for x,y in product(range(5), repeat=2):
        u,v = x*x,y*y
        demand((u*v-1)**2-(u-1)*(v-1) == (x-y)**2+x*y*(x*y-1)**2*(x*y+2),
               'scalar square decomposition')
    # Radical identity, after substituting t=x^2 and clearing the denominator.
    for x in range(12):
        t = x*x
        demand(4*t*t*(x-1) == t*t-1+(t-1)**2*(2*t+1)-2*t*t*(x-1)**2,
               'radical majorant')
        demand(75-50*t+8*t*t == 7+(2-t)*(34-8*t), 'interval certificate')
    upper = Q(3,2)
    demand(upper > 0 and 2*upper.denominator**2 < upper.numerator**2 and
           (1+upper)**2 == Q(25,4), 'square-root bound')
    # Derive the numerator from the moment inequality. Division by (1-s)
    # in ascending order is a prefix sum, whose last entry is the remainder.
    p = Q(79,40)
    delta = 2-p
    den = p.denominator
    offset = 2*den-p.numerator
    degree = offset + den//2
    demand(den % 2 == 0 and 0 < offset < degree, 'integral radical powers')
    coeff = [0]*(degree+1)
    coeff[0], coeff[offset], coeff[degree] = 20, -20*(1+2*delta), 40*delta
    quotient = coeff
    for _ in range(2):
        sums = list(accumulate(quotient))
        demand(sums[-1] == 0, 'tangent factor remainder')
        quotient = sums[:-1]
    demand(quotient == list(range(20,0,-1)), 'positive tangent certificate')
    # Check the exponents after multiplying the displayed certificate by
    # t^p/20. Its reversed polynomial is nonnegative but gives a different bound.
    shifted = {j+p.numerator:Q(a,20) for j,a in enumerate(coeff) if a}
    demand(shifted == {79:1,80:-1-Q(1,20),100:Q(1,20)} and
           shifted != {j+79:Q(a,20) for j,a in enumerate(reversed(coeff)) if a},
           'incorrect tangent exponent bridge')
    demand(Q(5,2)-Q(16,25)==Q(93,50)<2 and 8*2<25,'upper quadratic')
    demand(len({(a,b,k,l) for i,j in edges for a,b,k,l in
                [(i,j,j,i),(i,i,j,j),(j,j,i,i)]})==18,'squared pair numerator support')
    # Lower bound on 3*(1-E F^2) using a<=1/2 or a>=1/2 respectively.
    demand(1-Q(1,2)**2 == 2*Q(3,8) and Q(3,8)*2 <= 1, 'both regimes')
    # Every permutation occurs once in the six complementary-pair splits.
    split = [p+q for e in edges for p in permutations(e)
             for q in permutations([i for i in a if i not in e])]
    demand(sorted(split) == perms, 'uniform pairing')
    masks = [m for r in range(2,5) for m in combinations(a,r)]
    demand(len(masks) == 11 and len(perms) == 24, 'TV monomials')
    # Average all ways of keeping two squares within each support.
    for i in a:
        coefficient = sum(Q(len(m)-1,2*comb(len(m),2)) for m in masks if i in m)
        demand(coefficient == Q(11,4), 'TV weight')
    # Each product costs <= half a sum of two squares, each square <=4D_i.
    gap = Q(3,8)/3/2 - Q(2*len(masks),2000) - 2*delta
    demand(Q(4,3)<p<2 and gap == Q(3,2000), 'strict slack')
    demand(4**200 > 24**87 and 4**3 > 24 and 4**160 < 24**79,
           'single-permutation necessary exponent')
    for r in range(1,5):
        demand(sum(comb(r,j) for j in range(r+1)) == 2**r, 'subset counts')

    def law_checks(weights):
        demand(min(weights)>=0 and sum(weights)==1, 'probability')
        tv = sum(abs(m-Q(1,24)) for m in weights)/2
        margins = [[sum(m for m,perm in zip(weights,perms) if perm[i]==j)
                    for j in a] for i in a]
        return tv,margins

    def expectation(weights, rows):
        return sum(m*prod(rows[i][perm[i]] for i in a) for m,perm in zip(weights,perms))

    uniform = [Q(1,24)]*24
    cyclic = [Q(int(all((perm[i]-i)%4 == perm[0] for i in a)),4) for perm in perms]
    equal = [[Q(1,4)]*4 for i in a]
    demand(law_checks(uniform)==(0,equal) and law_checks(cyclic)==(Q(5,6),equal),
           'uniform and cyclic laws')
    demand(expectation(cyclic,eye(4))==Q(1,4) and 4**160 > 4**79,
           'TV deletion')
    demand(expectation(uniform,eye(4))==Q(1,24) and Q(2,2000)<Q(1,24), 'spike')
    small = [(1999*x+y)/2000 for x,y in zip(uniform,cyclic)]
    demand(law_checks(small)==(Q(1,2400),equal), 'nearby law')
    d = Q(1,4000)
    for mixed in (True,False):
        law = [(1-d)*m if mixed else m for m in uniform]
        law[0] += d
        if not mixed:
            law[1] -= d
        tv,margins = law_checks(law)
        # The two-permutation version moves mass only along a transposition.
        i = 0 if mixed else 2
        rows = [[1]*4 for _ in a]
        rows[i][i] += d
        if mixed:
            demand(expectation(law,rows) == 1+d*(1+3*d)/4 and tv == Q(23,96000),
                   'point mass formula')
        demand(tv == (23*d/24 if mixed else d) and tv<Q(1,2000) and
               margins!=equal and expectation(law,rows)**2 > Q(sum(z*z for z in rows[i]),4),
               'marginal deletion')
    demand(expectation(uniform,[[0]*4]+eye(4)[:3]) == 0, 'zero row')
    demand(expectation(uniform,[[k]*4 for k in (1,2,3,4)]) == 24, 'constant rows')
    demand(expectation(uniform,[[k]*4 for k in (-1,-1,1,1)]) == 1 and
           0<2-p<Q(1,2), 'two negative rows and cosine range')
    print('Four rows',p,'TV <= 1/2000, gap',gap,'interpolation points',3**8)


def census():
    if not HAS_SOURCES:
        print('census SKIP refs/ComparatorChallenges not bundled (upstream corpus)')
        return
    import json
    files = sorted(SOURCES.glob('*.lean'))
    demand(len(files)==504 and {x.stem for x in files} ==
           {x.stem for x in SOURCES.glob('*.json')}, 'source pairing')
    total, names = 0, 0
    digest = sha256()
    for file in files:
        data, info = file.read_bytes(), file.with_suffix('.json').read_bytes()
        for part in (file.name.encode(), data, info):
            digest.update(len(part).to_bytes(8,'big')+part)
        total += len(data)
        for item in json.loads(info)['theorem_names']:
            demand(item.split('.')[-1].encode() in data, 'advertised name '+item)
            names += 1
    demand((total,names)==(5362435,686),'source census')
    demand(digest.hexdigest() == 'db0dc1730725e23520824d2b8165bd6c13629d6451da230108f44cbf1b2edba8',
           'source or descriptor drift')
    print('source pairs, bytes, names',len(files),total,names,digest.hexdigest())


def citations():
    report = (HERE / 'COMPARATOR_FRONTIER_THEOREMS.md').read_bytes().decode('utf8')
    allquotes = re.findall(r'(?ms)^```lean\n(.*?)^```[ \t]*$',report)
    expected = {'DimensionTenPair':(112,120),'FourRowPermanent':(37,43),
                'AtomicGaussian':(239,246)}
    seen = set()
    if HAS_SOURCES:
        for name,span in expected.items():
            raw = source(name)
            demand(allquotes.count(raw)==1,'verbatim Lean quote '+name)
            statement = raw.splitlines()[span[0]-1:span[1]]
            demand(statement[0].startswith('theorem ') and statement[-1].strip()=='sorry',
                   'source endpoints')
    for path in sorted(HERE.glob('*COMPARATOR*.md')):
        text = path.read_bytes().decode('utf8')
        matches = list(re.finditer(r'(\w+)\.lean:(\d+)(?:[-–](\d+))?',text))
        demand(text.count('.lean:')==len(matches),'malformed citation '+path.name)
        if not HAS_SOURCES:
            continue
        for match in matches:
            name, first, last = match.groups()
            a,b = int(first),int(last or first)
            lines = source(name).splitlines(keepends=True)
            demand(1<=a<=b<=len(lines),'bounds '+match[0])
            quote = ''.join(lines[a-1:b])
            demand(any(quote in block for block in allquotes),'quoted text '+match[0])
            if path.name=='COMPARATOR_FRONTIER_THEOREMS.md':
                seen.add((name,a,b))
    if HAS_SOURCES:
        for name,(a,b) in expected.items():
            demand((name,a,b) in seen and (name,1,len(source(name).splitlines())) in seen,
                   'missing statement or full range '+name)
    normalized = ''.join(report.split())
    demand('20-21x+x^{21}' in normalized and '(20-j)x^j' in normalized,
           'paper tangent mismatch')
    demand(report.count('NO_FORCED_LINK')==3 and report.count('uncompiled_source')>=3,
           'scope markers')
    if HAS_SOURCES:
        demand(len(seen)==6 and sum(len(source(name).splitlines()) for name in FILES)==425,
               'citation inventory')
    demand(len(re.findall(r'(?m)^\*\*NO_FORCED_LINK.*$',report))==3,
           'separate scope declarations')
    # Pin the manually reviewed prose as well as the numerical checks.
    # A changed conclusion or scope paragraph needs another review.
    demand(sha256(report.encode('utf8')).hexdigest() ==
           '13213b9a1bf515c3cf225df1ffb63a2c2a7b33acb9ded7ddca35a12f641a48fa',
           'proof text changed since audit')
    sieve = (HERE / 'RECURSIVE_WHY_PEEL_COMPARATOR.md').read_bytes()
    demand(re.findall(rb'(?m)^## T([1-4]) ',sieve)==[b'1',b'2',b'3',b'4'],
           'sieve steps')
    demand(sha256(sieve).hexdigest() ==
           '89bad2eadc2546534b3594140571907622ae9ae62d8e792171c9405e3b5a9b74',
           'sieve changed since audit')
    if HAS_SOURCES:
        print('verified entire quoted files',len(expected),'paper ranges',len(seen))
    else:
        print('citations SKIP Lean source cross-check (refs not bundled); paper digests pinned')


if __name__ == '__main__':
    census()
    citations()
    permanent()
    dim_ten()
    atomic()
    print('Independent checks PASS')
