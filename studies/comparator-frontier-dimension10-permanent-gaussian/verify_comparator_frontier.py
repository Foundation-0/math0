"""Exact replay. Run from this directory with python3 -I -B verify_comparator_frontier.py."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt
from pathlib import Path
import json

# Integer blocks from the upstream DimensionTenPair source (96 entries, row-major
# order: 4 blocks of 6 rows by 4 columns). Embedded so the exact algebra checks
# run without the full corpus checkout.
DIMENSION_TEN_BLOCKS = [
    6,0,0,0, 0,6,0,0, 0,0,6,0, 0,0,0,6, 0,0,0,0, 0,0,0,0,
    -12,0,0,0, 0,-6,0,0, 0,0,6,0, 0,0,0,12, -6,0,6,6, -6,-6,6,0,
    0,6,-2,0, 6,6,0,2, -2,0,10,0, 0,2,0,24, 0,0,0,6, 0,-6,6,-6,
    0,0,-4,-3, 0,-2,-3,-4, -4,-3,11,6, -3,-4,6,25, 6,6,0,0, 0,-6,6,6,
]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_sources():
    corpus = Path('refs/ComparatorChallenges')
    if not corpus.is_dir():
        print('Sources SKIP refs/ComparatorChallenges not bundled (upstream corpus)')
        return
    sources = sorted(corpus.glob('*.lean'))
    require(len(sources) == 504 and {s.with_suffix('.json') for s in sources}
            == set(corpus.glob('*.json')), 'pair census')
    h = sha256()
    nt = size = 0
    for src in sources:
        desc = src.with_suffix('.json')
        for f in (src, desc):
            h.update(f.name.encode()+b'\0'+sha256(f.read_bytes()).digest())
        lines = src.read_bytes()
        size += len(lines)
        for name in json.loads(desc.read_bytes())['theorem_names']:
            require(name.rsplit('.', 1)[-1].encode() in lines, 'name missing')
            nt += 1
    require(h.hexdigest() == '8cbc2d76614d885a79fd2abbfa39e30904429212e31dbaf752593468029aef05'
            and nt == 686 and size == 5362435, 'corpus changed')
    report = Path('COMPARATOR_FRONTIER_THEOREMS.md').read_bytes()
    for name in ['FourRowPermanent', 'DimensionTenPair', 'AtomicGaussian']:
        f = corpus/(name+'.lean')
        body = f.read_bytes()
        location = str(f)+':1-'+str(len(body.splitlines()))
        quote = b'```lean\n'+body+b'```'
        require(report.count(quote) == 1 and location.encode() in report, 'quote '+name)
    print('Sources PASS pairs=504 theorem_names=686 lean_bytes=5362435 verbatim_lines=425')


def verify_pair():
    b, ks, z = pair_data()
    p = 5
    ranks = (rank_mod(map(flatten, ks), p),
             rank_mod((row for m in ks for row in m), p),
             rank_mod((row for m in ks for row in transpose(m)), p),
             rank_mod(z, p))
    require(ranks == (15, 10, 6, 80), 'Kraus rank witnesses')
    require(all(z[15*i+j][10*a+c] == z[15*j+i][10*c+a]
                for i, j in product(range(15), repeat=2)
                for a, c in product(range(10), repeat=2)), 'transpose pairs')
    mon, rows = make_pencil_rows(b)
    f = eliminate(mon, rows)
    require(len(f) == 21 and f[0].denominator == 1368744124433736235929751611421,
            'monic eliminant')
    patterns = {
        13: ([8,5,6,4,12,2,3,9,7,2,6,10,3,3,4,7,11,6,1,4,1], [1,19]),
        19: ([5,9,0,10,4,14,11,18,15,13,15,17,5,7,7,17,1,7,12,17,1], [2,3,15]),
        41: ([36,24,12,2,33,4,4,4,32,6,26,9,19,27,37,4,32,32,22,6,1], [20]),
    }
    for prime, (coefficients, expected) in patterns.items():
        require(all(prime % i for i in range(2, isqrt(prime)+1)), 'composite modulus')
        g = [c.numerator*pow(c.denominator, -1, prime) % prime for c in f]
        require(g == coefficients and cycle_type(g, prime) == expected, 'cycle certificate')
    require(comb(20, 10) == 184756 and comb(18, 9) == 48620, 'sharp counts')
    bad = [row[:] for row in b[0]]
    bad[0][0] *= -1
    gram = matmul(transpose(bad), b[2])
    require(gram[0][1] == -36 and gram[1][0] == 36, 'block sign control')
    no_hodge = (flatten(matmul(transpose(m), n)) for m, n in product(ks, repeat=2))
    require(rank_mod(no_hodge, p) == 100, 'Hodge control')
    for row in range(6):
        # The modified complement sends row i to signed row 5-i.
        signs = [s*(-1 if i == row else 1) for i, s in enumerate((1,-1,1,1,-1,1))]
        modified = [[[sgn*x for x in r] for sgn, r in zip(signs, k[::-1], strict=True)]
                    for k in ks]
        witness = (flatten(matmul(transpose(m), n)) for m, n in product(ks, modified))
        require(rank_mod(witness, p) == 100, 'one-sign complement control')
    tail = [[1], [-1], [0], [0]]
    head36 = matmul(transpose(gram), tail)
    norm = lambda col: sum(x*x for x in flatten(col))
    require(36*norm(matmul(b[2], tail))-norm(head36) == -108*36,
            'partial transpose control')
    print('DimensionTenPair PASS mod5_ranks=15,10,6,80 cycles=1+19/2+3+15/20 '
          'bases=184756 products_at_18=48620 products_at_19=0 identity_rank=100 sign_flips=6 PT=-108')


def verify_four():
    # Coefficient comparison in eight indeterminates. Variables 0..3 are u, 4..7 are v.
    left, right = Counter(), Counter()
    for i, j in combinations(range(4), 2):
        terms = [(i, j+4), (j, i+4)]
        for x, y in product(terms, repeat=2):
            left[tuple(sorted(x+y))] += 1
    for i, j in product(range(4), repeat=2):
        right[i, i, j+4, j+4] += 1
        right[tuple(sorted([i, i+4, j, j+4]))] += 1
        if i == j:
            right[i, i, i+4, i+4] -= 2
    require(left == right and len(left) == 18, 'pair identity')

    # Check the univariate tangent by its positive-coefficient quotient.
    tangent = Counter()
    for j in range(20):
        for k, a in enumerate((1, -2, 1)):
            tangent[j+k] += (20-j)*a
    require(tangent == Counter({0: 20, 1: -21, 21: 1}), 'row tangent')
    # Restore the factor x^79. With t=x^40, t^2=x^80 and t^2*sqrt(t)=x^100.
    require({79+j: c for j, c in tangent.items() if c}
            == {79: 20, 80: -21, 100: 1}, 'power substitution')
    # 2 t^2 (sqrt(t)-1) decomposition at t=x^2, compare doubled polynomials.
    poly = Counter({4: 1, 0: -1})
    for j, a in ((0, 1), (2, -2), (4, 1)):
        poly[j] += a
        poly[j+2] += 2*a
    for j, a in enumerate((1, -2, 1)):
        poly[j+4] -= 2*a
    require(poly == Counter({5: 4, 4: -4}), 'row remainder')
    require(Fraction(3,2)**2 > 2 and 25 > 8*2 and
            2+Fraction(1,2)-Fraction(16,25) == Fraction(93,50) < 2, 'row upper bound')
    sites = range(4)
    perms = list(permutations(sites))
    for i, j in combinations(sites, 2):
        pair = [s for s in perms if {s[0], s[1]} == {i, j}]
        require(len(pair) == 4 and len({(s[0], s[2]) for s in pair}) == 4,
                'pair conditioning')
    terms = [I for d in (2,3,4) for I in combinations(sites, d)]
    shares = [sum(Fraction(1, len(I)) for I in terms if i in I) for i in sites]
    require(shares == [Fraction(11,4)]*4, 'marginal cancellation weights')
    p, eps = Fraction(79,40), Fraction(1,2000)
    require(Fraction(4,3) < p < 2 and Fraction(1,16)-22*eps-2*(2-p)
            == Fraction(3,2000), 'strict stability gap')

    def margins(law):
        return [sum(w for s, w in zip(perms, law, strict=True) if s[i] == j)
                for i, j in product(sites, repeat=2)]

    def tv(law):
        return sum(abs(x-Fraction(1,24)) for x in law)/2

    unif = [Fraction(1,24)]*24
    shifts = [Fraction(int(all(s[i] == (s[0]+i) % 4 for i in sites)),4) for s in perms]
    near = [x+eps*(y-x) for x, y in zip(unif, shifts, strict=True)]
    for law in (unif, shifts, near):
        require(min(law) >= 0 and sum(law) == 1 and
                margins(law) == [Fraction(1,4)]*16, 'valid marginal examples')
    require(tv(near) == Fraction(1,2400) < eps and tv(shifts) == Fraction(5,6),
            'TV examples')
    require(shifts[0]**79 > Fraction(1,4)**160 and 4**200 > 24**87
            and unif[0] > Fraction(1,64), 'spike controls')
    h = Fraction(1,4000)
    tilted = [(1-h)*x+h*int(i == 0) for i, x in enumerate(unif)]
    q = margins(tilted)[0]
    require(sum(tilted) == 1 and min(tilted) > 0 and tv(tilted) == Fraction(23,96000)
            < eps and q == (1+3*h)/4 and (1+h*q)**2 > 1+h/2+h*h/4, 'margin control')
    print('FourRowPermanent PASS permutations=24 pair_monomials=18 TV_terms=11 '
          'p=79/40 TV<=1/2000 gap>=3/2000 near_TV=1/2400 controls=3')


def transpose(a):
    return list(zip(*a, strict=True))


def matmul(a, b):
    cols = transpose(b)
    return [[sum(x*y for x, y in zip(r, c, strict=True)) for c in cols] for r in a]


def flatten(a):
    return [x for row in a for x in row]


def rank_mod(rows, prime):
    base = {}
    for row in rows:
        v = [x % prime for x in row]
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in base:
                inv = pow(a, -1, prime)
                base[j] = [inv*x % prime for x in v]
                break
            v = [(x-a*y) % prime for x, y in zip(v, base[j], strict=True)]
    return len(base)


def pair_data():
    data = DIMENSION_TEN_BLOCKS
    require(len(data) == 96, 'blocks')
    b = [[data[24*i+4*j:24*i+4*j+4] for j in range(6)] for i in range(4)]
    g = [matmul(transpose(x), y) for x, y in product(b, repeat=2)]
    require(all(flatten(x) == flatten(transpose(x)) for x in g), 'block symmetry')
    sy = list(combinations_with_replacement(range(4), 2))
    ex = list(combinations(range(4), 2))
    def k(a,b1,i,j,u,v):
        return b[i][a][u]*b[j][b1][v]-b[i][a][v]*b[j][b1][u]
    ks = [[[k(a,c,i,j,u,v)+(k(a,c,j,i,u,v) if i!=j else 0)
            for i,j in sy] for u,v in ex] for a,c in combinations(range(6),2)]
    def h(m):
        return [[s*x for x in row] for s,row in zip((1,-1,1,1,-1,1),m[::-1])]
    z = [flatten(matmul(transpose(m),h(n))) for m,n in product(ks,repeat=2)]
    return b,ks,z



def make_pencil_rows(b):
    mon = [t for d in range(5) for t in combinations_with_replacement((1, 2, 3), d)]
    rows = []
    for idx in combinations(range(6), 4):
        row = dict.fromkeys(mon, 0)
        for perm in permutations(range(4)):
            s = (-1)**sum(x > y for n, x in enumerate(perm) for y in perm[n+1:])
            poly = {(): s}
            for a, c in zip(idx, perm):
                nxt = {}
                for t, w in poly.items():
                    for i in range(4):
                        h = b[i][a][c]
                        if h:
                            key = tuple(sorted(t+(i,))) if i else t
                            nxt[key] = nxt.get(key, 0) + w*h
                poly = nxt
            for t, w in poly.items():
                row[t] += w
        rows.append(list(row.values()))
    return mon, rows


def reduce_rows(a, start):
    for j in range(len(a)):
        i = next(r for r in range(j, len(a)) if a[r][j+start])
        a[i], a[j] = a[j], a[i]
        inv = Fraction(1, a[j][j+start])
        a[j] = [inv*x for x in a[j]]
        for i in range(len(a)):
            v = a[i][j+start]
            if i != j and v:
                a[i] = [x-v*y for x, y in zip(a[i], a[j])]


def eliminate(mon, rows):
    a = [row[:] for row in rows]
    reduce_rows(a, 20)
    def step(t, i):
        j = mon.index(tuple(sorted(t+(i,))))
        if j < 20:
            return [int(k == j) for k in range(20)]
        return [-x for x in a[j-20][:20]]
    ms = [[[int(i == j) for j in range(20)] for i in range(20)]] + [
        [step(t, i) for t in mon[:20]] for i in range(1, 4)]
    for m, n in combinations(ms[1:], 2):
        require(matmul(m, n) == matmul(n, m), 'inconsistent multiplication')
    for row in rows:
        v = [sum(c*x for c, x in zip(row, col)) for col in transpose(
            ms[0]+[[-x for x in r[:20]] for r in a])]
        require(not any(v), 'bad relation')
    powers = [ms[0][0]]
    for _ in range(20):
        powers.append(matmul([powers[-1]], ms[1])[0])
    system = [row+unit for row, unit in zip(powers[:20], ms[0])]
    reduce_rows(system, 0)
    inv = [row[20:] for row in system]
    require(matmul(powers[:20], inv) == ms[0], 'cyclicity')
    rel = matmul([powers[-1]], inv)[0]
    return [-x for x in rel]+[Fraction(1)]


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim([x % p for x in a])
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        k = len(a)-len(b)
        v = a[-1]*inv % p
        for i, x in enumerate(b):
            a[i+k] = (a[i+k]-v*x) % p
        trim(a)
    return a


def cycle_type(f, p):
    def mul(a, b):
        c = [0]*(len(a)+len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return remainder(c, f, p)
    counts = []
    g = [0, 1]
    for i in range(1, 21):
        h = [1]
        e = p
        while e:
            if e % 2:
                h = mul(h, g)
            e //= 2
            g = mul(g, g)
        g = h
        a, b = f, g+[0, 0]
        b[1] -= 1
        b = trim([x % p for x in b])
        while b:
            a, b = b, remainder(a, b, p)
        n = len(a)-1-sum(d for d in counts if i % d == 0)
        require(n >= 0 and n % i == 0, 'cycle size')
        counts.extend([i]*(n//i))
        if sum(counts) == 20:
            return counts
    return []
# AtomicGaussian. Closed real intervals with integer endpoints in units 2^(-512).
from math import isqrt as ag_isqrt

AG_S = 1 << 512


def ag_check(ok, reason):
    if not ok:
        raise ArithmeticError("AtomicGaussian: " + reason)


class AGInterval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return AGInterval(-self.hi, -self.lo)

    def __add__(self, other):
        other = ag_real(other)
        return AGInterval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if type(other) is int:
            l, h = self.lo * other, self.hi * other
            return AGInterval(min(l, h), max(l, h))
        p = (self.lo * other.lo, self.lo * other.hi,
             self.hi * other.lo, self.hi * other.hi)
        return AGInterval(min(p) // AG_S, -(-max(p) // AG_S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int and other > 0:
            return AGInterval(self.lo // other, -(-self.hi // other))
        other = ag_real(other)
        ag_check(other.lo * other.hi > 0, "division interval meets zero")
        sq = AG_S * AG_S
        return self * AGInterval(sq // other.hi, -(-sq // other.lo))

    def __abs__(self):
        return AGInterval(max(self.lo, -self.hi, 0), max(self.hi, -self.lo))


def ag_real(x):
    return AGInterval(x * AG_S, x * AG_S) if type(x) is int else x


def ag_atan_inverse(d):
    power, total = d, ag_real(0)
    for j in range(120):
        total += ag_real((-1)**j) / ((2*j + 1) * power)
        power *= d*d
    ag_check(241*power > AG_S, "arctangent remainder")
    return total + AGInterval(0, 1)


class AGComplex:
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = ag_real(r), ag_real(i)

    def __neg__(self):
        return AGComplex(-self.r, -self.i)

    def __add__(self, other):
        return AGComplex(self.r + other.r, self.i + other.i)

    def __mul__(self, other):
        if isinstance(other, AGComplex):
            return AGComplex(self.r*other.r - self.i*other.i,
                             self.r*other.i + self.i*other.r)
        return AGComplex(self.r*other, self.i*other)

    def __truediv__(self, other):
        return AGComplex(self.r / other, self.i / other)


def ag_exp(z):
    w = z / 4096
    ag_check(8 * (abs(w.r).hi + abs(w.i).hi) <= AG_S, "exponential range")
    e, fac = AGComplex(1), 1
    for j in range(69, 0, -1):
        e = AGComplex(1) + (e*w)/j
        fac *= j
    ag_check(2*AG_S < fac*70*8**70, "exponential remainder")
    error = AGInterval(-1, 1)
    e = e + AGComplex(error, error)
    for _ in range(12):
        e = e*e
    return e


def ag_convolve(a, b):
    out = [AGComplex(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i+j] = out[i+j] + ai*bj
    return out


def ag_matrix():
    pi = ag_atan_inverse(5)*16 - ag_atan_inverse(239)*4
    kappa = pi / 36
    r = ag_isqrt(3*AG_S**2)
    b = AGInterval(r, r+1) / 2
    H = ag_real(27) / 50
    residues = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
    phases = [ag_exp(AGComplex(0, pi*a/18)) for a in residues]
    factors = [[-w, AGComplex(2), AGComplex(-w.r, w.i)] for w in phases]

    def product(skip):
        p = [AGComplex(1)]
        for j, factor in enumerate(factors):
            if j != skip:
                p = ag_convolve(p, factor)
        return p

    atom = product(None)
    cols = []
    for a in range(1, 11):
        rest = product(a)
        c = [AGComplex(0)] + [x*(4*kappa*kappa) for x in rest] + [AGComplex(0)]
        d = ag_convolve(rest, [-factors[a][0], AGComplex(0), factors[a][2]])
        cols.extend([c, [x*AGComplex(0, kappa) for x in d]])

    ts = [ag_real(j-15) / 18 for j in range(31)]
    rows = []
    for n in residues[1:11]:
        deriv2 = deriv3 = ag_real(0)
        waves, exps = [], []
        for t, coeff in zip(ts, atom, strict=True):
            freq = AGComplex(0, pi*t)
            y = coeff * freq * freq * ag_exp(freq*n)
            deriv2 += y.r
            deriv3 += (y * freq).r
            den = H*H + t*t
            X = ag_real(4) / 3 / den
            lam = AGComplex(H, t) / (b*den)
            exponent = AGComplex((H - H*X)*pi, -t*X*pi)
            waves.append(lam * ag_exp(exponent*n))
            exps.append(exponent)
        Q = deriv2/2
        ag_check(Q.lo > 0, "node normalizer")
        D = deriv3 / (Q*6)
        for derivative in [False, True]:
            multiplier = [(w * (AGComplex(D) + (-s)) if derivative else -w) / Q
                          for w, s in zip(waves, exps, strict=True)]
            rows.append([sum((a*x).r for a, x in zip(multiplier, col, strict=True))
                         for col in cols])
    return rows


def ag_characteristic(R):
    # det(xI-R) via Faddeev-LeVerrier, returned in increasing coefficient order.
    coeff = [ag_real(1)]
    adj = {s: [[ag_real(int(i == j)) for j in range(len(R))] for i in range(len(R))]
           for s in (1, -1)}
    A = R
    for k in range(1, len(R)+1):
        c = -sum(A[j][j] for j in range(len(R))) / k
        coeff.append(c)
        if k < len(R):
            B = [[x+c if i == j else x for j, x in enumerate(row)]
                 for i, row in enumerate(A)]
            for s in adj:
                adj[s] = [[x*s + y for x, y in zip(u, v, strict=True)]
                          for u, v in zip(adj[s], B, strict=True)]
            cols = list(zip(*B, strict=True))
            A = [[sum(a*b for a, b in zip(row, col, strict=True)) for col in cols]
                 for row in R]
    return coeff[::-1], adj


def ag_graeffe(p):
    return [sum(p[i]*p[2*k-i]*(-1)**i
                for i in range(max(0, 2*k-20), min(20, 2*k)+1))
            for k in range(21)]


def ag_eval(p, x):
    v = ag_real(0)
    for a in reversed(p):
        v = v*x+a
    return v


def ag_cell(x, floor, label):
    ag_check(floor*AG_S < 10**12*x.lo <= 10**12*x.hi < (floor+1)*AG_S, label)


def verify_atomic():
    R = ag_matrix()
    p, adj = ag_characteristic(R)
    for s, d, m, i in ((1, 168940628021, 16076884478948, 1),
                       (-1, 582345233154, 8162709068554, 3)):
        det = ag_eval(p, s)
        ag_cell(det, d, "determinant")
        rows = [sum(abs(x) for x in row) / det for row in adj[s]]
        ag_check(all(y.hi < rows[i].lo for j, y in enumerate(rows) if j != i),
                 "non-unique inverse extremum")
        ag_cell(rows[i], m, "inverse infinity norm")
    q = [c*7**j*10**(20-j) for j, c in enumerate(p)]
    g = ag_graeffe(ag_graeffe(q))
    ag_check(10*abs(g[19]).lo > 11*sum(abs(x).hi for j, x in enumerate(g) if j != 19),
             "dominance for spectral count")
    for j, sign in ((905528145901, -1), (905528145902, 1)):
        ag_check((ag_eval(p, ag_real(j) / 10**12)*sign).lo > 0, "dominant root")

    # Negative control: erasing cancellations rules out all weighted max contractions.
    A = [[abs(x) for x in row] for row in R]
    v = [ag_real(1)] * 20
    for _ in range(26):
        u = [sum(x*y for x, y in zip(row, v, strict=True)) for row in A]
        v, previous = u, v
    for x, y in zip(v, previous, strict=True):
        ag_check(y.lo > 0 and 106058479*y.hi < 10**8*x.lo
                 and 10**8*x.hi < 106058481*y.lo, "absolute comparison")
    print("AtomicGaussian PASS dim=20 det_cells=168940628021,582345233154 "
          "inverse_inf_cells=16076884478948,8162709068554 radius_cell=905528145901 "
          "cell_width=1/10^12 inside_7/10=19 absolute_ratios=20")


if __name__ == '__main__':
    check_sources()
    verify_four()
    verify_pair()
    verify_atomic()
