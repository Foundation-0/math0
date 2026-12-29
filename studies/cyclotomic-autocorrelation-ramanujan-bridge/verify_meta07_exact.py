"""Independent finite-arithmetic checks. No source tree or search program required."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd, isqrt, lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
SOURCE = '3f21673a02bee456825df3d5812a1e34977ea40fcbe2ca5129b1bdd28809002e'


class Invalid(ValueError):
    pass


def require(test, what):
    if not test:
        raise Invalid(what)


def reject_number(_):
    raise Invalid('noninteger literal')


def read(raw, digest):
    require(sha256(raw).hexdigest() == digest, 'digest')
    return json.loads(raw, parse_float=reject_number, parse_constant=reject_number)


def decode(s, n, alphabet='0+-'):
    require(len(s) == n and set(s) <= set(alphabet), 'alphabet or length')
    return [{'0': 0, '+': 1, '-': -1}[x] for x in s]


def corr(x):
    return [sum(a*b for a, b in zip(x, x[t:]+x[:t])) for t in range(len(x))]


def bank(words, w, rest=0):
    require([sum(z) for z in zip(*map(corr, words))] ==
            [w]+[rest]*(len(words[0])-1), 'aggregate correlation')


# Power basis in Z[zeta_m]. The three polynomials are monic.
PHI = {3: [1, 1, 1], 12: [1, 0, -1, 0, 1], 36: [1]+[0]*5+[-1]+[0]*5+[1]}


def character_zero(exponents, m):
    hist = [0]*m
    for e in exponents:
        hist[e % m] += 1
    f = PHI[m]
    for j in range(m-len(f), -1, -1):
        a = hist[j+len(f)-1]
        if a:
            for k, b in enumerate(f):
                hist[j+k] -= a*b
    require(not any(hist), 'nonzero character sum')


def perfect(u, m):
    require(all(type(x) is int and 0 <= x < m for x in u), 'phase range')
    for j in range(1, len(u)):
        character_zero((a-b for a, b in zip(u[j:]+u[:j], u)), m)


def hesse(v):
    require(len(v) == 3 and v[0] == 0 and v[1]*v[2] == -1, 'qutrit signs')
    h = sum(x*x for x in v)
    for s, t in product(range(3), repeat=2):
        q = sum(v[x]*v[(x+s+t)%3]*v[(x+s)%3]*v[(x+t)%3] for x in range(3))
        require(4*q == h*h*((s == 0)+(t == 0)), 'quartic')
    # Record powers of omega and of a free unit eta after squaring the overlap.
    labels = list(product(range(3), repeat=2))
    H = []
    for a, b in labels:
        row = []
        for c, d in labels:
            if (a, b) == (c, d):
                row.append((0, 0))
                continue
            support = [j for j in range(3) if v[(j-a)%3]*v[(j-c)%3]]
            if a == c:
                require(len(support) == 2, 'same shift')
                row.append((2*a*(d-b)%3, 0))
            else:
                j, = support
                row.append((2*j*(d-b)%3, 2*(((j-c)%3 == 2)-((j-a)%3 == 2))))
        H.append(row)
    for i, row in enumerate(H):
        for j, other in enumerate(H):
            require((row[j][0]+other[i][0])%3 == 0 and row[j][1]+other[i][1] == 0,
                    'Hermitian')
            if i < j:
                by_power = defaultdict(list)
                for (x, y), (p, q) in zip(row, other):
                    by_power[y-q].append(x-p)
                for coeff in by_power.values():
                    character_zero(coeff, 3)
    require(abs(H[3][6][1]-H[3][0][1]-H[0][6][1]+H[0][0][1]) == 6, 'unit ratio')
    c = [H[0][4*j][0] for j in range(3)]
    perfect(c, 3)
    return H, c


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def mod_poly(a, b, p):
    v = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1]*v % p
        k = len(a)-len(b)
        for j, x in enumerate(b):
            a[k+j] = (a[k+j]-c*x) % p
        trim(a)
    return a


def unit_check(f):
    """Exclude every root of unity, without assuming irreducibility."""
    n = len(f)-1
    require(n > 0 and n%2 == 0 and f == f[::-1] and f[0] == 1, 'reciprocal unit')
    # x^(-n/2) f(x) as a function of y = x + 1/x.
    def real(y):
        a, b, v = 2, y, f[n//2]
        for c in f[n//2+1:]:
            v += c*b
            a, b = b, y*b-a
        return v
    signs = [real(Fraction(i, 16)) for i in range(-32, 33)]
    ix = next((i for i in range(64) if signs[i]*signs[i+1] < 0), None)
    require(ix is not None, 'no certified unit circle root')
    # Each prime power dividing a possible order is at most twice the degree.
    e, p = lcm(*range(1, 2*n+1)), 1000003
    require(all(p%i for i in range(2, isqrt(p)+1)), 'prime')
    poly = [z % p for z in f[::-1]]
    def multiply(a, b):
        result = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                result[i+j] += x*y
        return mod_poly(trim([x % p for x in result]), poly, p)
    z = [1]
    for bit in bin(e)[2:]:
        z = multiply(z, z)
        if bit == '1':
            z = multiply(z, [0, 1])
    z[0] = (z[0]-1) % p
    trim(z)
    while z:
        poly, z = z, mod_poly(poly, z, p)
    require(len(poly) == 1, 'possible torsion')
    return [n, ix-32, ix-31]


def signature(u):
    # Quotient by a constant phase and a linear phase via second differences.
    n = len(u)
    v = bytes((x-2*y+z)%36 for x, y, z in zip(u, u[1:]+u[:1], u[2:]+u[:2]))
    return min(v[i:]+v[:i] for i in range(n))


def phases(data):
    H, c = hesse(data['qutrit'])
    intervals = {key: unit_check(f) for key, f in data['phases'].items()}
    words = [[r[t%2*3+t%3] for t in range(6)] for r in data['mub']]
    require(len(set(map(tuple, words))) == len(words) == 12, 'twelve candidates')
    for u in words:
        perfect(u, 12)
    pi = [(c[(a+1)%3]-c[a])%3 for a in range(3)]
    require(sorted(pi) == [0, 1, 2], 'phase derivative')
    rows, orbits, hist, ids = set(), {}, Counter(), []
    for indices in product(range(12), repeat=3):
        u = tuple((12*c[a]+2*pi[a]*t+3*words[indices[a]][t%6])%36
                  for t in range(18) for a in range(3))
        perfect(u, 36)
        rows.add(u)
        dd = signature(u)
        require(gcd(36, *dd) == 1, 'essential phase order')
        hist[len(set(dd))] += 1
        if dd not in orbits:
            key = len(set(orbits.values()))
            for r in range(54):
                if gcd(r, 54) == 1:
                    for sign in (-1, 1):
                        z = signature(tuple(sign*u[r*i%54] for i in range(54)))
                        require(z not in orbits or orbits[z] == key, 'orbit collision')
                        orbits[z] = key
        ids.append(orbits[dd])
    require(len(rows) == 1728, 'distinct perfect sequences')
    return dict(hadamard=H, unit_intervals=intervals, orbit_index=ids, classes=len(set(orbits.values())),
                example=list(min(rows)), curvature=sorted(hist.items()))


def primitive(a):
    a = trim(a)
    if not a:
        return []
    d = lcm(*(x.denominator for x in a))
    z = [int(x*d) for x in a]
    g = gcd(*z)
    return [x//g for x in z]


def sturm(f):
    chain = [f, [i*f[i] for i in range(1, len(f))]]
    while len(chain[-1]) > 1:
        a, b = chain[-2][:], chain[-1]
        while len(a) >= len(b):
            k = len(a)-len(b)
            t = Fraction(a[-1], b[-1])
            for j, x in enumerate(b):
                a[j+k] -= t*x
            trim(a)
        r = primitive([-x for x in a])
        if not r:
            break
        chain.append(r)
    return chain


def sign(x):
    return (x > 0)-(x < 0)


def side(f, direction, q):
    # Sign at ±sqrt(q), approached from the outside of the closed interval.
    while f:
        a = b = 0
        for c in reversed(f):
            a, b = c+b*q, a
        b *= direction
        if a*b >= 0:
            s = sign(a+b)
        else:
            s = sign(a)*sign(a*a-b*b*q)
        if s:
            return s
        f = [i*f[i]*direction for i in range(1, len(f))]
    raise Invalid('zero Sturm member')


def variations(seq):
    return sum(x != y for x, y in zip(seq, seq[1:]))


def tails(f, q):
    result = [0, 0]
    while len(f) > 1:
        chain = sturm(f)
        for k, direction in enumerate((-1, 1)):
            infinity = variations([sign(g[-1])*direction**(len(g)-1) for g in chain])
            at = variations([side(g, direction, q) for g in chain])
            result[k] += direction*(at-infinity)
        f = chain[-1]  # gcd, so repeated roots are counted again
    return result


def layers(adj):
    seen, level, sizes = {0}, {0}, []
    while level:
        sizes.append(len(level))
        level = {y for x in level for y in adj[x]}-seen
        seen.update(level)
    require(len(seen) == len(adj), 'disconnected')
    return sizes


def cayley(n, S):
    return [[(x+y)%n for y in S] for x in range(n)]


def walk_sums(edges, n, count):
    # First row of the convolution operator to successive powers.
    v = [1]+[0]*(n-1)
    result = []
    for _ in range(count):
        u = [0]*n
        for i, x in enumerate(v):
            if x:
                for j, c in edges:
                    u[(i+j)%n] += x*c
        result.append(n*u[0])
        v = u
    return result


def polynomial(traces):
    # Newton recurrence, monic coefficients returned in ascending order.
    a = [1]
    for j in range(1, len(traces)+1):
        b, r = divmod(-sum(a[j-i]*traces[i-1] for i in range(1, j+1)), j)
        require(not r, 'nonintegral coefficient')
        a.append(b)
    return a[::-1]


def symmetric_support(word):
    f = decode(word, 23)
    require(f[1:] == f[:0:-1], 'even block')
    S = [i for i in range(1, 23) if f[i]]
    d = len(S)
    a = layers(cayley(23, S))
    t = walk_sums([(j, 1) for j in S], 23, 22)
    g = polynomial([x-d**i for i, x in enumerate(t, 1)])
    return dict(steps=S, layers=a, poly=g, tails=tails(g, 4*(d-1)))


def lifted(n, w, word):
    u = decode(word, n)
    bank([u], w)
    S = [i for i, x in enumerate(u) if x]
    # Dih(C_n) x C_2 with signed reflections (s,1,sign bit).
    adj = [[(x+(-1)**r*s)%n+n*((1-r)+2*(b^(u[s] < 0))) for s in S]
           for b in range(2) for r in range(2) for x in range(n)]
    mask = [abs(x) for x in u]
    t = walk_sums(list(enumerate(corr(mask))), n, n-1)
    g = polynomial([x-w**(2*i) for i, x in enumerate(t, 1)])
    require(w <= 4*(w-1), 'signed part')
    high = tails(g, 16*(w-1)**2)[1]
    return dict(n=n, degree=w, layers=layers(adj), poly_squared=g, tails=[high, high],
                directed=layers(cayley(n, [s for s in S if s])))


def routes(gens, factors):
    size = max(z for g in gens for cycle in g for z in cycle)
    identity = tuple(range(size+1))
    def permutation(g):
        p = list(identity)
        for cycle in g:
            for x, y in zip(cycle, cycle[1:]+cycle[:1]):
                p[x] = y
        require(sorted(p) == list(identity), 'permutation')
        return p
    P = [permutation(g) for g in gens]
    elems, index, adj = [identity], {identity: 0}, []
    for p in elems:
        row = []
        for g in P:
            y = tuple(p[i] for i in g)
            if y not in index:
                index[y] = len(elems)
                elems.append(y)
            row.append(index[y])
        adj.append(row)
    n = len(elems)
    und = [set(y) for y in adj]
    for i, row in enumerate(adj):
        for j in row:
            und[j].add(i)
    d = len(und[0])
    require(all(len(y) == d and i not in y for i, y in enumerate(und)), 'simple regular')
    # Check the whole product against n traces, without a numerical eigensolver.
    v = [1]+[0]*(n-1)
    t = []
    for _ in range(n):
        v = [sum(v[j] for j in row) for row in und]
        t.append(n*v[0])
    poly, outside, removed = [1], [0, 0], 0
    for f, m in factors:
        require(f[-1] == 1 and len(f) > 1 and 1 <= m <= n, 'factor')
        for _ in range(m):
            z = [0]*(len(poly)+len(f)-1)
            for j, x in enumerate(poly):
                for k, y in enumerate(f):
                    z[j+k] += x*y
            poly = z
        if f == [-d, 1]:
            removed += m
        else:
            outside = [a+m*b for a, b in zip(outside, tails(f, 4*(d-1)))]
    require(removed == 1 and poly == polynomial(t), 'spectral identity')
    layers(und)
    require(sum(x*(-d)**i for i, x in enumerate(poly)) != 0, 'bipartite exception')
    return [layers(adj), d, outside]


DESIGN = [(1,2,3,4,5,6,7,8), (-2,1,4,-3,6,-5,-8,7),
          (-3,-4,1,2,7,8,-5,-6), (-4,3,-2,1,8,-7,6,-5),
          (-5,-6,-7,-8,1,2,3,4), (-6,5,-8,7,-2,1,-4,3),
          (-7,8,5,-6,-3,4,1,-2), (-8,-7,6,5,-4,-3,2,1)]


def octet(words, w):
    require(len(words) == 8, 'eight generators')
    u = [decode(s, 23) for s in words]
    bank(u, w)
    rows = []
    for pattern in DESIGN:
        for k in range(23):
            bits = [sign(a)*u[abs(a)-1][(j-k)%23] for a in pattern for j in range(23)]
            mask = sum(1<<i for i, x in enumerate(bits) if x)
            neg = sum(1<<i for i, x in enumerate(bits) if x < 0)
            require(mask.bit_count() == w, 'weight')
            for other, b in rows:
                both = mask & other
                require(both.bit_count() == 2*((neg^b)&both).bit_count(), 'block Gram')
            rows.append((mask, neg))
    return [symmetric_support(s) for s in words]


def labs(n, energy, word):
    v = decode(word, n, '+-')
    c = [sum(a*b for a, b in zip(v, v[t:])) for t in range(1, n)]
    require(sum(a*a for a in c) == energy, 'aperiodic energy')
    # Coefficient at 0 of f^2 (f*)^2 via ordinary convolution, no wrap.
    square = [0]*(2*n-1)
    for i, x in enumerate(v):
        for j, y in enumerate(v):
            square[i+j] += x*y
    require(sum(x*x for x in square) == n*n+2*energy, 'quartic')
    return str(Fraction(n*n, 2*energy))


def legendre(n, a, b):
    u, v = (decode(w, n, '+-') for w in (a, b))
    require(abs(sum(u)) == abs(sum(v)) == 1, 'balance')
    bank([u, v], 2*n, -2)
    return [n, sum(u), sum(v), 2*n+2]


# Order 732. The character of order four in the fibre fixes the parity of
# every Gaussian coefficient. Work in sets of multiplier orbits throughout.
HOLES = (1,13,61,79,83,96,112,119,120,122,150,164,169,175)


def orbit(i):
    return tuple(sorted({i, i*13 % 183, i*169 % 183}))


def supports():
    orbits = sorted({orbit(i) for i in range(183) if i % 61})
    require(len(orbits) == 60, 'triple orbits')
    def extend(start, zeros):
        if len(zeros) == 14:
            yield tuple(sorted(zeros))
            return
        for j in range(start, len(orbits)):
            z = zeros+orbits[j]
            if len({(a-b)%183 for a in z for b in z}) == 1+len(z)*(len(z)-1):
                yield from extend(j+1, z)
    candidates = set(extend(0, (61, 122)))
    equiv = {tuple(sorted(i*a%183 for i in HOLES)) for a in range(183) if gcd(a,183) == 1}
    require(candidates == equiv and len(equiv) == 40, 'difference sets')
    return sorted({orbit(i) for i in range(183) if i not in HOLES})


def affine(orbits, parity):
    # Augmented equations mod 2, right hand side at bit zero.
    pos = {x: j for j, o in enumerate(orbits) for x in o}
    pivots = {}
    for t in range(1, 92):
        lhs, sums = [0, 0], [0, 0]
        for i, a in pos.items():
            k = (i+t)%183
            if k in pos:
                b = pos[k]
                delta = ((parity>>a)&1)-((parity>>b)&1)
                s = abs(delta)
                sums[s] += -1 if delta < 0 else 1
                lhs[s] ^= (1<<a)^(1<<b)
        for row, rhs in zip(lhs, sums):
            require(rhs%2 == 0, 'odd component')
            e = (row<<1) | ((rhs//2)%2)
            while e and e.bit_length() in pivots:
                e ^= pivots[e.bit_length()]
            require(e != 1, 'inconsistent sign system')
            if e:
                pivots[e.bit_length()] = e
    def solve(seed):
        for j in sorted(pivots):
            seed |= ((((seed*2+1)&pivots[j]).bit_count()&1) << (j-2))
        require(all(not ((r&(2*seed+1)).bit_count()%2) for r in pivots.values()), 'solution')
        return seed
    base = solve(0)
    return base, [solve(1<<i)^base for i in range(len(orbits)) if i+2 not in pivots]


def expanded(orbits, v):
    return sum(1<<i for j, o in enumerate(orbits) if v>>j&1 for i in o)


def real_signs(orbits):
    base, directions = affine(orbits, 0)
    require(len(directions) == 27 and orbits[0] == (0,), 'binary rank')
    masks = [sum(1<<j for j, o in enumerate(orbits) if o[0]%3 == k) for k in range(3)]
    require([m.bit_count() for m in masks] == [20,18,19], 'class sizes')
    sums = [(i,j,13-i-j) for i in range(-8,14,6) for j in range(-12,14,6)
            if i*i+j*j+(13-i-j)**2 == 169]
    require(sums == [(4,12,-3)], 'compression')
    select = masks[1] | 1
    piv, kernel = {}, [0]
    for v in directions:
        while (v&select).bit_length() in piv:
            v ^= piv[(v&select).bit_length()]
        if v&select:
            piv[(v&select).bit_length()] = v
        else:
            kernel += [k^v for k in kernel]
    require(len(piv) == 19 and len(kernel) == 256, 'projection rank')
    S = expanded(orbits, (1<<57)-1)
    overlap = [(j, S & ((S | (S<<183))>>j)) for j in range(1, 92)]
    require(all(a.bit_count() == 156 for _, a in overlap), 'overlap')
    subspace = [(v&masks[0], v&masks[2], expanded(orbits,v), v) for v in kernel]
    hits, count = [], 0
    for fixed in combinations([j for j in range(57) if masks[1]>>j&1], 7):
        v, need = base, sum(1<<j for j in fixed)
        while (v&select) != need:
            v ^= piv[((v&select)^need).bit_length()]
        a, b, f = v&masks[0], v&masks[2], expanded(orbits, v)
        for x, y, h, k in subspace:
            if (a^x).bit_count() != 9 or (b^y).bit_count() != 10:
                continue
            count += 1
            neg = f^h
            repeat = neg | (neg<<183)
            if all(((neg^(repeat>>j))&mask).bit_count() == 78 for j, mask in overlap):
                hits.append(v^k)
    require(count == 507033 and len(set(hits)) == len(hits) == 2, 'real rows')
    return count, sorted(hits)


def imaginary_test(orbits, parity):
    base, directions = affine(orbits, parity)
    require(len(directions) == 4, 'Gaussian rank')
    values = [base]
    for x in directions:
        values += [v^x for v in values]
    evidence = []
    for v in values:
        re, im = [0]*183, [0]*183
        for j, o in enumerate(orbits):
            for i in o:
                (im if parity>>j&1 else re)[i] = 1-2*((v>>j)&1)
        for t in range(1, 92):
            a = sum(re[i]*re[(i+t)%183]+im[i]*im[(i+t)%183] for i in range(183))
            b = sum(re[i]*im[(i+t)%183]-im[i]*re[(i+t)%183] for i in range(183))
            if a or b:
                evidence.append([v,t,a,b])
                break
        else:
            raise Invalid('Gaussian lift found')
    return evidence


def cofactor():
    orbits = supports()
    count, (a,b) = real_signs(orbits)
    pos = {i:j for j,o in enumerate(orbits) for i in o}
    A, B, lift = [0]*183, [0]*183, [0]*366
    for i, j in pos.items():
        A[i], B[i] = 1-2*((a>>j)&1), 1-2*((b>>j)&1)
        lift[i+183*((i+((a^b)>>j))%2)] = A[i]
    bank([A],169)
    bank([B],169)
    bank([lift],169)
    require(gcd(366, *(i for i, x in enumerate(lift) if x)) == 1 and lift[0], 'proper')
    # Squared singular values of the unsigned 366-row. The fibre-odd
    # branch has first row A*B pointwise, with sixfold orbits except k=0,±61.
    mask = [x*y for x,y in zip(A,B)]
    u,v,w = [sum(mask[i::3]) for i in range(3)]
    d0, d1 = sum(mask)**2, u*u+v*v+w*w-u*v-v*w-w*u
    moments = walk_sums(list(enumerate(corr(mask))),183,30)
    t = []
    for j, m in enumerate(moments,1):
        x, r = divmod(m-d0**j-2*d1**j,6)
        require(not r, 'orbit moments')
        t.append(x)
    g = polynomial(t)
    excess = (d0>672)+2*(d1>672)+6*tails(g,672**2)[1]
    def encode(row):
        return ''.join('0+-'[x] for x in row)
    return dict(holes=HOLES, projected=[encode(A),encode(B)], proper=encode(lift),
                survivors=count, rejected=imaginary_test(orbits,a^b),
                odd_special=[d0,d1], odd_poly=g, tails=[excess,excess])


NORMAL = '7e6d41bf86e3a9d72359ebd100b93eb8b3aac862a3580651b0160b407ead1791'
BINS = 'b6f622815ee809ec2e905cf03950cd4f73ccce8e9dc56004b9379ab75c99ca53'


def mul2(x, y):
    a,b = x
    c,d = y
    return a*c+2*b*d, a*d+b*c


def add2(x, y):
    return x[0]+y[0], x[1]+y[1]


def rank_mod(rows, p):
    pivots = {}
    for v in rows:
        for j in range(len(v)):
            if v[j] % p:
                if j not in pivots:
                    pivots[j] = [x*pow(v[j], -1, p)%p for x in v]
                    break
                v = [(a-v[j]*b)%p for a,b in zip(v,pivots[j])]
    return len(pivots)


def sic199(table, phase):
    """Cyclic algebra, absolute power basis, and autocorrelations of an overlap row."""
    require(table['dimension'] == 199 and table['radicand'] == 2 and
            table['phase_polynomial'] == phase and len(phase) == 45, 'dimension or phase')
    D, g = table['denominator'], table['generator']
    base = [[tuple(x) for x in r] for r in table['products']]
    require(len(base) == 12 and all(len(r) == 22 for r in base) and D > 0, 'table shape')
    I = range(22)
    def entry(i, j):
        if (j-i)%22 > 11:
            i,j = j,i
        r = base[(j-i)%22]
        return r[-i:]+r[:-i]
    m = [[entry(i,j) for j in I] for i in I]
    def left(i, v):
        out = [(0,0)]*22
        for a,r in zip(v,m[i]):
            if a != (0,0):
                out = [add2(c,mul2(a,x)) for c,x in zip(out,r)]
        return out
    rho, unit = (2,10), [(-8,-9)]*22
    require(left(0,unit) == [(196*D,0)]+[(0,0)]*21, 'identity')
    for i,j in product(I,repeat=2):
        require(m[i][j] == m[j][i] and
                m[(i+1)%22][(j+1)%22] == m[i][j][-1:]+m[i][j][:-1], 'covariance')
        require(left(0,m[i][j]) == left(j,m[0][i]), 'associativity')
    require([mul2((196,0),x) for x in m[0][11]] ==
            [mul2((D,0),mul2(rho,x)) for x in unit], 'conjugate products')
    # cur represents 196*(196 D^2)^k times U^k. Clear a common denominator
    # for the relation while testing all 44 columns for independence.
    cur, relation, basis, scale = unit, [(0,0)]*22, [], 196*D*D
    for k,c in enumerate(reversed(phase)):
        relation = [add2(mul2((scale,0),x),mul2((c,0),y)) for x,y in zip(relation,cur)]
        if k < 44:
            basis.append([a for z in cur for a in z])
            cur = [mul2((2,-10),x) for x in left(0,left(0,cur))]
    require(relation == [(0,0)]*22 and rank_mod(basis,1009) == 44, 'phase power basis')
    label = {pow(g,j,199):j%22 for j in range(198)}
    require(set(label) == set(range(1,199)), 'index generator')
    z = pow(g,66,199)
    require((z*z+z+1)%199 == 0 and all(label[i*z%199] == label[i] for i in label)
            and all(label[199-i] == (label[i]+11)%22 for i in label), 'index action')
    center = tuple(table['zero'])
    require(mul2(center,center) == mul2(rho,rho), 'central magnitude')
    h = add2(mul2(center,center),mul2((198,0),rho))
    weights = [mul2(center,center)]+[rho]*198
    for t in (0,1):
        s = (0,0)
        for a,b in zip(weights,weights[t:]+weights[:t]):
            s = add2(s,mul2(a,b))
        require(mul2((200,0),s) == mul2((1+(t==0),0),mul2(h,h)), 'axes')
    # D times v[j+1] conjugate(v[j]) in the normal basis.
    row = []
    for j in range(199):
        if j in (0,198):
            row.append([mul2((D,0),center)]+[(0,0)]*21)
        else:
            row.append(m[label[j+1]][label[199-j]])
    # Pair all columns by cyclic convolution, using signed radix digits.
    # One integer product gives all lags. The a priori bound prevents carries.
    bound = 199*max(abs(c) for v in row for pair in v for c in pair)**2
    radix = 1 << (2*bound).bit_length()
    def pack(v):
        a = 0
        for x in v:
            a = a*radix+x
        return a
    columns = [[v[j][k] for v in row] for j in I for k in range(2)]
    forwards = [pack(v[::-1]) for v in columns]
    backwards = [pack(v) for v in columns]
    def correlate(i,j):
        # Reduce by X^199 - 1, with lag t in digit (198+t) mod 199.
        modulus = radix**199-1
        a = forwards[i]*backwards[j] % modulus
        if 2*a > modulus:
            a -= modulus
        v = []
        for _ in range(199):
            b = (a+radix//2)%radix-radix//2
            require(abs(b) <= bound, 'digit')
            a = (a-b)//radix
            v.append(b)
        require(a == 0, "radix remainder")
        return v
    sums = [[(0,0)]*22 for _ in range(99)]
    for i,j in product(I,repeat=2):
        a,b = 2*i,2*j
        ac,bd = correlate(a,b),correlate(a+1,b+1)
        ad,bc = correlate(a,b+1),correlate(a+1,b)
        r = m[i][(j+11)%22]
        for t in range(99):
            coef = ac[t]+2*bd[t],ad[t]+bc[t]
            sums[t] = [add2(x,mul2(coef,y)) for x,y in zip(sums[t],r)]
    require(all(w == [(0,0)]*22 for w in sums), 'nonzero quartic')
    return [z,h,44,99]


def norm_certificate(n,q,r,p,j):
    require(n > 1 and q > 1 and r > 0 and n%r == 0 and j > 0, 'parameter')
    require(p >= 2 and all(p%k for k in range(2,isqrt(p)+1)), 'prime')
    require(gcd(p,q) == 1 and pow(p,j,q) == q-1, 'Frobenius')
    t, val = n, 0
    while t%p == 0:
        val += 1
        t //= p
    require((val*r)%2 == 1, 'odd valuation')
    return [n,q,r,p,j,val*r]


def obstructions():
    # Exhaust the residue algebra of the fifth roots modulo 3.
    for v in product(range(3),repeat=4):
        z = [0]*5
        for i,j in product(range(4),repeat=2):
            z[(i-j)%5] += v[i]*v[j]
        require((len({x%3 for x in z}) == 1) == (not any(v)), 'residue norm')
    cases = [norm_certificate(n,5,n,p,2) for n,p in
             ((15,3),(35,7),(65,13),(85,17))]
    cases += [norm_certificate(30,5,r,2,2) for r in (1,3,5,15)]
    # The discriminant divides 225, so this range exhausts the possibilities.
    moore = []
    for d in range(2,58):
        u, z = 4*d-3, d*d*(d-2)**2
        if z%u == 0 and isqrt(z//u)**2 == z//u:
            moore.append(d)
    require(moore == [2,3,7,57], 'Moore')
    # If a normalized overlap has norm 1/(d+1), its inverse has norm d+1.
    overlaps = []
    for d,j in ((5,2),(13,6)):
        require(pow(2,j,d) == d-1 and (d+1)%4 == 2, 'overlap valuation')
        overlaps.append([d,2,j])
    return dict(norm=cases, moore=moore, overlap_field_exclusions=overlaps)


def quadrature(text, data):
    from math import factorial, prod
    primes = data['league']['primes']
    require(len(set(primes)) == len(primes) == 6 and
            min(prod(primes[:3]),prod(primes[3:])) > 3**110, 'CRT product')
    bins = {}
    for line in text.splitlines():
        p,c,n,*values = map(int,line.split())
        require(len(values) == 31 and all(0 <= x < p for x in values)
                and (p,c,n) not in bins, 'bins')
        bins[p,c,n] = values
    require(set(bins) == set(product(primes,range(1,5),range(1,12))), 'grid coverage')
    scores = {(n,s):v for n,s,v in data['scores']}
    require(len(scores) == len(data['scores']) == 66, 'scores')
    for p,a in zip(primes,[3,5,3,11,5,3]):
        require(2**63 < p < 2**64 and (p-1)%(2**32) == 0
                and pow(a,(p-1)//2,p) == p-1, 'grid prime')
        z = pow(2,(p-1)//31,p)
        xs = [pow(c,31,p) for c in range(1,5)]
        require(z != 1 and pow(z,31,p) == 1 and len(set(xs)) == 4, 'grid scale')
        for (n,s), value in scores.items():
            require(2*n-2 <= s <= 3*n-3 and 0 <= value <= 3**(n*(n-1)), 'coefficient')
            ys = []
            for c in range(1,5):
                v = 0
                root = pow(z,-s,p)
                for b in reversed(bins[p,c,n]):
                    v = (v*root+b)%p
                ys.append(v*factorial(n)*pow(31*pow(c,s,p),-n,p)%p)
            # Newton divided differences on the four scales.
            constant, weight = ys[0], 1
            for j in range(1,4):
                ys = [(ys[i+1]-ys[i])*pow(xs[i+j]-xs[i],-1,p)%p for i in range(4-j)]
                weight = -weight*xs[j-1]%p
                constant += weight*ys[0]
                require(j*31 <= n*(3*n-3-s) or not any(ys), 'excess degree')
            require((value-constant)%p == 0, 'diagonal coefficient')
    totals = []
    for n, row in enumerate(data['league']['rows'],1):
        t = sum(scores[n,s] for s in range(2*n-2,3*n-2))
        require(row == dict(n=n,total=t,mod=[t%p for p in primes]), 'league total')
        totals.append(t)
    require(len(totals) == 11, 'league coverage')
    # Direct multiplication in the score-difference group, independent of the bins.
    for n in range(2,5):
        modulus = 6*(n-1)+1
        state = {(0,)*(n-1):1}
        for i,j in product(range(n),repeat=2):
            if i == j:
                continue
            nxt = Counter()
            for a,b in ((3,0),(0,3),(1,1)):
                h = [0]*n
                h[i],h[j] = a,b
                for key, count in state.items():
                    nxt[tuple((x+h[k]-h[-1])%modulus for k,x in enumerate(key))] += count
            state = nxt
        require(state[(0,)*(n-1)] == totals[n-1], 'difference coefficient')
    return totals


def calculate(data, table, text):
    return dict(phases=phases(data), sic=sic199(table,data['phases']['199']),
                blocks={k:octet(v,int(k)) for k,v in data['octets'].items()},
                covers=[lifted(*v) for v in data['cycles']],
                routes=[routes(*v) for v in data['routes']],
                merit=[labs(*v) for v in data['binary']],
                pairs=[legendre(*v) for v in data['legendre']],
                league=quadrature(text,data), descent=obstructions(), lift=cofactor())


def pack(result):
    return (json.dumps(result,sort_keys=True,separators=(',',':'))+'\n').encode()


def inputs():
    data = read((ROOT.joinpath('seeds.json')).read_bytes(),SOURCE)
    table = read((ROOT.joinpath('normal.json')).read_bytes(),NORMAL)
    raw = (ROOT.joinpath('bins.txt')).read_bytes()
    require(sha256(raw).hexdigest() == BINS, 'grid digest')
    return data,table,raw.decode('ascii')


CERTS = 'f3687ea2a02bf22ac6759ba898d93a9f7386e867c46dbc79241a09a993ba7253'


def match(a, b):
    require(a == b, 'certificate mismatch')


def mutations(data,table,text,result,expected):
    import re
    from copy import deepcopy
    counts = Counter()
    def reject(kind, action, *args):
        try:
            action(*args)
        except Invalid:
            counts[kind] += 1
            return
        raise Invalid('accepted alteration of '+kind)

    for file,digest in [('normal.json',NORMAL),('seeds.json',SOURCE),
                        ('bins.txt',BINS),('certificates.json',CERTS)]:
        raw = (ROOT.joinpath(file)).read_bytes()
        for i in {0,len(raw)//2,len(raw)-1}:
            reject('bytes',read,raw[:i]+bytes([raw[i]^1])+raw[i+1:],digest)
    # Change every scalar value in the canonical result in turn, bypassing the pin.
    for m in re.finditer(rb'(?:"[^"]*"|-?[0-9]+)(?=[,}\]])',expected):
        replacement = b'"!"' if m.group().startswith(b'"') else str(int(m.group())+1).encode()
        reject('result values',match,expected[:m.start()]+replacement+expected[m.end():],expected)
    for x in data['mub']+[result['phases']['example']]:
        q = 12 if len(x) == 6 else 36
        u = [x[3*(t%2)+t%3] for t in range(6)] if q == 12 else x
        for j in range(len(u)):
            v = u[:]
            v[j] = (v[j]+1)%q
            reject('phase',perfect,v,q)
    for f in data['phases'].values():
        reject('polynomial',unit_check,f[:-1]+[0])
    reject('polynomial',unit_check,[1,0,0,0,1])
    reject('quartic',hesse,[1,1,-1])
    t = deepcopy(table)
    t['products'][0][0][0] += 1
    reject('table',sic199,t,t['phase_polynomial'])
    t = deepcopy(table)
    t['zero'] = [-x for x in t['zero']]
    reject('central sign',sic199,t,t['phase_polynomial'])
    for n,e,s in data['binary']:
        reject('energy',labs,n,e+1,s)
    for n,a,b in data['legendre']:
        reject('pair',legendre,n,a,a)
        reject('pair',legendre,n,a,b[:-1])
    for w,rows in data['octets'].items():
        v = [decode(s,23) for s in rows]
        for row in v:
            for j,x in enumerate(row):
                row[j] = 0 if x else 1
                reject('block entry',bank,v,int(w))
                row[j] = x
            j = next(j for j in range(1,23) if row[j])
            row[j] *= -1
            reject('block sign',bank,v,int(w))
            row[j] *= -1
    for n,w,s in data['cycles']:
        reject('weight',lifted,n,w+1,s)
    for s in result['lift']['projected']+[result['lift']['proper']]:
        v = decode(s,len(s))
        v[0] *= -1
        reject('lift',bank,[v],169)
    for gen,fac in data['routes']:
        bad = deepcopy(fac)
        bad[0][0][0] += 1
        reject('spectrum',routes,gen,bad)
    for n,q,r,p,j,_ in result['descent']['norm']:
        reject('place',norm_certificate,n,q,r,p,j+2)
    reject('valuation',norm_certificate,30,5,30,2,2)
    reject('valuation',norm_certificate,45,5,45,3,2)
    first,rest = text.split('\n',1)
    reject('grid',quadrature,first[:-1]+'2\n'+rest,data)
    t = deepcopy(data)
    t['scores'][-1][2] += 1
    reject('grid',quadrature,text,t)
    return dict(sorted(counts.items()))


def main():
    data,table,text = inputs()
    raw = (ROOT.joinpath('certificates.json')).read_bytes()
    read(raw,CERTS)
    result = calculate(data,table,text)
    match(pack(result),raw)
    # Include a repeated root at each threshold in the endpoint convention test.
    # (x²-8)^2 (x²-9)^2
    require(tails([5184,0,-2448,0,433,0,-34,0,1],8) == [2,2], 'endpoint test')
    counts = mutations(data,table,text,result,raw)
    print('phase classes',result['phases']['classes'],'SIC',result['sic'])
    print('octet passes', [sum(x['tails']==[0,0] for x in r) for r in result['blocks'].values()])
    print('cover passes',sum(x['tails']==[0,0] for x in result['covers']))
    print('directed layers and projection tests',result['routes'])
    print('pairs',len(result['pairs']),'aperiodic words',len(result['merit']))
    print('lift survivors',result['lift']['survivors'],'rejected Gaussian candidates',
          len(result['lift']['rejected']),'cover tails',result['lift']['tails'])
    print('norm exclusions',len(result['descent']['norm']),'league',result['league'][-1])
    print('rejected',sum(counts.values()),json.dumps(counts,sort_keys=True))
    print('verified',sha256(raw).hexdigest())


if __name__ == '__main__':
    main()
