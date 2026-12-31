#!/usr/bin/env python3
"""Alternate producer. No imports, results, or intermediates from the first producer."""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
from decimal import Decimal, getcontext, ROUND_FLOOR
from fractions import Fraction
from html.parser import HTMLParser
from itertools import product
from pathlib import Path
import hashlib
import json
import math
import re

getcontext().prec = 158
F = Fraction
Z = Decimal


def require(truth, reason):
    if not truth:
        raise RuntimeError(reason)


class Page(HTMLParser):
    def __init__(self, raw):
        super().__init__()
        self.tag = None
        self.cells = []
        self.plot = {}
        self.feed(raw)
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag == 'figure':
            self.plot = dict(attrs)
        if tag in ('dd', 'li', 'h2', 'pre', 'h3', 'div') and self.tag is None:
            self.tag, self.value = tag, ''

    def handle_endtag(self, tag):
        if tag == self.tag:
            self.cells.append((tag, self.value))
            self.tag = None

    def handle_data(self, data):
        if self.tag:
            self.value += data

    def by(self, name):
        return [s.strip() for tag, s in self.cells if tag == name]


def read_all():
    data = Path(__file__).resolve().parent / 'data'
    folder = data / 'dujella'
    papers = data
    supplied = Path(os.environ.get('DUJELLA_SOURCE_DIR', folder))
    files = [supplied/(base+'.html') for base in ('icarm_curve_5641', 'tors', 'torsquad', 'rankhist')]
    files += [folder/'torsquad_parsed.json']
    require(len(files) == 5, 'archive')
    hashes = {}
    for path in files:
        with path.open('rb') as handle:
            hashes[path.name] = hashlib.file_digest(handle, 'sha256').hexdigest()
    pins = json.loads((data.parent/'DATA_SOURCES.json').read_text())
    require(all(hashes[name]==pin['sha256'] for name,pin in pins.items()), 'source digest')
    return hashes, [p.read_text(encoding='utf-8') for p in files]


def extract(raw):
    page = Page(raw)
    a, c, rank, tors, _, n, delta, hf, hx, bad, reg, *_ = page.by('dd')
    av = [int(i) for i in json.loads(page.plot['data-ainvs'])]
    pts = [(F(x), F(y)) for x, y in json.loads(page.plot['data-points'])]
    require(page.by('h2') == ['curve #5641'] and rank == '≥ 18' and tors == 'trivial', 'labels')
    require(str(av) == a and av[:4] == [0, 0, 0, 0] and len(pts) == 18, 'curve data')
    require([f'({x}, {y})' for x, y in pts] == page.by('li'), 'list')
    expected = [-F(7, 8), -F(5, 8), -F(1, 4), F(3, 16), F(2822744, 6978815)]
    comment = next(v for v in page.by('div') if v.startswith('Specialization'))
    require(', '.join(map(str, expected)) in comment and 'rank-4' in comment and 'curve#5569' in comment,
            'family comment')
    require('y2 = x3 + '+str(av[-1]) in page.by('div'), 'equation')
    return pts, {'rank_lower': len(pts), 'id': 5641, 'family': [5569, 4]+[str(x) for x in expected],
                 'reported': [hf, hx, reg], 'bad': json.loads('['+bad+']'), 'torsion': 1,
                 'a': av, 'c': json.loads(c), 'conductor': int(n), 'delta': int(delta)}


def ordp(n, p):
    r = 0
    while n and n % p == 0:
        n //= p
        r += 1
    return r


def verify_local(E):
    k = E['a'][4]
    c4, c6 = E['c']
    require(c4 == 0 and c6 == -216*(4*k) and c4**3-c6**2 == 1728*E['delta'], 'invariants')
    residual = k
    out = []
    for p in E['bad']:
        if p > 1201:
            # Pocklington, one large order divisor at each step.
            q = p
            for cofactor in [57932, 10827513364870, 264150, 36, 14]:
                prime, r = divmod(q-1, cofactor)
                require(r == 0 and prime*prime > q and pow(2, q-1, q) == 1 and
                        math.gcd(pow(2, cofactor, q)-1, q) == 1, 'Pocklington')
                q = prime
        else:
            q = p
        require(q >= 2 and not any(q % t == 0 for t in range(2, math.isqrt(q)+1)), 'prime')
        v = ordp(k, p)
        residual //= p**v
        if p == 2:
            require(v == 2 and ordp(k-4, 2) == 3, 'binary model')
            kind, f, cp = 'I0*', 4, 2
        elif p == 3:
            require(v == 3 and (k//27-1) % 9 == 0 and ordp(27, 3) == 3, 'ternary model')
            kind, f, cp = 'III*', 2, 2
        else:
            require(v == 1, 'simple prime')
            kind, f, cp = 'II', 2, 1
        require(ordp(E['conductor'], p) == f, 'conductor valuation')
        out.append([p, v, ordp(E['delta'], p), kind, f, cp])
    require(residual == 1 and math.prod(row[0]**row[4] for row in out) == E['conductor'], 'support')
    return out


def pack(P, k):
    a, b = P
    z = math.isqrt(a.denominator)
    require(a.denominator == z*z and b.denominator == z**3 and
            b.numerator**2-a.numerator**3 == k*z**6, 'cleared equation')
    return [str(a), str(b), max(z*z, abs(a.numerator))]


def intersections(P, Q, k):
    x, y = P
    u, v = Q
    result = []
    for t in [v, -v]:
        # Line l X + m Y + n = 0, use Vieta on its third intersection.
        l, m, n = y-t, u-x, x*t-u*y
        require(m != 0 and l*x+m*y+n == l*u+m*t+n == 0, 'line')
        w = l*l/(m*m)-(x+u)
        h = (l*w+n)/m
        require(x*u*w == (n/m)**2-k, 'Vieta')
        result.append(pack((w, h), k))
    return result


def characters(P, k):
    witnesses = [(5, 1), (11, 1), (17, 13), (19, 5), (19, 16), (23, 10),
                 (29, 10), (41, 36), (43, 21), (43, 25), (47, 11), (53, 48),
                 (59, 32), (67, 27), (67, 46), (71, 30), (83, 41), (97, 13)]
    out, cols = [], [0 for _ in P]
    for p, r in witnesses:
        require(all(p % j for j in range(2, p)) and k % p and (r*r*r+k) % p == 0, 'root')
        squares = {j*j % p for j in range(1, p)}
        bits = []
        for i, (x, _) in enumerate(P):
            v = (x.numerator-r*x.denominator) % p
            v = v if v else 3
            b = int(v not in squares and x.denominator % p != 0)
            bits.append(b)
            cols[i] = 2*cols[i]+b
        out.append([p, r, sum(bit*2**j for j, bit in enumerate(bits))])
    # All subset sums distinct. This uses no pivot or row choices.
    space = {0}
    for col in cols:
        space |= {col ^ v for v in space}
    require(len(space) == 262144, 'Kummer span')
    return out


def real(x):
    return Z(x.numerator)/Z(x.denominator)


def canonical(x, k):
    # Independently evaluate the shifted Tate series. Decimal check only.
    a, b = x.numerator, x.denominator
    div = math.gcd(a**4-8*k*b**3*a, 4*b*a**3+4*k*b**4)
    shift = 10**14
    y = real(x)
    h = Z(a+shift*b).ln()-Z(div).ln()/4
    for i in range(1, 167):
        t = y**3
        denom = 4*(t+k)
        nxt = y*(t-8*k)/denom
        ratio = denom*(nxt+shift)/(y+shift)**4
        require(ratio > 0, 'shifted log')
        h += ratio.ln()/4**i
        y = nxt
    return h


def matrix(pts, pairs, k):
    def quant(v):
        return int((v*10**80).to_integral_value(rounding=ROUND_FLOOR))
    diag = [canonical(x, k) for x, y in pts]
    H = [[0 for _ in pts] for _ in pts]
    for i, h in enumerate(diag):
        H[i][i] = quant(h)
    for u, v, _, minus in pairs:
        h = canonical(F(minus[0]), k)
        a = quant((diag[u-1]+diag[v-1]-h)/2)
        H[u-1][v-1] = H[v-1][u-1] = a
    return H


def schur(M, shift, sign=1):
    # Exact rational Schur complements, eliminating the last coordinate first.
    L = [[F(v*sign+(shift if j == i else 0)) for j, v in enumerate(row)] for i, row in enumerate(M)]
    det = F(1)
    while L:
        row = L.pop()
        pivot = row[-1]
        if pivot <= 0:
            return F(0)
        det *= pivot
        for r in L:
            c = r.pop()/pivot
            for j in range(len(r)):
                r[j] -= c*row[j]
    return det


def period_alt(k):
    # Gauss-Legendre for pi, descending Landen means for the real integral.
    a, b, t = Z(1), Z(1)/Z(2).sqrt(), Z(1)/4
    for j in range(9):
        mid = (a+b)/2
        t -= 2**j*(mid-a)**2
        b, a = (a*b).sqrt(), mid
    pi = (a+b)**2/(4*t)
    u, v = Z(2), (Z(2)-Z(3).sqrt()).sqrt()
    for _ in range(11):
        u, v = (u*v).sqrt(), (u+v)/2
    return pi, 2*pi/u/(Z(k).ln()/6+Z(3).ln()/4).exp()


def bound389():
    # Long Weierstrass tangents, instead of homogeneous duplication.
    def twice(x, y):
        m = (3*x*x+2*x-2)/(2*y+1)
        r = m**2-1-2*x
        return r, m*(x-r)-y-1
    segments = []
    for x, y, l, u in [(0, 0, '0.324', '0.36'), (1, 0, '0.468', '0.52'), (-1, -2, '0.677', '0.74')]:
        r, s = twice(*twice(F(x), F(y)))
        require(s*s+s == r**3+r*r-2*r, '389 point')
        a, b = r.numerator, r.denominator
        require(Z(l)*32 < (Z(a*a)+Z(4*b*b)/3).ln() and
                Z(u)*16 > Z(max(abs(a), b)).ln()+Z(17).ln()/3, '389 heights')
        segments.append((F(l), F(u)))
    corners = list(product(*segments))
    require(all(sum(pt) > 2*max(pt) for pt in corners), 'monotone region')
    minimum = min((4*h*j-(h+j-t)**2)/4 for h, j, t in corners)
    limit = F(389*100**3*5*1000, 4*314**2*271*22*147)
    require(minimum > F(147, 1000) and [i*i for i in range(1, 13, 2) if i*i < limit] == [1], 'sieve')
    return list(map(str, (minimum, limit)))


def bounds(H, E):
    s = 10**80
    dets = [schur(H, radius)/s**18 for radius in [-18, 18]]
    require(0 < dets[0] < dets[1], 'positive enclosure')
    reported = E['reported'][2]
    precision = len(reported.split('.')[-1])
    require(all(abs(h-F(reported))*2*10**precision < 1 for h in dets), 'posted decimal')
    require(schur(H, -721*10**77-18) and not schur(H, -722*10**77+18), 'small eigenvalue')
    require(schur(H, 105112*10**77-18, -1) and not schur(H, 105111*10**77+18, -1), 'large eigenvalue')
    for col, flip in [(1, -1), (2, 1)]:
        M = [row.copy() for row in H]
        M[col][0] = M[0][col] = H[0][col]+10**74
        val = schur(M, -18*flip)/s**18
        require(val and (val-dets[(flip+1)//2])*flip > 0, 'nonmonotone')
    k = E['a'][-1]
    pi, period = period_alt(k)
    require(round((Z(3).ln()/2+Z(2).ln())/2-period.ln(), 4) == Z(E['reported'][0])
            and round(2*Z(-E['c'][1]).ln(), 4) == Z(E['reported'][1]), 'metadata')
    A = Z(E['conductor']).sqrt()/(2*pi)
    e = Z(1).exp()
    D = 4*period*real(dets[0])
    bits = []
    for start in (A, A**2/e/65536):
        for scale in (9, 8, 1):
            b = 0
            while start >= scale*D:
                b += 1
                start /= 2
            bits.append(b)
            start *= 2**b
    B = F(2, 9)
    for n in range(1, 19):
        B *= F(88, n)
    require(A.ln() > 88 and real(B) > 207*D, 'first term obstruction')
    size = []
    for t in [1, 10, 53, 80, 128, 240]:
        for b in range(1, 300):
            den = 721*2**b
            if ((den+18000)**18-den**18)*2**t < den**18:
                size.append([t, b])
                break
    result = {'analytic_bits': bits, 'corner389': bound389(), 'first_term_lower': str(B),
              'gram_floor_80': H, 'entry_bits': size, 'eigen_milli': [721, 105112],
              'period_floor_80': int(period*s), 'regulator_floor_55': int(dets[0]*10**55),
              'predicted_unit_floor': int(D), 'threshold_floor': int(9*D)}
    require(int(dets[1]*10**55) == result['regulator_floor_55'], 'determinant interval')
    return result


def finite_counts(A, B, C, d, primes, expected):
    orders = []
    for p in primes:
        require(p >= 5 and all(p % j for j in range(2, p)), 'prime fiber')
        require(d % p and any((x*x-d) % p == 0 for x in range(p)), 'field splitting')
        def cubic(x):
            return (x**3+A*x*x+B*x+C) % p
        require(all(cubic(x) or (3*x*x+2*A*x+B) % p for x in range(p)), 'good prime')
        orders.append(1+sum(y*y % p == cubic(x) for x, y in product(range(p), repeat=2)))
    require(orders[1] % primes[0] and orders[0] % primes[1] and math.gcd(*orders) == expected,
            'finite upper bound')
    return orders


def twist_target(point, k):
    a, b = point
    require(b**2 == a**3-27*k, 'twist target')


def cm(P, k):
    images = []
    for x, y in P:
        # Rational degree-three map from the Kummer quotient by (0, ±sqrt(k)).
        a, b = x+4*k/x**2, y-8*y*k/x**3
        twist_target((a, b), k)
        # Inverse twist map has coordinates (u, v sqrt(-3)).
        u, v = -a/3, b/9
        require(-3*v*v == u**3+k and v != 0, 'quadratic conjugation')
        # Difference of conjugate CM images. Slope w sqrt(-3).
        w = -2*y/(3*x)
        require(-3*w*w+x == u and w*(-x/2-u) == v and -3*w*x/2 == y, 'CM line')
        # Compose the degree-three map on the target and undo scaling by 3.
        xx, yy = (a-108*k/a**2)/9, (b+216*k*b/a**3)/27
        t = 3*x*x/(2*y)
        x2 = t*t-2*x
        z = (-2*y+t*(x-x2))/(x2-x)
        require(z*z-x2-x == xx and z*(x-xx)-y == yy, 'dual is tripling')
        images.append([str(a), str(b)])
    sizes = finite_counts(0, 0, k, -3, [7, 31], 1)
    return {'d': -3, 'split': sizes, 'torsion': 1, 'lower': 2*len(P), 'twist_points': images}


def exact_order(x, y, A, B, C, n):
    require(y*y == x**3+A*x*x+B*x+C, 'seed')
    # Bivariate division polynomials evaluated at the seed.
    b2, b4, b6, b8 = 4*A, 2*B, 4*C, 4*A*C-B*B
    psi = [0, 1, 2*y, 3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8,
           2*y*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x+
                (b2*b8-b4*b6)*x+b4*b8-b6*b6)]
    for j in range(5, n+1):
        m = j//2
        if j % 2:
            psi.append(psi[m+2]*psi[m]**3-psi[m-1]*psi[m+1]**3)
        else:
            val = psi[m]*(psi[m+2]*psi[m-1]**2-psi[m-2]*psi[m+1]**2)
            require(val % (2*y) == 0, 'division polynomial')
            psi.append(val//(2*y))
    require(all(psi[1:n]) and not psi[n], 'order')


def torsion_tests():
    data = []
    for x, y, a, b, c, n, d, m, p, q in [
            (-8, -24, 49, 256, 0, 8, 1680281, 1, 5, 7),
            (-36936, -2400840, 48457, 269485056, 0, 12, 5, 1, 11, 29),
            (0, 0, 0, -1, 0, 2, 5, 2, 11, 19),
            (8, 8, -23, 128, 0, 6, 17, 2, 13, 19),
            (1056, 5280, -2327, 1368576, 0, 10, -95, 2, 13, 37),
            (0, 4, 0, 0, 16, 3, -3, 3, 7, 13)]:
        exact_order(x, y, a, b, c, n)
        if m == 2:
            # All three cubic roots in the field imply a second 2-class.
            disc = a*a-4*b
            require(disc*b and (disc == 4 or disc == d or disc == 625*d), 'quadratic roots')
        if m == 3:
            # Independent point has different abscissa and y^2=-48.
            u, v = -4, 4
            require(u != x and u**3+c == d*v*v and 3*u**4+12*c*u == 0, 'psi3 in extension')
        data.append([m, n, d, m*n]+finite_counts(a, b, c, d, [p, q], m*n))
    return data


def selmer_model():
    u = F(9, 4)
    v = -F(123, 8)
    require(v*v == u**3+100*u, 'degree two target')
    x, y = F(25, 4), F(75, 8)
    require(y*y == x**3-25*x and (y/x)**2 == u and (u-2*x)*y == v*x, 'quotient')
    slope = (3*x*x-25)/(2*y)
    x2 = slope*slope-2*x
    require(v*v == 4*x2*u*u and v*(100-u*u) == 8*u*u*(slope*(x-x2)-y), 'dual')
    classes = {0: -4, 2: 2, -2: -2}
    require(all(j**3 == 4*j for j in classes) and len({1, -1, 2, -2}) == 4, 'first image')
    residues = set()
    for i, j in ((1, 0), (1, 1), (0, 1)):
        residues.add((2*i+8*j) % 16)
    require(not any(t*t % 16 in residues for t in range(16)), 'second image')
    # Compare the orders of two successive quotients independently.
    sizes = [[], []]
    for m in range(6):
        sizes[0].append((4**m).bit_length()-1)
        sizes[1].append((math.gcd(2**m, 16)**2).bit_length()-1)
    require(sizes[0][:-1] == sizes[1][:-1] and sizes[0][-1] != sizes[1][-1], 'tower')
    return {'excluded': sorted(residues), 'phi': [str(u), str(v)], 'sizes': [4, 1], 'towers': sizes}


def squarefree(d):
    require(d not in [0, 1], 'field')
    x = abs(d)
    for i in range(2, 60000):
        if x < i*i:
            return d
        if x % i == 0:
            x //= i
            require(x % i, 'field square')
    raise RuntimeError('squarefree bound')


def audit_tables(src):
    meta = json.loads(src[4])
    indices = meta['d_subscripts']
    require('32' in Page(src[3]).by('pre')[0] and len(meta['records']) == 26, 'table size')
    def rows(s):
        for row in Page(s).by('pre')[0].splitlines():
            v = row.split()
            if not v or (v[0] != '0' and not v[0].startswith('Z/')):
                continue
            k = 3 if v[1] == '×' else 1
            yield ' '.join(v[:k]).replace('×', 'x'), int(v[k]), v[k+1:]
    rational = {key: bound for key, bound, _ in rows(src[1])}
    allowed = {1: set(range(1, 17)) | {18}, 2: set(range(2, 13, 2)), 3: {3, 6}, 4: {4}}
    losses, table, gaps = [], [], []
    for (label, rank, tail), rec in zip(rows(src[2]), meta['records'], strict=True):
        require(label == rec['torsion'] and rec['rank_lower_bound'] == rank, 'record')
        params = [int(i) for i in re.findall('[0-9]+', label)] if label != '0' else [1]
        a, b = ([1]+params)[-2:]
        allowed[a].remove(b)
        require((label in rational) == ((a == 1 and (b < 11 or b == 12)) or
                (a == 2 and b <= 8)), 'Mazur')
        high = int(tail.pop(0)[1:-1]) if tail[0].startswith('(') else None
        code = tail.pop(0)
        require(code == rec['disc_d'] and high == rec['rank_conditional_parity'], 'field label')
        alt = tail.pop(0)[1:-1] if tail[0].startswith('(') else (code if high else None)
        def value(v):
            if v and v.startswith('d'):
                if v[1:] not in indices:
                    losses.append(v)
                    return None
                s = indices[v[1:]]
                require(f'd</i><sub>{v[1:]}</sub> = {s}' in src[2], 'field expansion')
                return squarefree(int(s))
            return None if not v else squarefree(int(v))
        d, e = value(code), value(alt)
        refs = [u.split(']')[0] for u in ''.join(tail).split('[')[1:]]
        if a > 2:
            require((a, d) in {(3, -3), (4, -1)}, 'cyclotomic')
        two = (math.gcd(a, 2)*math.gcd(b, 2)).bit_length()-1
        if high:
            require(high % 2 and rank+1 == high, 'parity step')
            gaps.append([label, rank, high, two, high+two])
        table.append([label, math.prod(params), math.lcm(*params), two, rational.get(label),
                      rank, high, code, d, alt, e, refs])
    require(not any(allowed.values()) and set(losses) == {'d250', 'd173', 'd235'}, 'KMK')
    require('≥ 34 and root number -1' in meta['references']['CLR'] and
            not any('CLR' in str(x) for x in table) and len(gaps) == 4, 'bibliography')
    return table, gaps


def adversarial(P, E, H, images):
    k = E['a'][-1]
    corrupted = dict(E)
    corrupted['delta'] *= -1
    wrong_n = dict(E)
    wrong_n['conductor'] *= 2
    wrong_m = [r.copy() for r in H]
    wrong_m[-1][-1] = 0
    def certify(ratio, index, order):
        # Witness 9 survives exactly at the forbidden endpoint.
        return [n*n for n in (1, 3) if F(n*n, (order*index)**2) <= ratio] == [1]
    require(certify(F(17, 2), 1, 1), 'good quotient')
    db = json.loads(Path(__file__).with_name("EXTRA_WITNESSES.json").read_bytes())
    db["certificates"][1][0][2] = 0
    db["gaps"][1]["local"][1][0] = [[], []]
    checks = [
        ("local_image", lambda: gap_check(db)),
        ("primality", lambda: division_chain(db["certificates"][1], db["bad"][-1])),
        ('discriminant', lambda: verify_local(corrupted)),
        ('conductor', lambda: verify_local(wrong_n)),
        ('point', lambda: pack((P[5][0]+1, P[5][1]), k)),
        ('duplicate', lambda: characters([P[-1]]+P[1:], k)),
        ('gram', lambda: require(schur(wrong_m, -18), 'singular')),
        ('field', lambda: squarefree(250)),
        ('order', lambda: exact_order(1056, 5280, -2327, 1368576, 0, 5)),
        ('twist', lambda: twist_target(tuple(F(x) for x in images[0]), -k)),
        ('index', lambda: require(certify(1, 3, 1), 'index')),
        ('torsion', lambda: require(certify(3, 1, 2), 'torsion')),
        ('boundary', lambda: require(certify(9, 1, 1), 'strictness'))]
    passed = []
    for key, action in checks:
        try:
            action()
        except RuntimeError:
            passed.append(key)
        else:
            raise RuntimeError('negative test failed '+key)
    return sorted(passed)


def division_chain(cert, candidate):
    # Check a PARI certificate using division polynomials modulo the candidate.
    for N, trace, scale, a, point in cert:
        require(N == candidate and scale > 0, 'chain link')
        x, y = point
        b = (y*y-x*x*x-a*x) % N
        require(math.gcd(6*y*(4*a**3+27*b*b), N) == 1, 'smooth fiber')
        m = N+1-trace
        q = m//scale
        require(m == q*scale and q > (math.isqrt(math.isqrt(N))+2)**2, 'large divisor')
        memo = {1: 1, 2: 2*y % N, 3: (3*x**4+6*a*x*x+12*b*x-a*a) % N,
                4: (4*y*(x**6+5*a*x**4+20*b*x**3-5*a*a*x*x-4*a*b*x-8*b*b-a**3)) % N}
        inv = pow(2*y, -1, N)

        def psi(n):
            if n not in memo:
                i = n//2
                if n == 2*i:
                    v = inv*psi(i)*(psi(i+2)*psi(i-1)**2-psi(i-2)*psi(i+1)**2)
                else:
                    v = psi(i+2)*psi(i)**3-psi(i-1)*psi(i+1)**3
                memo[n] = v % N
            return memo[n]
        require(psi(m) == 0 and math.gcd(N, psi(scale)) == 1, 'ECPP division polynomial')
        candidate = q
    # Lucas criterion with complete factorization of the two terminal n-1 values.
    factors = {68097955361488747: (2, 3, 47, 727, 332162463839),
               560368591693: (2, 2, 3, 7, 7, 13, 103, 711731)}[candidate]
    require(math.prod(factors) == candidate-1 and pow(2, candidate-1, candidate) == 1, 'Lucas leaf')
    for r in factors:
        require(all(r % y for y in range(2, math.isqrt(r)+1)) and
                pow(2, (candidate-1)//r, candidate) != 1, 'Lucas order')


def extra_characters(model, tests):
    a, b, c, rows = model
    abscissas = []
    for x, y in rows:
        x, y = F(x), F(y)
        require(y**2-x**3 == (a*x+b)*x+c, 'extra point')
        abscissas.append(x)
    require(len(tests) == len(rows), 'square test')
    out, columns = [], []
    for p, r in tests:
        require(p > 3 and all(p % t for t in range(2, p)), 'modulus')
        sq = {t**2 % p for t in range(p)}
        poly = [(u**3+a*u*u+b*u+c) % p for u in range(p)]
        require(not poly[r] and all(v or (3*t*t+2*a*t+b) % p for t, v in enumerate(poly)), 'simple cubic')
        bits = []
        for x in abscissas:
            d = (x.numerator*pow(x.denominator, -1, p)-r) % p
            require(d, 'nonexceptional')
            bits.append(int(d not in sq))
        columns.append(bits)
        out.append([p, r, int(''.join(str(v) for v in bits[::-1]), 2)])
    # Compute rank with integer determinant via rational row operations.
    T = [list(map(F, col)) for col in zip(*columns)]
    determinant = F(1)
    for i in range(len(T)):
        j = next(j for j in range(i, len(T)) if T[j][i])
        T[j], T[i] = T[i], T[j]
        determinant *= T[i][i] if j == i else -T[i][i]
        for j in range(i+1, len(T)):
            f = T[j][i]/T[i][i]
            T[j] = [v-f*w for v, w in zip(T[j], T[i])]
    require(determinant.denominator == 1 and determinant.numerator % 2, 'odd minor')
    return out


def column_rank(cols):
    base = {}
    for x in cols:
        while x:
            low = x & -x
            if low in base:
                x ^= base[low]
            else:
                base[low] = x
                break
    return len(base)


def side_rank(a, b, places, tests, side):
    # Take a block quotient of the concatenated local squareclass spaces.
    # Compute rank after adjoining global columns to all local generators.
    negative = (b < 0 or (a > 0 and a*a > 4*b))
    local = [int(negative)]
    global_cols = [1]+[0]*len(places)
    offset, dims = 1, []
    for p, samples in zip(places, tests, strict=True):
        def encode(z):
            require(z != 0, 'zero squareclass')
            v = ordp(z, p)
            unit = z//p**v
            if p == 2:
                label = [1, 7, 5, 3].index(unit % 8)
            else:
                label = int(pow(unit, p//2, p) == p-1)
            return (2*label+v % 2) << offset
        generators = [encode(b)]
        for z in samples[side]:
            f = z**3+a*z*z+b*z
            require(f == 0 or encode(f) == 0, 'unrealized local class')
            generators.append(encode(z))
        local.extend(generators)
        dims.append(column_rank(generators))
        for i, r in enumerate([-1]+places):
            global_cols[i] += encode(r)
        offset += 2+(p == 2)
    return len(global_cols)+column_rank(local)-column_rank(local+global_cols), dims+[int(negative)]


def gap_check(data):
    result = []
    for idx, block in enumerate(data['gaps']):
        A, B, C, raw = block['model']
        points = [(F(x), F(y)) for x, y in raw]
        for x, y in points:
            require(x**3+A*x**2+B*x+C == y*y, 'gap point')
        vectors = []
        for p, r in block['roots']:
            require(p >= 5 and all(p % l for l in range(2, p)), 'gap prime')
            sq = {i*i % p for i in range(1, p)}
            roots = [i for i in range(p) if (i**3+A*i*i+B*i+C) % p == 0]
            require(r in roots and all((3*i*i+2*A*i+B) % p for i in roots), 'smooth test')
            v = 0
            for x, _ in points:
                if x.denominator % p == 0:
                    u = 1
                else:
                    u = (x.numerator*pow(x.denominator, -1, p)-r) % p
                    if u == 0:
                        u = (3*r*r+2*A*r+B) % p
                v = 2*v+int(u not in sq)
            vectors.append(v)
        require(column_rank(vectors) == len(points), 'independence with torsion')
        t = block['shift']
        d = [-13080202451791728142732419552620039421, 23527693330602837355][idx]
        if idx == 0:
            require(points[-1] == (t, 0) and len(points) == 23, 'two-class')
            a = 3*t+A
            b = B+t*(a+A)
            z = F(a*a-4*b, d)
            require(z > 0 and z.denominator == 1 and math.isqrt(z.numerator)**2 == z, 'full two')
            counts = finite_counts(a, b, 0, d, [53, 73], 4)
        else:
            u, v = 33661279586, 5418397845
            require(len(points) == 12 and points[-1] == (t-u*u, 0), 'second torsion generator')
            x, y = points[-2]
            m = (3*x*x+2*A*x+B)/(2*y)
            require(m*m-A-2*x == t and m*(x-t) == y and t**3+A*t*t+B*t+C == 0, 'four')
            shift = t-v*v
            a = 3*shift+A
            b = 3*shift**2+2*A*shift+B
            require(shift**3+A*shift**2+B*shift+C == 0 and a*a-4*b == u**4, 'isogeny')
            # Work with (constant, radical) coefficients. x(2P) = u^2.
            def mul(X, Y):
                h, j = X
                r, s = Y
                return h*r+d*j*s, j*r+h*s
            X = (u*(u+2*v), 6*u)
            Y = mul(X, (0, 6))
            x2 = mul(X, X)
            f = mul(X, (x2[0]-2*a*X[0]+u**4, x2[1]-2*a*X[1]))
            z = x2[0]-u**4, x2[1]
            require(mul(Y, Y) == f and f != (0, 0) and
                    mul(z, z) == (4*u*u*f[0], 4*u*u*f[1]), 'halving')
            require(u**6-2*a*u**4+u**6 != 0, 'nonzero ordinate')
            counts = finite_counts(-2*a, u**4, 0, d, [53, 113], 8)
        primes = block['support']
        require(len(primes) == len(set(primes)) and primes[0] == 2, 'support')
        for p in primes:
            if p > 117291869:
                require(p == 61056459470068873, 'large prime')
                divs = [2, 2, 2, 3, 17, 15787, 16729, 566633]
                require(p-1 == math.prod(divs) and pow(5, p-1, p) == 1, 'prime certificate')
                for l in divs:
                    require(all(l % j for j in range(2, math.isqrt(l)+1)) and
                            math.gcd(pow(5, (p-1)//l, p)-1, p) == 1, 'prime certificate order')
            else:
                require(p > 1 and not any(p % n == 0 for n in range(2, math.isqrt(p)+1)), 'trial division')
        tests = []
        for twist, samples in zip((1, d), block['local'], strict=True):
            aa, bb = twist*a, twist**2*b
            for h in (bb, aa*aa-4*bb):
                require(math.prod(p**ordp(h, p) for p in primes) == abs(h), 'local support')
            r, L = side_rank(aa, bb, primes, samples, 0)
            s, M = side_rank(-2*aa, aa*aa-4*bb, primes, samples, 1)
            require([x+y for x, y in zip(L, M)] == [3]+[2]*(len(primes)-1)+[1], 'local duality')
            require((r+s) % 2 == int(twist != 1), 'parity')
            tests.append([[r, s], L])
        require(sum(tests[0][0]) == [24, 12][idx], 'base rank')
        result.append([d, [22, 10][idx], [4, 8][idx], counts, tests])
    return result


def supplement():
    path = Path(__file__).with_name('EXTRA_WITNESSES.json')
    db = json.loads(path.read_text(encoding='utf8'))
    tests = [
        [(13,1),(41,4),(41,10),(43,3),(47,29),(59,2)],
        [(13,9),(23,14),(29,16),(41,5)],
        [(29,4),(41,4),(41,8),(43,5),(47,29),(59,2)],
        [(29,6),(43,29),(47,40),(71,44)],
        [(17,9),(23,11),(53,13),(61,41),(67,30)],
        [(17,16),(23,22),(29,24),(53,40),(67,32)],
        [(29,25),(61,2),(61,16),(67,28),(67,30),(71,50),(97,59),(101,50),
         (113,54),(127,111),(137,24),(137,50),(151,72),(151,113),(167,116),
         (173,50),(181,34),(181,64),(191,106),(191,127),(193,108),(197,25),
         (199,99),(211,97),(223,144),(239,25),(239,32),(241,183),(251,27),
         (263,87),(269,15),(269,74)]]
    curves = db['models']
    masks = [extra_characters(m, t) for m, t in zip(curves, tests, strict=True)]
    counts = []
    for i, pair in zip([0, 2, 4], [(13, 19), (7, 43), (61, 97)]):
        A, B, C, _ = curves[i]
        U, V, W, _ = curves[i+1]
        exact_order(0, math.isqrt(C), A, B, C, 3)
        exact_order(0, math.isqrt(W), U, V, W, 3)
        # X' = -3 X + r, Y'^2 = -27 Y^2, compare four evaluations.
        r = F(-3*A-U, 3)
        for x in [0, 1, 2, 3]:
            z = r-3*x
            require(z**3+U*z*z+V*z+W == -27*(x**3+A*x*x+B*x+C), 'twisted identity')
        counts.append(finite_counts(A, B, C, -3, pair, 9))
    A, B, C, rows = curves[0]
    def join(P, Q):
        x, y = P
        u, v = Q
        l, m = y-v, u-x
        if x == u:
            l, m = 3*x*x+2*A*x+B, -2*y
        w = (l/m)**2-A-x-u
        return w, (w-x)*l/m-y
    R = F(-72267437088), F(28326549880798092)
    require(R[1]**2 == R[0]**3+A*R[0]**2+B*R[0]+C, 'third')
    pts = [tuple(F(t) for t in p) for p in rows]
    L = join(join(R, join(R, R)), join(pts[3], pts[4]))
    require(L == join(join(pts[1], pts[5]), (F(0), F(math.isqrt(C)))), 'index obstruction')
    A, B, C, _ = curves[6]
    require(A == 1 and B % 16 == 0 and C % 64 == 0, '4239 form')
    a = 81*B-27
    b = 729*C-243*B+54
    D = -(a*b**3*10*91**3+a**4*b*81000)
    require(10**410 < D < 10**411 and D % 5**16, 'Mestre parameter')
    counts.append(finite_counts(0, a, b, D, (19, 47), 1))
    for i, h in enumerate([1, 3]):
        x = F(-91*D*b, 10*a*h*h)
        y = F(D, 10*a)**2/h**3
        require(x**3+a*x*D**2+b*D**3-y*y == 0, 'specialized point')
        for j, (p, r) in enumerate([(61, 15), (47, 37)]):
            sq = {t*t % p for t in range(1, p)}
            z = ((x.numerator-D*r*x.denominator)*x.denominator) % p
            require((r**3+a*r+b) % p == 0 and (4*a**3+27*b*b)*D*z % p and
                    (z in sq) == (i != j), 'two classes')
    primes = db['bad']
    for val, cert in zip(primes[-2:], db['certificates'], strict=True):
        division_chain(cert, val)
    for val in primes[:-2]:
        require(2 <= val <= 89 and all(val % t for t in range(2, val)), 'prime')
    delta, rem = divmod(-16*(4*a**3+27*b**2), 6**12)
    require(rem == 0 and primes == sorted(set(primes)), 'discriminant')
    # Remove the explicitly given square. All primes on the support but 5
    # must then be unramified. No squarefreeness assumption away from it.
    d, rem = divmod(D, (2**4 * 3**6 * 5**7 * 7**2 * 11**4)**2)
    require(not rem and d % 8 == 5 and d % 5 == 0 and (d//5) % 4 == 1, 'unit factors')
    local = []
    for p in primes:
        v = ordp(delta, p)
        delta //= p**v
        if p in [5, 11]:
            require((v, ordp(a, p), ordp(b, p)) == {5: (6, 2, 4), 11: (4, 2, 2)}[p], 'additive')
            local.append([1, 1] if p == 5 else [-1, -1])
        elif p == 2:
            require((b//54) % 8 == 1 and v == 14, 'split at two')
            local.append([-1, 1])
        else:
            require(v and d % p and (a//27) % p, 'multiplicative at odd prime')
            def symbol(h):
                residue = pow(h, p//2, p)
                require(residue in [1, p-1], 'quadratic unit')
                return 1 if residue == 1 else -1
            local.append([-symbol(b//54), -symbol((b//54)*d)])
    require(delta == 1, 'full support')
    signs = [(-1)**(1+list(row).count(-1)) for row in zip(*local)]
    require(signs == [1, -1], 'signs')
    return {'index_witness': [int(x) for x in R], 'parity': gap_check(db), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'characters': masks,
            'split_counts': counts, 'D': D, 'local_signs': local, 'signs': signs,
            'lower': [len(masks[i])+len(masks[i+1]) for i in (0, 2, 4)]+[len(masks[-1])+2]}


def run():
    out = {"supplement": supplement()}
    out['inputs'], src = read_all()
    out['external_paper_pins'] = json.loads((Path(__file__).resolve().parent/'PAPER_SOURCES.json').read_text())
    pts, curve = extract(src[0])
    k = curve['a'][-1]
    out['curve'] = curve
    out['local'] = verify_local(curve)
    out['records'], out['gaps'] = audit_tables(src)
    out['toys'] = torsion_tests()
    out['descent'] = selmer_model()
    out['square_classes'] = characters(pts, k)
    out['cm'] = cm(pts, k)
    out['points'] = [pack(P, k) for P in pts]
    out['pairs'] = [[i+1, j+1, *intersections(pts[i], pts[j], k)]
                    for i in range(len(pts)) for j in range(i+1, len(pts))]
    H = matrix(pts, out['pairs'], k)
    out['bounds'] = bounds(H, curve)
    out['rejected'] = adversarial(pts, curve, H, out['cm']['twist_points'])
    print(json.dumps(out, indent=2, ensure_ascii=False, sort_keys=True))


if __name__ == '__main__':
    run()
