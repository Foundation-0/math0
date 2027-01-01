#!/usr/bin/env python3
"""Independent oracle: the periodic states themselves.

No digit words, no zeta function, no determinants.  For a Pisot unit beta and
a modulus q this program lists every periodic state of the greedy map in
q^{-1}Z[beta] n [0,1) by following orbits, and reads all counts off that list:

  P(q)      number of periodic states
  m_c       number of periodic states in the residue class c
  F_q(n)    states fixed by the n-th iterate
  K(q,n)    residue classes fixed by multiplication by beta^n

It then compares with the "spectral" section of CERTIFICATES.json written by
the primary engine: whenever K(q,n) equals |N(beta^n - 1)| the whole group
R/(beta^n - 1) is visible at level q, and F_q(n) must equal the digit-series
count a_n.  Exact integer arithmetic, Python standard library only.

Usage:  independent_oracle.py [--seal]
"""
import json
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'CERTIFICATES.json')
T = 10 ** 170          # scale of the root enclosure
NMAX = 24

# (label, c_0..c_{d-1}, moduli).  Labels match the primary engine.
PLAN = [
    ('metallic m=1', (1, 1), list(range(1, 17)) + [18, 24]),
    ('metallic m=2', (1, 2), list(range(1, 13))),
    ('metallic m=3', (1, 3), list(range(1, 11))),
    ('metallic m=4', (1, 4), list(range(1, 11))),
    ('norm+1 m=3', (-1, 3), list(range(1, 13))),
    ('norm+1 m=4', (-1, 4), list(range(1, 11))),
    ('norm+1 m=5', (-1, 5), list(range(1, 9))),
    ('tribonacci', (1, 1, 1), list(range(1, 17)) + [22, 28]),
    ('plastic x^3=x+1', (1, 1, 0), list(range(1, 13)) + [19]),
    ('x^3=x^2+1', (1, 0, 1), list(range(1, 12))),
    ('x^3=3x^2-1', (-1, 0, 3), list(range(1, 9))),
    ('x^3=2x^2+x-1', (-1, 1, 2), list(range(1, 9)) + [13]),
    ('x^3=2x^2+1', (1, 0, 2), list(range(1, 7))),
    ('x^3=x^2+2x+1', (1, 2, 1), list(range(1, 7))),
    ('x^3=2x^2+x+1', (1, 1, 2), list(range(1, 7))),
    ('tetranacci', (1, 1, 1, 1), list(range(1, 6))),
    ('x^4=x^3+1', (1, 0, 0, 1), list(range(1, 6))),
]


class Reject(Exception):
    pass


def need(cond, what):
    if not cond:
        raise Reject(what)


class Unit:
    """Arithmetic in Z[beta] by Horner evaluation on a decimal enclosure."""

    def __init__(self, c):
        self.c, self.d = c, len(c)
        need(abs(c[0]) == 1, 'unit expected')

        def f_scaled(x):      # T^d f(x/T) by Horner
            acc = 1
            for i in range(self.d - 1, -1, -1):
                acc = acc * x - c[i] * T ** (self.d - i)
            return acc
        a, b = T, (2 + max(abs(x) for x in c)) * T
        need(f_scaled(a) < 0 < f_scaled(b), 'root bracket')
        while b - a > 1:
            h = (a + b) >> 1
            if f_scaled(h) < 0:
                a = h
            else:
                b = h
        self.r = a                      # r/T <= beta <= (r+1)/T

    def times_beta(self, v):
        top = v[-1]
        return (self.c[0] * top,) + tuple(v[i - 1] + self.c[i] * top
                                          for i in range(1, self.d))

    def bounds(self, v):
        """Integer interval containing T * v(beta)."""
        lo = hi = v[-1] * T
        for coeff in reversed(v[:-1]):
            cand = (lo * self.r, lo * (self.r + 1), hi * self.r, hi * (self.r + 1))
            lo = min(cand) // T + coeff * T
            hi = -(-max(cand) // T) + coeff * T
        return lo, hi

    def integer_part(self, v, q):
        if all(t == 0 for t in v[1:]):
            return v[0] // q
        lo, hi = self.bounds(v)
        k = lo // (q * T)
        need(k == hi // (q * T), 'ambiguous floor')
        return k

    def greedy(self, v, q):
        w = self.times_beta(v)
        k = self.integer_part(w, q)
        return (w[0] - k * q,) + w[1:]

    def coefficient_bounds(self):
        """Integers Y_i with |y_i| <= Y_i for the nonconstant coefficients y of
        every periodic state and of every difference of two periodic states.

        y' = A y + e_1 x with |x| < 1, so |y_i| <= sum_k |(A^k e_1)_i|.  The
        sum is bounded by K explicit terms plus a geometric tail."""
        m = self.d - 1
        pw = [(T, T)]
        for _ in range(m):
            lo, hi = pw[-1]
            pw.append((lo * self.r // T, -(-hi * (self.r + 1) // T)))

        def apply(col):
            last = col[-1]
            c1 = self.c[1]
            lo = min(c1 * last[0], c1 * last[1])
            hi = max(c1 * last[0], c1 * last[1])
            for i in range(m):
                cand = [x * y for x in col[i] for y in pw[i + 1]]
                lo -= -(-max(cand) // T)
                hi -= min(cand) // T
            out = [(lo, hi)]
            for i in range(1, m):
                ci = self.c[i + 1]
                out.append((col[i - 1][0] + min(ci * last[0], ci * last[1]),
                            col[i - 1][1] + max(ci * last[0], ci * last[1])))
            return out
        cols = [[(T * (i == j), T * (i == j)) for i in range(m)] for j in range(m)]
        total = [0] * m
        for K in range(1, 6001):
            total = [s + max(-lo, hi) for s, (lo, hi) in zip(total, cols[0])]
            cols = [apply(col) for col in cols]
            r = max(sum(max(-cols[j][i][0], cols[j][i][1]) for j in range(m))
                    for i in range(m))
            if 1000 * r < T:
                # sum_{k>=K} |A^k e_1|_i <= r/(1-r) * max(total)
                tail = -(-max(total) * r // (T - r))
                return [(s + tail) // T + 1 for s in total]
        raise Reject('no contraction')


def persistent_gaps(u, Y, digit_max):
    """All g in Z[beta], 0 < |g| < 1, coefficient bounds Y, lying on a two-sided
    infinite path of g -> beta g - e (integer e).  Contains every difference
    of two periodic states in one residue class."""
    G = set()
    for tail in product(*(range(-y, y + 1) for y in Y)):
        if not any(tail):
            continue
        k = u.integer_part((0,) + tail, 1)
        G.add((-k,) + tail)
        G.add((-k - 1,) + tail)

    def successors(g):
        w = u.times_beta(g)
        k = u.integer_part(w, 1)
        return [z for z in ((w[0] - k,) + w[1:], (w[0] - k - 1,) + w[1:])
                if any(z[1:])]
    while True:
        succ = {g: [h for h in successors(g) if h in G] for g in G}
        targets = {h for hs in succ.values() for h in hs}
        keep = {g for g in G if succ[g] and g in targets}
        if keep == G:
            break
        G = keep
    for g in G:          # the digit difference is bounded by the alphabet
        w = u.times_beta(g)
        need(abs(u.integer_part(w, 1)) <= digit_max + 1, 'gap digit range')
    return G


def census(u, q, G):
    d = u.d
    done = set()
    states = {}              # periodic state -> successor
    fibre_sizes = {}         # class -> m_c
    class_cycles = {}
    for cls in product(range(q), repeat=d):
        if cls in done:
            continue
        L, w = 0, cls
        while w not in done:
            done.add(w)
            w = tuple(t % q for t in u.times_beta(w))
            L += 1
        need(w == cls, 'residue action is a permutation')
        class_cycles[L] = class_cycles.get(L, 0) + 1
        # one periodic state above cls
        x = (cls[0] - q * u.integer_part(cls, q),) + cls[1:]
        seen = set()
        while x not in seen:
            seen.add(x)
            for _ in range(L):
                x = u.greedy(x, q)
        # all candidates in the same class, then the stable image under T^L
        S = {x}
        for g in G:
            y = tuple(a + q * b for a, b in zip(x, g))
            if u.integer_part(y, q) == 0:
                S.add(y)
        while True:
            image = set()
            for y in S:
                for _ in range(L):
                    y = u.greedy(y, q)
                image.add(y)
            if image == S:
                break
            S = image
        need(S, 'every class has a periodic state')
        layer, w = S, cls
        for _ in range(L):
            fibre_sizes[w] = len(layer)
            nxt = set()
            for y in layer:
                z = u.greedy(y, q)
                states[y] = z
                nxt.add(z)
            need(len(nxt) == len(layer), 'greedy map is injective on periodic states')
            layer, w = nxt, tuple(t % q for t in u.times_beta(w))
        need(layer == S, 'fibre returns')
    need(len(fibre_sizes) == q ** d, 'all classes visited')
    need(set(states.values()) == set(states), 'permutation of periodic states')
    state_cycles, mark = {}, set()
    for s in states:
        if s in mark:
            continue
        n, t = 0, s
        while t not in mark:
            mark.add(t)
            t = states[t]
            n += 1
        state_cycles[n] = state_cycles.get(n, 0) + 1
    # primitive defect by exact additive order of the class
    from math import gcd
    prim = {}
    for cls, m in fibre_sizes.items():
        g = q
        for t in cls:
            g = gcd(g, t)
        prim[q // g] = prim.get(q // g, 0) + m - 1
    hist = {}
    for m in fibre_sizes.values():
        hist[m] = hist.get(m, 0) + 1
    return {
        'P': len(states),
        'fibres': sorted(hist.items()),
        'state_cycles': sorted(state_cycles.items()),
        'class_cycles': sorted(class_cycles.items()),
        'primitive_defect': sorted((k, v) for k, v in prim.items() if v),
    }


def fixed(cycles, n):
    return sum(L * k for L, k in cycles if n % L == 0)


def cross_checks(label, c, rows, spectral):
    """Compare orbit counts with the primary engine's series."""
    d = len(c)
    spec = next(r for r in spectral if r['label'] == label)
    need(spec['c'] == list(c), 'same polynomial in both engines')
    saturated = 0
    prim_all = {}
    for q, row in rows.items():
        q = int(q)
        delta = row['P'] - q ** d
        need(delta >= 0 and delta == sum((m - 1) * k for m, k in row['fibres']),
             'defect is the fibre excess')
        for n in range(1, NMAX + 1):
            F, K = fixed(row['state_cycles'], n), fixed(row['class_cycles'], n)
            need(abs(F - K) <= delta, 'return defect bounded by total defect')
            if K == spec['norm'][n - 1]:          # R/(beta^n - 1) fully visible
                saturated += 1
                need(F == spec['fixed'][n - 1], 'saturated return count is a_n')
                need(delta >= abs(spec['E'][n - 1]), 'defect bound of Theorem 4')
            if d == 2 and c[0] == 1:
                need(F == K and delta == 0, 'metallic clock is exact')
            if d == 2 and c[0] == -1:
                need(F == K + 1 and delta == 1, 'norm +1 clock has one extra state')
        for q0, v in row['primitive_defect']:
            need(prim_all.setdefault(q0, v) == v, 'primitive defect independent of q')
        need(all(q % q0 == 0 for q0, _ in row['primitive_defect']), 'orders divide q')
    # Delta(q) = sum over divisors of the primitive defects
    for q, row in rows.items():
        q = int(q)
        if all(str(e) in rows for e in range(1, q + 1) if q % e == 0):
            need(row['P'] - q ** d == sum(v for e, v in prim_all.items() if q % e == 0),
                 'divisor sum of primitive defects')
    return saturated


def witnesses(section):
    """The explicit examples quoted in Sections 6 and 7 of the manuscript."""
    def orbit(u, x, q):
        out, y = [x], u.greedy(x, q)
        while y != x:
            out.append(y)
            y = u.greedy(y, q)
            need(len(out) < 10 ** 4, 'witness orbit closes')
        return out

    # 7.1  norm -1 cubic with two fixed states in Z[beta]
    u = Unit((-1, 0, 3))
    need(u.integer_part((-2, -2, 1), 1) == 0 and orbit(u, (-2, -2, 1), 1) == [(-2, -2, 1)],
         'beta^2 - 2 beta - 2 is a fixed state')
    # 7.3  plastic clock: two states of one class, exchanged by T^4
    u = Unit((1, 1, 0))
    x, y = (1, -1, 2), (1, 4, -3)
    ox = orbit(u, x, 5)
    need(len(ox) == 8 and ox[4] == y and all((a - b) % 5 == 0 for a, b in zip(x, y)),
         'plastic period doubling at q = 5')
    cls, w = tuple(t % 5 for t in x), tuple(t % 5 for t in x)
    for _ in range(4):
        w = tuple(t % 5 for t in u.times_beta(w))
    need(w == cls, 'the class has period dividing 4')
    # 7.3  Tribonacci: a class fixed by beta carrying a 3-cycle
    u = Unit((1, 1, 1))
    o = orbit(u, (-3, 0, 1), 2)
    need(o == [(-3, 0, 1), (1, -2, 1), (1, 2, -1)] and
         len({tuple(t % 2 for t in v) for v in o}) == 1, 'Tribonacci 3-cycle in one class')

    def delta(label, q):
        d = len(next(c for l, c, _ in PLAN if l == label))
        return section[label]['census'][str(q)]['P'] - q ** d

    def prim(label, q):
        return dict(map(tuple, section[label]['census'][str(q)]['primitive_defect']))
    # 7.5 and 7.6  primitive defects away from the discriminant
    need(prim('plastic x^3=x+1', 12) == {3: 13, 4: 14} and
         prim('plastic x^3=x+1', 5) == {5: 4} and prim('plastic x^3=x+1', 19) == {19: 9},
         'plastic primitive defects')
    need(prim('tribonacci', 14) == {2: 2, 14: 6} and prim('tribonacci', 11) == {11: 10},
         'Tribonacci primitive defects')
    # 7.7 and the table of Section 6: (label, q, Delta)
    for label, q, value in (
            ('x^3=2x^2+x-1', 13, 170), ('x^3=x^2+1', 9, 58), ('x^4=x^3+1', 4, 155),
            ('x^3=3x^2-1', 1, 1), ('tribonacci', 2, 2), ('tribonacci', 4, 6),
            ('tribonacci', 14, 8), ('tribonacci', 22, 42), ('plastic x^3=x+1', 5, 4),
            ('plastic x^3=x+1', 19, 9), ('plastic x^3=x+1', 3, 13),
            ('plastic x^3=x+1', 4, 14), ('x^3=x^2+1', 11, 5), ('x^3=x^2+1', 2, 7),
            ('x^3=3x^2-1', 3, 5), ('tetranacci', 3, 8), ('x^4=x^3+1', 1, 5)):
        need(delta(label, q) == value, 'defect %s at q=%d' % (label, q))
    # defects of the open PRs #567 and #576, recomputed here
    need([delta('tribonacci', q) for q in range(1, 17)] ==
         [0, 2, 0, 6, 0, 2, 0, 6, 0, 2, 10, 6, 0, 8, 0, 6], 'Tribonacci defects q <= 16')
    need([delta('tetranacci', q) for q in range(1, 6)] == [0, 10, 8, 30, 0],
         'Tetranacci defects q <= 5')


def main():
    seal = '--seal' in sys.argv[1:]
    with open(CERT) as fh:
        cert = json.load(fh)
    section, total_sat = {}, 0
    for label, c, moduli in PLAN:
        u = Unit(c)
        Y = u.coefficient_bounds()
        digit_max = u.integer_part(u.times_beta((1,) + (0,) * (u.d - 1)), 1)
        G = persistent_gaps(u, Y, digit_max)
        rows = {str(q): census(u, q, G) for q in moduli}
        rows = json.loads(json.dumps(rows))
        sat = cross_checks(label, c, rows, cert['spectral'])
        total_sat += sat
        section[label] = {'bounds': Y, 'positive_gaps': len(G) // 2, 'census': rows}
        line = ' '.join('%s:%d' % (q, rows[q]['P'] - int(q) ** u.d) for q in rows)
        print('%-16s Y=%s gaps=%d saturated=%d  Delta(q): %s' % (
            label, Y, len(G) // 2, sat, line))
    witnesses(section)
    if seal:
        cert['census'] = section
        with open(CERT, 'w') as fh:
            json.dump(cert, fh, indent=0, sort_keys=True, separators=(',', ':'))
            fh.write('\n')
    else:
        need(cert.get('census') == section, 'certificate differs from recomputation')
    print('PASS oracle: %d bases, %d saturated (q, n) pairs' % (len(PLAN), total_sat))


if __name__ == '__main__':
    try:
        main()
    except Reject as exc:
        print('REJECT:', exc)
        sys.exit(10)
