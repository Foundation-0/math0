#!/usr/bin/env python3
"""Primary engine: digit series, exterior powers and digit words.

Exact integer arithmetic, Python standard library only.  For every base in
BASES this program

  1. isolates the dominant root and certifies the Pisot property,
  2. computes the quasi-greedy expansion of 1 and its eventual period,
  3. counts the points fixed by the n-th greedy iterate in three ways
     (digit series, power sums of the Parry polynomial, every digit word),
  4. computes |N(beta^n - 1)| in two ways (determinant, exterior powers),
  5. checks the closed rational form of the defect zeta function,
  6. sorts the fixed points of T^n into residue classes of R/(beta^n - 1).

Usage:  verify_lefschetz_defect.py [--seal]
  --seal  rewrites the "spectral" section of CERTIFICATES.json
Without --seal the recomputed section must equal the stored one.
"""
import json
import os
import sys
from itertools import combinations, product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(HERE, 'CERTIFICATES.json')
PREC = 512          # bits of the root enclosure
NMAX = 24           # ages checked at the series level
WORD_BUDGET = 70000  # digit words enumerated per age

# beta^d = c_0 + c_1 beta + ... + c_{d-1} beta^{d-1}; tuples list c_0..c_{d-1}
BASES = [
    ('integer 2', (2,)), ('integer 3', (3,)), ('integer 10', (10,)),
    ('metallic m=1', (1, 1)), ('metallic m=2', (1, 2)), ('metallic m=3', (1, 3)),
    ('metallic m=4', (1, 4)), ('metallic m=5', (1, 5)), ('metallic m=6', (1, 6)),
    ('norm+1 m=3', (-1, 3)), ('norm+1 m=4', (-1, 4)), ('norm+1 m=5', (-1, 5)),
    ('norm+1 m=6', (-1, 6)),
    ('nonunit x^2=2x+2', (2, 2)), ('nonunit x^2=4x-2', (-2, 4)),
    ('tribonacci', (1, 1, 1)), ('plastic x^3=x+1', (1, 1, 0)),
    ('x^3=x^2+1', (1, 0, 1)), ('x^3=3x^2-1', (-1, 0, 3)),
    ('x^3=2x^2+x-1', (-1, 1, 2)), ('x^3=2x^2+1', (1, 0, 2)),
    ('x^3=x^2+2x+1', (1, 2, 1)), ('x^3=2x^2+x+1', (1, 1, 2)),
    ('nonunit x^3=2x^2+2', (2, 0, 2)),
    ('tetranacci', (1, 1, 1, 1)), ('x^4=x^3+1', (1, 0, 0, 1)),
    ('x^4=2x^3+1', (1, 0, 0, 2)),
    ('pentanacci', (1, 1, 1, 1, 1)), ('hexanacci', (1, 1, 1, 1, 1, 1)),
]


class Reject(Exception):
    pass


def check(cond, what):
    if not cond:
        raise Reject(what)


# ------------------------------------------------------------ the number field
class Base:
    def __init__(self, c):
        self.c, self.d = tuple(c), len(c)
        d, S = self.d, 1 << PREC
        self.S = S

        def f(x):   # S^d f(x/S), f = X^d - sum c_i X^i
            return x ** d - sum(ci * x ** i * S ** (d - i) for i, ci in enumerate(c))
        lo, hi = S, (2 + max(map(abs, c))) * S
        check(f(lo) < 0 < f(hi), 'no sign change on (1, bound)')
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if f(mid) < 0:
                lo = mid
            else:
                hi = mid
        # lo/S <= beta <= (lo+1)/S
        self.wl = [S] + [lo ** i // S ** (i - 1) for i in range(1, d)]
        self.wu = [S] + [-(-(lo + 1) ** i // S ** (i - 1)) for i in range(1, d)]
        self.digit_max = None     # largest greedy digit, set from the expansion of 1

    def mul(self, a):
        """Coefficients of beta * a."""
        t = a[-1]
        return (self.c[0] * t,) + tuple(a[i - 1] + self.c[i] * t for i in range(1, self.d))

    def enclose(self, a):
        lo = hi = 0
        for x, l, u in zip(a, self.wl, self.wu):
            lo += x * (l if x >= 0 else u)
            hi += x * (u if x >= 0 else l)
        return lo, hi

    def floor(self, a, q):
        """floor(a(beta)/q).  A power-basis vector with zero tail is an integer;
        any other value is irrational (degree d) and the enclosure decides."""
        if not any(a[1:]):
            return a[0] // q
        lo, hi = self.enclose(a)
        k = lo // (q * self.S)
        check(hi // (q * self.S) == k, 'enclosure too coarse')
        return k

    def step(self, a, q):
        y = self.mul(a)
        k = self.floor(y, q)
        return (y[0] - q * k,) + y[1:], k


def pisot_certificate(b):
    """Rigorous proof that every other root of f lies in the open unit disc.

    In the coordinates (value x, nonconstant coefficients y) the map beta*
    acts on y by y' = A y + e_1 x with A independent of the digit.  The
    eigenvalues of A are the other roots.  We bound ||A^K||_inf < 1 with
    outward-rounded integer intervals."""
    d, S = b.d, b.S
    if d == 1:
        return 0
    m = d - 1

    def imul(p, q):
        v = (p[0] * q[0], p[0] * q[1], p[1] * q[0], p[1] * q[1])
        return min(v) // S, -(-max(v) // S)

    def apply(col):
        last = col[-1]
        lo = b.c[1] * last[0] if b.c[1] >= 0 else b.c[1] * last[1]
        hi = b.c[1] * last[1] if b.c[1] >= 0 else b.c[1] * last[0]
        for i in range(m):
            pl, ph = imul(col[i], (b.wl[i + 1], b.wu[i + 1]))
            lo -= ph
            hi -= pl
        out = [(lo, hi)]
        for i in range(1, m):
            ci = b.c[i + 1]
            out.append((col[i - 1][0] + (ci * last[0] if ci >= 0 else ci * last[1]),
                        col[i - 1][1] + (ci * last[1] if ci >= 0 else ci * last[0])))
        return out
    cols = [[(S * (i == j), S * (i == j)) for i in range(m)] for j in range(m)]
    for K in range(1, 4001):
        cols = [apply(col) for col in cols]
        r = max(sum(max(-cols[j][i][0], cols[j][i][1]) for j in range(m)) for i in range(m))
        if 4 * r < S:
            return K
    raise Reject('no contraction found: not certified Pisot')


# ----------------------------------------------------- quasi-greedy expansion
def quasi_greedy(b):
    """Digits of the quasi-greedy expansion of 1: preperiod and period."""
    a = (1,) + (0,) * (b.d - 1)
    seen, digits = {}, []
    while a not in seen:
        seen[a] = len(digits)
        y = b.mul(a)
        k = y[0] - 1 if not any(y[1:]) else b.floor(y, 1)
        digits.append(k)
        a = (y[0] - k,) + y[1:]
        check(len(digits) < 5000, 'expansion of 1 not periodic in range')
    pre = seen[a]
    return digits, pre, len(digits) - pre


def digit_at(digits, pre, per, j):   # j >= 1
    return digits[j - 1] if j <= pre + per else digits[pre + (j - 1 - pre) % per]


# ------------------------------------------------------------ polynomials
def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def ptrim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def pdiv_exact(num, den):
    """Ascending coefficients, den[0] = 1: return num/den or reject."""
    num, out = list(num), []
    for i in range(len(num) - len(den) + 1):
        t = num[i]
        out.append(t)
        for j, y in enumerate(den):
            num[i + j] -= t * y
    check(not any(num), 'polynomial division not exact')
    return ptrim(out) if out else [0]


def log_derivative(p, n):
    """Coefficients 1..n of -z p'(z)/p(z) for p(0) = 1: power sums of the
    reciprocal roots of p."""
    out = []
    for k in range(1, n + 1):
        s = -k * (p[k] if k < len(p) else 0)
        for j in range(1, k):
            if j < len(p):
                s -= p[j] * out[k - j - 1]
        out.append(s)
    return out


# ------------------------------------------------------------ matrices
def matmul(A, B):
    cols = list(zip(*B))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in A]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def det(A):
    """Bareiss fraction-free elimination."""
    A = [list(r) for r in A]
    n, sign, prev = len(A), 1, 1
    for i in range(n - 1):
        if A[i][i] == 0:
            p = next((r for r in range(i + 1, n) if A[r][i]), None)
            if p is None:
                return 0
            A[i], A[p] = A[p], A[i]
            sign = -sign
        for r in range(i + 1, n):
            for k in range(i + 1, n):
                A[r][k] = (A[r][k] * A[i][i] - A[r][i] * A[i][k]) // prev
        prev = A[i][i]
    return sign * A[-1][-1] if n else 1


def adjugate(A):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [[A[r][k] for k in range(n) if k != j] for r in range(n) if r != i]
            out[j][i] = (-1) ** (i + j) * det(minor)
    return out


def compound(A, k):
    idx = list(combinations(range(len(A)), k))
    return [[det([[A[i][j] for j in J] for i in I]) for J in idx] for I in idx]


def charpoly_reversed(A):
    """det(I - zA), ascending coefficients, by Faddeev-LeVerrier."""
    n = len(A)
    coeffs, Mk = [1], identity(n)
    for k in range(1, n + 1):
        AM = matmul(A, Mk)
        tr = sum(AM[i][i] for i in range(n))
        check(tr % k == 0, 'Faddeev-LeVerrier integrality')
        ck = -tr // k
        coeffs.append(ck)
        Mk = [[AM[i][j] + ck * (i == j) for j in range(n)] for i in range(n)]
    return coeffs


# ------------------------------------------------------------ one base
def analyse(label, c):
    b = Base(c)
    d = b.d
    K = pisot_certificate(b)
    digits, pre, per = quasi_greedy(b)
    b.digit_max = digits[0]             # ceil(beta) - 1
    check(max(digits) == digits[0] > 0, 'first digit is the largest digit')
    if d > 1:
        check(b.floor(b.mul((1,) + (0,) * (d - 1)), 1) == digits[0], 'floor(beta)')

    # (1) digit series: zeta = 1/(1 - B(z)), B(z) = sum d*_j z^j
    dj = [digit_at(digits, pre, per, j) for j in range(1, NMAX + 1)]
    cs = [1]
    for n in range(1, NMAX + 1):
        cs.append(sum(dj[j - 1] * cs[n - j] for j in range(1, n + 1)))
    a = [sum(j * dj[j - 1] * cs[n - j] for j in range(1, n + 1)) for n in range(1, NMAX + 1)]

    # (2) Parry polynomial G(z) = (1 - z^per)(1 - A(z)) - z^pre C(z)
    Apoly = [1] + [-x for x in digits[:pre]]
    G = pmul(Apoly, [1] + [0] * (per - 1) + [-1])
    G += [0] * (pre + per + 1 - len(G))
    for j in range(per):
        G[pre + 1 + j] -= digits[pre + j]
    G = ptrim(G)
    fstar = [1] + [-c[d - i] for i in range(1, d + 1)]     # z^d f(1/z)
    G1 = pdiv_exact(G, fstar)
    power = log_derivative(G, NMAX)
    check(all(a[n - 1] == power[n - 1] - (per if n % per == 0 else 0)
              for n in range(1, NMAX + 1)), 'series versus Parry power sums')

    # (3) toral count |N(beta^n - 1)|: determinant and exterior powers
    M = [list(r) for r in zip(*[b.mul(tuple(int(i == j) for i in range(d))) for j in range(d)])]
    Lam = [charpoly_reversed(compound(M, k)) for k in range(d + 1)]
    check(Lam[0] == [1, -1] and Lam[1] == fstar, 'exterior powers 0 and 1')
    lam_sums = [log_derivative(L, NMAX) for L in Lam]
    norms, Mn = [], identity(d)
    for n in range(1, NMAX + 1):
        Mn = matmul(Mn, M)
        D = abs(det([[Mn[i][j] - (i == j) for j in range(d)] for i in range(d)]))
        lef = sum((-1) ** (k + 1) * lam_sums[k][n - 1] for k in range(d + 1))
        check(D == lef > 0, 'determinant versus alternating exterior traces')
        norms.append(D)
    E = [x - y for x, y in zip(a, norms)]

    # (4) closed form of the defect zeta function
    #     Z(z) = (1 + z + ... + z^(per-1)) prod_{k>=2} Lam_k^((-1)^(k+1)) / G1
    closed = [-(per if n % per == 0 else 0) + 1 for n in range(1, NMAX + 1)]
    g1 = log_derivative(G1, NMAX)
    for n in range(NMAX):
        closed[n] += g1[n] - sum((-1) ** (k + 1) * lam_sums[k][n] for k in range(2, d + 1))
    check(closed == E, 'closed form of the defect zeta function')

    # (5) every digit word: all fixed points of T^n and their residue classes
    words = {}
    Mn = identity(d)
    for n in range(1, NMAX + 1):
        Mn = matmul(Mn, M)
        if (b.digit_max + 1) ** n > WORD_BUDGET:
            break
        J = [[Mn[i][j] - (i == j) for j in range(d)] for i in range(d)]
        sgn = 1 if det(J) > 0 else -1
        Q, Ad = norms[n - 1], adjugate(J)
        classes = {}
        for w in product(range(b.digit_max + 1), repeat=n):
            v = (0,) * d
            for x in w:
                v = b.mul(v)
                v = (v[0] + x,) + v[1:]
            u = tuple(sgn * sum(Ad[i][j] * v[j] for j in range(d)) for i in range(d))
            if b.floor(u, Q) != 0:          # u/Q outside [0,1)
                continue
            y, ok = u, True
            for x in w:
                y, k = b.step(y, Q)
                if k != x:
                    ok = False
                    break
            if ok:
                check(y == u, 'word closes up')
                key = tuple(t % Q for t in u)
                classes[key] = classes.get(key, 0) + 1
        fixed = sum(classes.values())
        check(fixed == a[n - 1], 'digit words versus digit series')
        hist = {}
        for v in classes.values():
            hist[v] = hist.get(v, 0) + 1
        if Q > len(classes):
            hist[0] = Q - len(classes)
        check(sum((k - 1) * t for k, t in hist.items()) == E[n - 1], 'sum of f_c - 1')
        keys = set(classes)
        subgroup = all(tuple((x + y) % Q for x, y in zip(p, q)) in keys
                       for p in keys for q in keys) if len(keys) <= 400 else None
        words[str(n)] = {'hist': sorted(hist.items()), 'image_is_subgroup': subgroup}

    return {
        'label': label, 'c': list(c), 'contraction_steps': K,
        'dstar': ''.join(map(str, digits)) if max(digits) < 10 else digits,
        'pre': pre, 'per': per, 'G1': G1,
        'exterior': Lam[2:], 'fixed': a, 'norm': norms, 'E': E, 'words': words,
    }


def theorem_checks(rows):
    """The finite shadows of Theorems 3 and 4 on the base list."""
    for r in rows:
        c, d, E = r['c'], len(r['c']), r['E']
        metallic = d == 2 and c[0] == 1
        if d == 1 or metallic:
            check(not any(E), r['label'] + ': exact base has E = 0')
        elif d == 2 and c[0] == -1:
            check(all(x == 1 for x in E), r['label'] + ': norm +1 has E = 1')
        else:
            check(any(E), r['label'] + ': E vanishes identically in range')
            check(max(map(abs, E)) >= 8, r['label'] + ': E stays small in range')


def witnesses(rows):
    """Explicit values quoted in the manuscript."""
    by = {r['label']: r for r in rows}
    t, pl = by['tribonacci'], by['plastic x^3=x+1']
    check(t['E'][:12] == [-1, -1, 2, -5, -1, 8, -15, 3, 20, -41, 21, 40], 'Tribonacci E')
    check(pl['E'][:14] == [0, 0, 0, -4, 0, 0, 0, 4, -9, 0, 0, -4, 13, -14], 'plastic E')
    check(pl['G1'] == [1, -1, 1] and pl['per'] == 5 and pl['exterior'][0] == [1, 1, 0, -1],
          'plastic closed form')
    check(t['G1'] == [1] and t['per'] == 3 and t['exterior'][0] == [1, 1, 1, -1],
          'Tribonacci closed form')
    # Section 7.4: 11 of the 16 classes of R/(beta^4 - 1) carry a returning state
    check(t['norm'][3] == 16 and t['words']['4'] == {'hist': [(0, 5), (1, 11)],
                                                       'image_is_subgroup': False},
          'Tribonacci returning classes are not a subgroup')
    # Section 7.3: plastic, ages 4 and 8
    check(pl['words']['4']['hist'] == [(0, 4), (1, 1)] and
          pl['words']['8']['hist'] == [(1, 1), (2, 4)], 'plastic period doubling')
    # golden anchor of #549: age 24 has Smith factors 144 and 720
    check(by['metallic m=1']['fixed'][23] == 144 * 720 == by['metallic m=1']['norm'][23],
          'golden age 24')
    # cubic units: E(n) = N^n Tr(beta^-n) + 1 - N^n + s_n(G1) - p [p | n]
    for r in rows:
        if len(r['c']) == 3 and abs(r['c'][0]) == 1:
            N = r['c'][0]                      # product of the roots of f
            inv = log_derivative(r['exterior'][0], NMAX)   # tr wedge^2 M^n = N^n Tr(beta^-n)
            g1 = log_derivative(r['G1'], NMAX)
            for n in range(1, NMAX + 1):
                want = inv[n - 1] + 1 - N ** n + g1[n - 1] - (r['per'] if n % r['per'] == 0 else 0)
                check(want == r['E'][n - 1], 'cubic closed form ' + r['label'])


def main():
    seal = '--seal' in sys.argv[1:]
    rows = [analyse(label, c) for label, c in BASES]
    theorem_checks(rows)
    witnesses(rows)
    section = json.loads(json.dumps(rows))
    try:
        with open(CERT) as fh:
            cert = json.load(fh)
    except FileNotFoundError:
        cert = {}
    if seal:
        cert['spectral'] = section
        with open(CERT, 'w') as fh:
            json.dump(cert, fh, indent=0, sort_keys=True, separators=(',', ':'))
            fh.write('\n')
    else:
        check(cert.get('spectral') == section, 'certificate differs from recomputation')
    for r in rows:
        first = next((n + 1 for n, x in enumerate(r['E']) if x), None)
        print('%-20s d=%d d*=%s|%s  first E!=0 at n=%s  max|E|=%d  words n<=%d' % (
            r['label'], len(r['c']), r['dstar'][:r['pre']] if isinstance(r['dstar'], str) else '',
            r['dstar'][r['pre']:] if isinstance(r['dstar'], str) else r['dstar'],
            first, max(map(abs, r['E'])), len(r['words'])))
    print('PASS primary: %d bases, ages 1..%d' % (len(rows), NMAX))


if __name__ == '__main__':
    try:
        main()
    except Reject as exc:
        print('REJECT:', exc)
        sys.exit(10)
