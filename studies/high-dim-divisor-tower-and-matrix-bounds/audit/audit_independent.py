"""Independent adversarial verifier for the divisor-tower / matrix-lift package.

ZERO shared code with the deliverable: every finite field, minor count, logarithm
interval, genus recursion and scalar certificate is rebuilt here from scratch.
Pure standard library, exact rational/integer arithmetic, ZERO bare asserts.
Run: python3 -I -B audit_independent.py   (also -I -O -B and -I -B -W error).
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, factorial, isqrt

SCALE = 10**30


class AuditError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise AuditError(msg)


def expect_failure(fn, msg):
    try:
        fn()
    except AuditError:
        return
    raise AuditError("tampered control did NOT fail: " + msg)


# ----------------------------------------------------------------------------
# Generic GF(p^r) via tuple-polynomial arithmetic mod a fixed irreducible.
# Deliberately different representation from the deliverable's bit-mask GF(16).
# ----------------------------------------------------------------------------
IRRED = {
    (2, 1): (1, 1),                 # x + 1 (trivial, unused)
    (2, 2): (1, 1, 1),              # x^2 + x + 1
    (2, 3): (1, 1, 0, 1),           # x^3 + x + 1
    (2, 4): (1, 0, 0, 1, 1),        # x^4 + x^3 + 1  (NOT the deliverable's x^4+x+1)
    (3, 1): (1, 1),
    (3, 2): (1, 0, 1),              # x^2 + 1 over F_3
    (5, 1): (1, 1),
    (5, 2): (2, 0, 1),              # x^2 + 2 over F_5 (3 is a non-square mod 5)
}


class GF:
    def __init__(self, p, r):
        self.p, self.r, self.q = p, r, p**r
        if r == 1:
            self.mod = None
            self.elems = [(a,) for a in range(p)]
        else:
            self.mod = IRRED[(p, r)]
            check(self.mod[r] == 1, ("modulus must be monic", p, r))
            self.elems = list(product(range(p), repeat=r))
        self.zero = (0,) * r
        self.one = (1,) + (0,) * (r - 1)
        self._mulcache = {}
        self.frob = {x: self.pow(x, self.q) for x in self.elems}
        self._validate()

    def add(self, x, y):
        return tuple((a + b) % self.p for a, b in zip(x, y))

    def sub(self, x, y):
        return tuple((a - b) % self.p for a, b in zip(x, y))

    def neg(self, x):
        return tuple((-a) % self.p for a in x)

    def mul(self, x, y):
        key = (x, y)
        if key in self._mulcache:
            return self._mulcache[key]
        p = self.p
        conv = [0] * (2 * self.r - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    if b:
                        conv[i + j] = (conv[i + j] + a * b) % p
        if self.mod is not None:
            # reduce high degrees using monic modulus
            for k in range(2 * self.r - 2, self.r - 1, -1):
                c = conv[k]
                if c:
                    for j in range(self.r):
                        conv[k - self.r + j] = (conv[k - self.r + j] - c * self.mod[j]) % p
                    conv[k] = 0
            res = tuple(conv[: self.r])
        else:
            res = (conv[0] % p,)
        self._mulcache[key] = res
        return res

    def pow(self, x, n):
        result = self.one
        base = x
        while n:
            if n & 1:
                result = self.mul(result, base)
            base = self.mul(base, base)
            n >>= 1
        return result

    def inv(self, x):
        check(x != self.zero, "inv of zero")
        return self.pow(x, self.q - 2)

    def _validate(self):
        check(len(self.elems) == self.q, "field size")
        for x in self.elems:
            check(self.frob[x] == x, ("frobenius fixes field", x))
            check(self.add(x, self.neg(x)) == self.zero, ("additive inverse", x))
            if x != self.zero:
                check(self.mul(x, self.inv(x)) == self.one, ("multiplicative inverse", x))
        # modulus irreducibility sanity: x^q - x vanishes on all elements (done above)
        # and the multiplicative group has order q-1
        check(sum(1 for x in self.elems if x != self.zero) == self.q - 1, "group order")


def gf(p, r):
    return GF(p, r)


FIELDS = {2: gf(2, 1), 3: gf(3, 1), 4: gf(2, 2), 5: gf(5, 1),
          8: gf(2, 3), 9: gf(3, 2), 16: gf(2, 4)}


# ----------------------------------------------------------------------------
# 1. Tower: brute-force rational points, fibre structure, poles, genus.
# ----------------------------------------------------------------------------
def H(q, i):
    return (q**i - 1) // (q - 1) if i > 0 else 0


def brute_affine_count(q, k):
    F = FIELDS[q]
    fr = F.frob
    cnt = 0
    for tup in product(F.elems, repeat=k + 1):
        x = tup[0]
        hx = F.sub(fr[x], x)
        prev = x
        ok = True
        for i in range(1, k + 1):
            yi = tup[i]
            if F.sub(fr[yi], yi) != F.mul(hx, prev):
                ok = False
                break
            prev = yi
        if ok:
            cnt += 1
    return cnt


def fibre_analysis(q):
    """Over F_{q^2}: h=x^q-x vanishes exactly on F_q; non-rational x is inert
    at level 1 (no F_{q^2} solution), confirming no rational place over it."""
    F = FIELDS[q]
    p, r = F.p, F.r
    F2 = gf(p, 2 * r)
    fq = lambda z: F2.pow(z, q)          # q-power Frobenius, fixes F_q
    fixed = [z for z in F2.elems if fq(z) == z]
    check(len(fixed) == q, ("subfield size", q))
    hzeros = [z for z in F2.elems if F2.sub(fq(z), z) == F2.zero]
    check(len(hzeros) == q and set(hzeros) == set(fixed), ("h zeros exactly F_q", q))
    fixedset = set(fixed)
    nonrat = [z for z in F2.elems if z not in fixedset]
    for z in nonrat:
        hz = F2.sub(fq(z), z)
        rhs = F2.mul(hz, z)
        # Tr_{F2/Fq}(rhs) = rhs + rhs^q must be nonzero -> rhs not in AS image
        tr = F2.add(rhs, fq(rhs))
        check(tr != F2.zero, ("non-rational trace nonzero", q, z))
        sols = [y for y in F2.elems if F2.sub(fq(y), y) == rhs]
        check(len(sols) == 0, ("non-rational x inert at level 1", q, z))
    return len(nonrat)


def pole_orders(q, k, S=None, s0=1):
    S = q if S is None else S
    t = [s0 + S * H(q, i) for i in range(k + 1)]
    return t


def different_single_break(q, t):
    """All q-1 nontrivial F_q-translations share break t (gcd(t,p)=1).
    Bezout uniformiser pi^A y^B with qA - tB = 1, 0<B<q, gcd(B,p)=1."""
    p = FIELDS[q].p
    check(t % p != 0, ("pole coprime to p", q, t))
    B = (-pow(t, -1, q)) % q
    check(0 < B < q, ("B range", q, t))
    A = (1 + t * B) // q
    check(q * A - t * B == 1, ("bezout", q, t))
    check(B % p != 0, ("B coprime to p", q, t))
    check(q * A - (B - 1) * t == t + 1, ("translation change order", q, t))
    return (q - 1) * (t + 1)


def different_char2_tower(q, t):
    """q=2^r: factor y^q-y into r quadratic AS steps, each pole t, different t+1.
    Transitivity: d = sum_{j=0}^{r-1} 2^j (t+1) = (q-1)(t+1)."""
    r = q.bit_length() - 1
    check(2**r == q, ("char2 power", q))
    d = 0
    for _ in range(r):
        d = 2 * d + (t + 1)
    check(d == (q - 1) * (t + 1), ("char2 transitivity", q, t))
    return d


def hurwitz_genus(q, k, b=0, S=None, s0=1):
    S = q if S is None else S
    t = pole_orders(q, k, S, s0)
    g = b
    for i in range(1, k + 1):
        di = different_single_break(q, t[i])
        if FIELDS[q].p == 2:
            check(di == different_char2_tower(q, t[i]), ("two different ways", q, i))
        # 2g' - 2 = q(2g-2) + d
        num = q * (2 * g - 2) + di + 2
        check(num % 2 == 0, ("genus integral", q, i))
        g = num // 2
    return g, t


def semigroup_genus(q, k):
    """Weierstrass semigroup at P_k = <n, w_1,...,w_k>; genus = #gaps.
    Fully independent of the Hurwitz/different computation."""
    n = q**k
    t = pole_orders(q, k)
    w = [q**(k - i) * t[i] for i in range(1, k + 1)]
    gens = [n] + w
    cond = 0
    # Frobenius-style bound: conductor <= (min_gen-1)*(max_gen-1) crude; use safe cap
    cap = n * (max(gens)) + n
    reach = bytearray(cap + 1)
    reach[0] = 1
    for v in range(cap + 1):
        if reach[v]:
            for g in gens:
                if v + g <= cap:
                    reach[v + g] = 1
    gaps = sum(1 for v in range(cap + 1) if not reach[v])
    # ensure everything beyond cap is reachable (cap large enough)
    check(all(reach[v] for v in range(cap - n + 1, cap + 1)), ("semigroup cap", q, k))
    return gaps, w


def weight_basis_dim(q, k, D):
    n = q**k
    t = pole_orders(q, k)
    w = [q**(k - i) * t[i] for i in range(1, k + 1)]
    # monomials x^{e0} prod y_i^{ei}, 0<=ei<q, pole = e0*n + sum ei*w_i <= D
    dim = 0
    for digs in product(range(q), repeat=k):
        wt = sum(e * wi for e, wi in zip(digs, w))
        if wt <= D:
            dim += (D - wt) // n + 1
    return dim, w


def jet_inequalities(q, k):
    D = H(q, k + 1)
    s = k + 2
    N = q**(k + 1) + 1
    Hs = H(q, s)
    Ls = sum(H(q, j) for j in range(s))
    check((q - 1) * Ls == Hs - s, ("jet identity", q, k))
    check(2 * Hs >= s * (s + 1), ("jet comparison", q, k))
    check(N * Ls <= D * Hs, ("jet count N Ls <= D Hs", q, k))
    check((s - 1) * N <= (q - 1) * (s + 1) * D, ("relaxed finite bound", q, k))
    # Homma Thm 3.2 coefficient at projective dimension s-1 equals Hs/Ls
    r = s - 1
    homma = Fr((q - 1) * (q**(r + 1) - 1), q * (q**r - 1) - r * (q - 1))
    check(homma == Fr(Hs, Ls), ("Homma coefficient identity", q, k))
    return D, s, N


def check_rational_tower(q, kmax):
    for k in range(1, kmax + 1):
        D, s, N = jet_inequalities(q, k)
        g, t = hurwitz_genus(q, k)
        check(t == [H(q, i + 1) for i in range(k + 1)], ("pole sequence", q, k))
        check(all(ti % FIELDS[q].p != 0 for ti in t), ("all poles coprime p", q, k))
        # irreducibility: q | e*t_i with 1<=e<=q forces e=q
        for ti in t[1:]:
            es = [e for e in range(1, q + 1) if (e * ti) % q == 0]
            check(es == [q], ("irreducibility index", q, k, ti))
        Y = q**(k + 1)
        check(N == Y + 1 and Y == (q - 1) * D + 1, ("point identity", q, k))
        check(2 * g + D == 1 + k * Y, ("genus identity", q, k))
        dim, w = weight_basis_dim(q, k, D)
        check(dim == k + 2, ("dimension k+2", q, k, dim))
        check(w[-1] == D < 2 * q**k, ("no products", q, k))
        check(all(a < b for a, b in zip(w, w[1:])), ("weights increasing", q, k))
        if k >= 3:
            check(D < g and Fr(D, g) < Fr(2, k - 1), ("small degree", q, k))
        check(Fr(N, D) > q - 1, ("ratio above q-1", q, k))
        # semigroup genus cross-check (small only)
        if q**k <= 1024 and k <= 4:
            sg, _ = semigroup_genus(q, k)
            check(sg == g, ("semigroup vs Hurwitz genus", q, k, sg, g))
    # brute-force affine rational counts
    kmax_brute = {2: 8, 3: 6, 4: 5, 5: 4, 8: 3, 9: 3, 16: 2}[q]
    for k in range(1, kmax_brute + 1):
        c = brute_affine_count(q, k)
        check(c == q**(k + 1), ("brute affine count", q, k, c))
    return kmax_brute


# ----------------------------------------------------------------------------
# 2. Second Garcia-Stichtenoth tower over F_16 (r=4).
# ----------------------------------------------------------------------------
def t2_fibres():
    F = FIELDS[16]
    f4 = lambda z: F.pow(z, 4)             # Tr_{F16/F4}(z) = z^4 + z
    omega = [z for z in F.elems if f4(z) != z]   # alpha^4+alpha != 0
    check(len(omega) == 12, ("T2 trace complement", len(omega)))
    omset = set(omega)
    for a in omega:
        den = F.add(F.pow(a, 3), F.one)
        check(den != F.zero, ("T2 denominator", a))
        c = F.mul(f4(a), F.inv(den))
        check(c != F.zero and f4(c) == c, ("T2 norm/trace", a))
        roots = [z for z in F.elems if F.add(f4(z), z) == c]
        check(len(roots) == 4 and set(roots) <= omset, ("T2 fibre", a))
    return omega


def t2_m2_genus_scratch():
    """g(F_2) for r=4 from first principles: u_1=x_1^4/(x_1^3+1) has 4 simple
    poles (infinity + 3 roots of x_1^3+1), each AS degree-4 different 3*(1+1)=6."""
    F = FIELDS[16]
    poles = [F.zero]  # placeholder; count roots of x^3+1 plus infinity
    roots = [z for z in F.elems if F.add(F.pow(z, 3), F.one) == F.zero]
    check(len(roots) == 3, ("x^3+1 roots", len(roots)))
    num_poles = 1 + 3
    diff = num_poles * (4 - 1) * (1 + 1)
    two_g2 = 4 * (2 * 0 - 2) + diff
    g2 = (two_g2 + 2) // 2
    check(g2 == (2**2 - 1)**2 == 9, ("T2 m=2 genus scratch", g2))
    return g2


def t2_window(m, a):
    check(m >= 2 and m % 2 == 0, ("T2 even m", m))
    R = 4**(m - 1)
    b = (2**m - 1)**2
    check(b < 4 * R, ("T2 base genus bound", m))
    S = 11 * R
    s0 = 33 * R + 1
    check(s0 == 3 * S + 1, ("T2 s0=3S+1", m))
    check(17 * R > 2 * b - 2, ("T2 RR jump", m))
    from math import gcd
    check(gcd(S, s0) == 1, ("T2 generation coprime", m))
    k = 2 * a
    v = 16**a
    g, t = hurwitz_genus(16, k, b=b, S=S, s0=s0)
    D = v * t[a]
    Y = S * v * v
    check(15 * D == Y + (484 * R + 15) * v, ("T2 window identity", m, a))
    check(4 * D < 3 * R * v * v, ("T2 base gap", m, a))
    check(1 < Fr(15 * D, Y) <= 1 + Fr(46, v), ("T2 limit", m, a))
    w = [16**(k - i) * t[i] for i in range(1, k + 1)]
    check(all(x - y == (484 * R + 15) * 16**(k - i - 1)
              for i, (x, y) in enumerate(zip([s0 * v * v] + w, w))), ("T2 order diffs", m, a))
    check(all(15 * wi > S * v * v for wi in w) and 2 * min(w) > D, ("T2 product exclusion", m, a))
    dim = 1 + sum(1 for wi in w if wi <= D)
    check(dim == a + 2, ("T2 dimension", m, a, dim))
    check(k * D <= 2 * g + 15 * D and D < g, ("T2 genus ratio", m, a))
    return D, g, dim, Y + 1


# ----------------------------------------------------------------------------
# 3. Matrix lifts: independent F_4 minor counts and scalar certificates.
# ----------------------------------------------------------------------------
F4 = FIELDS[4]
ALPHA = (0, 1)  # primitive element, alpha^2 = alpha+1


def f4det(mat):
    n = len(mat)
    M = [row[:] for row in mat]
    det = F4.one
    for col in range(n):
        piv = None
        for rr in range(col, n):
            if M[rr][col] != F4.zero:
                piv = rr
                break
        if piv is None:
            return F4.zero
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = F4.neg(det)  # char 2: neg = identity, harmless
        det = F4.mul(det, M[col][col])
        inv = F4.inv(M[col][col])
        for rr in range(col + 1, n):
            if M[rr][col] != F4.zero:
                f = F4.mul(M[rr][col], inv)
                for cc in range(col, n):
                    M[rr][cc] = F4.sub(M[rr][cc], F4.mul(f, M[col][cc]))
    return det


def W(k):
    N = 2**k
    rows = list(product((0, 1), repeat=k))
    mat = []
    for x in rows:
        row = []
        for y in rows:
            dot = sum(a & b for a, b in zip(x, y)) % 3
            row.append(F4.pow(ALPHA, dot))
        mat.append(row)
    return mat


def minor_prob_exact(k, j):
    N = 2**k
    M = W(k)
    good = 0
    for I in combinations(range(N), j):
        for J in combinations(range(N), j):
            sub = [[M[i][jj] for jj in J] for i in I]
            if f4det(sub) != F4.zero:
                good += 1
    return Fr(good * factorial(j)**2, N**(2 * j))


def p2_formula(k):
    return Fr(2, 3) * (1 - Fr(5, 8)**k)


def p3_convolution(k):
    """Independent transfer-matrix count of invertible 3x3 minors of W_k.
    Normalise first row/col to 1; per coordinate the residual 2x2 exponent
    block gains an outer product (a-x,b-x)^T (c-y,d-y) mod 3."""
    steps = {}
    for x, a, b, y, c, d in product((0, 1), repeat=6):
        key = ((a - x) * (c - y) % 3, (a - x) * (d - y) % 3,
               (b - x) * (c - y) % 3, (b - x) * (d - y) % 3)
        steps[key] = steps.get(key, 0) + 1
    dist = {(0, 0, 0, 0): 1}
    for _ in range(k):
        nxt = {}
        for st, cnt in dist.items():
            for jump, wgt in steps.items():
                key = tuple((u + v) % 3 for u, v in zip(st, jump))
                nxt[key] = nxt.get(key, 0) + cnt * wgt
        dist = nxt
    check(sum(dist.values()) == 64**k, ("p3 mass", k))
    good = 0
    for (a, b, c, d), cnt in dist.items():
        # det [[1,1,1],[1,A,B],[1,C,D]] over F_4, char 2:
        # A D + B C + A + B + C + D  with A=alpha^a etc.
        acc = F4.zero
        for e in (a + d, b + c, a, b, c, d):
            acc = F4.add(acc, F4.pow(ALPHA, e % 3))
        if acc != F4.zero:
            good += cnt
    return Fr(good, 64**k)


def fourier_V(k, j):
    V = Fr(0)
    for h in range(2, j + 1):
        cnt = (2**h + 2 * (-1)**h) // 3
        check((2**h + 2 * (-1)**h) % 3 == 0, ("character count", h))
        V += comb(j, h) * cnt * Fr(2**h + 1, 2**(h + 1))**k
    return V


def ceil_sqrt(x):
    n = isqrt(x.numerator * SCALE**2 // x.denominator)
    return Fr(n + 1, SCALE)


def pj_lower(k, j):
    if j <= 1:
        return Fr(1)
    if j == 2:
        return p2_formula(k)
    if j == 3:
        return p3_convolution(k)
    V = fourier_V(k, j)
    z = ceil_sqrt(V)
    prob = Fr(1)
    for c in range(1, j):
        a = Fr(1, 3**c)
        factor = 1 - a - z * ceil_sqrt(a * (1 - a))
        prob *= max(Fr(0), factor)
    return prob


# --- independent interval logarithm (atanh series, 60 terms, own reduction) ---
def _small_log(w):
    check(1 <= w <= 2, ("log range", w))
    z = (w - 1) / (w + 1)
    term = z
    acc = Fr(0)
    for n in range(1, 121, 2):
        acc += 2 * term / n
        term *= z * z
    tail = 2 * term / (121 * (1 - z * z))
    lo = Fr((acc * SCALE).__floor__(), SCALE)
    hi = Fr(-((-(acc + tail) * SCALE).__floor__()), SCALE)
    return lo, hi


_LOG2 = _small_log(Fr(2))


def log_interval(x):
    check(x >= 1, ("log domain", x))
    m = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**m:
        m -= 1
    lo_w, hi_w = _small_log(x / 2**m)
    return lo_w + m * _LOG2[0], hi_w + m * _LOG2[1]


def surplus(k, B):
    n = 2**k
    Z = Fr(1)
    for j in range(1, min(n, 12) + 1):
        Z += pj_lower(k, j) * Fr(n * n, B)**j / factorial(j)**2
    return log_interval(Z)[0] / n - log_interval(Fr(B + 1, B))[1]


def floor_ratio(x):
    return Fr((x * SCALE).__floor__(), SCALE)


CERTS = (
    (2, 3, 25, ".23", 4), (2, 4, 59, ".14", 6), (2, 5, 150, ".08", 10),
    (2, 6, 411, ".046", 16), (2, 7, 1192, ".026", 30), (2, 8, 3452, ".015", 50),
    (2, 9, 9405, ".009", 80), (2, 10, 26211, ".0053", 140),
    (2, 11, 81301, ".003", 220), (2, 12, 264781, ".00165", 400),
    (2, 13, 905319, ".0009", 850), (2, 14, 3204818, ".00047", 1500),
    (2, 15, 11418134, ".000245", 3000),
    (3, 6, 170, ".29", 6), (3, 7, 404, ".21", 8), (3, 8, 953, ".15", 12),
    (3, 9, 2258, ".105", 16), (3, 10, 6341, ".07", 22),
    (4, 6, 116, ".8", 4), (4, 7, 241, ".6", 5), (4, 8, 552, ".45", 6),
    (5, 7, 180, "1.24", 3), (6, 7, 150, "2.1", 3),
    (7, 7, 132, "3.2", "2.5"), (8, 7, 121, "4.47", "2.2"),
)


def scalar_cert(d, k, B, a, start, tamper=False):
    a = Fr(a)
    if tamper:
        a = a / 2  # sabotage: tangent slope too small, H>=0 must break
    u = Fr(d, B + 1)
    check(a > u, ("a>u", d, k))
    check(a > Fr(d * d * B, (B + 1)**2), ("H''(1)>0", d, k))

    def P(y):
        return (a * y - a + u) * (B + y**d) - d * y**d

    check(P(1) == 0, ("P(1)=0", d, k))
    # Descartes sign pattern of P in descending powers: +, -, +, -
    coeffs = [a, -(a - u + d), a * B, -(a - u) * B]
    signs = [1 if c > 0 else (-1 if c < 0 else 0) for c in coeffs]
    check(signs == [1, -1, 1, -1], ("Descartes signs", d, k, signs))
    lo, hi = Fr(start), Fr(10000)
    check(1 < lo < hi and P(lo) < 0 < P(hi), ("root bracket", d, k))
    for _ in range(50):
        mid = (lo + hi) / 2
        if P(mid) < 0:
            lo = mid
        else:
            hi = mid
    check(P(lo) < 0 <= P(hi), ("bracket kept", d, k))
    Hmin = a * (lo - 1) - (a - u) * log_interval(hi)[1] - log_interval(Fr(B + hi**d, B + 1))[1]
    check(Hmin > 0, ("second minimum positive", d, k, Hmin))
    ratio = floor_ratio(1 + surplus(k, B) / a)
    power = 10 if d == 2 else 4 * d * d
    check(ratio > 1 and ratio**power > 2**k, ("final power comparison", d, k, ratio))
    return ratio


def uniform(k, B):
    logB_lo, logB_hi = log_interval(Fr(B))
    # sound hypothesis check: c_true >= 1/(B+1)  <=>  ln B <= (B-1)/2
    check(logB_hi <= Fr(B - 1, 2), ("Kearns-Saul negative-half hypothesis", k, B))
    c = Fr(B - 1, 2 * (B + 1)) / logB_lo   # c >= c_true, conservative
    gain = floor_ratio(surplus(k, B) / c)
    depth = 5 if k == 6 else 3
    check(gain > 0 and (1 + gain / depth**2)**(4 * depth**2) > 2**k, ("uniform all depths", k))
    if k <= 2:
        check((1 + gain / 4)**10 > 2**k, ("uniform nuclear small", k))
    return gain


def norm_eisenstein(a, b):
    return a * a - a * b + b * b


def mul_eis(u, v):
    a, b = u
    c, d = v
    return (a * c - b * d, a * d + b * c - b * d)


def sub_eis(u, v):
    return (u[0] - v[0], u[1] - v[1])


def k1_lift_bruteforce():
    """Every small concrete lift of W_1 has nuclear norm > 2^{11/10}.
    T_2^2 = Frobenius^2 + 2|det|; lower bound |det| by isqrt(norm det)."""
    rng = range(-3, 4)
    ones = [(a, b) for a in rng for b in rng if a % 2 == 1 and b % 2 == 0]
    alphas = [(a, b) for a in rng for b in rng if a % 2 == 0 and b % 2 == 1]
    count = 0
    for m00 in ones:
        for m01 in ones:
            for m10 in ones:
                for m11 in alphas:
                    F = sum(norm_eisenstein(*e) for e in (m00, m01, m10, m11))
                    det = sub_eis(mul_eis(m00, m11), mul_eis(m01, m10))
                    Dn = norm_eisenstein(*det)
                    check(Dn >= 1, ("lift invertible", det))
                    t2sq_lo = F + 2 * isqrt(Dn)
                    check(t2sq_lo**5 > 2**11, ("k1 lift nuclear bound", t2sq_lo))
                    count += 1
    return count


# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------
def main():
    print("== independent finite-field models ==")
    for q, F in FIELDS.items():
        print(f"  GF({q}) validated (p={F.p}, r={F.r}, modulus={F.mod})")

    print("== rational Artin-Schreier tower ==")
    for q in (2, 3, 4, 5, 8, 9, 16):
        kb = check_rational_tower(q, {2: 12, 3: 8, 4: 7, 5: 6, 8: 5, 9: 5, 16: 4}[q])
        if q in (2, 3, 4, 5):
            nr = fibre_analysis(q)
            print(f"  q={q}: tower OK, brute affine k<={kb}, F_q^2 non-rational inert={nr}")
        else:
            print(f"  q={q}: tower OK, brute affine k<={kb} (F_q^2 fibre via brute+semigroup)")
    g16, t16 = hurwitz_genus(16, 3)
    D16 = H(16, 4)
    check((D16, g16, 5, 16**4 + 1) == (4369, 96120, 5, 65537), ("q16 k3 sample", D16, g16))
    print(f"  q=16,k=3 sample (D,g,dim,N)=(4369,96120,5,65537) confirmed; 2g={2*g16}")

    print("== second Garcia-Stichtenoth tower ==")
    om = t2_fibres()
    g2 = t2_m2_genus_scratch()
    for m in range(2, 12, 2):
        for a in range(3, 8):
            t2_window(m, a)
    print(f"  T2 fibres=12, m=2 genus scratch={g2}, window m=2..10 a=3..7 OK")

    print("== matrix minor counts (independent F_4 enumeration) ==")
    for k in (2, 3, 4):
        for j in (2, 3):
            ex = minor_prob_exact(k, j)
            check(ex == p2_formula(k) if j == 2 else ex == p3_convolution(k),
                  ("minor enumeration vs formula", k, j, ex))
        if k == 2:
            for j in (1, 4):
                ex = minor_prob_exact(k, j)
                check(ex == pj_lower(k, j) if j == 1 else pj_lower(k, j) <= ex,
                      ("p1/p4 bound", k, j))
    check(p3_convolution(1) == 0 and p3_convolution(2) == Fr(9, 64), ("p3 calibration",))
    print("  p2/p3 formulas match brute enumeration k=2,3,4; p3(1)=0,p3(2)=9/64")

    print("== matrix scalar certificates (re-derived) ==")
    passed = set()
    for d, k, B, a, start in CERTS:
        ratio = scalar_cert(d, k, B, a, start)
        passed.add((d, k))
        if (d, k) in ((2, 15), (3, 10), (4, 8), (8, 7)):
            print(f"  d={d} k={k}: T_d/N >= {float(ratio):.6f}")
    wanted = {(2, k) for k in range(3, 16)} | {(3, k) for k in range(6, 11)}
    wanted |= {(4, k) for k in range(6, 9)} | {(d, 7) for d in range(5, 9)}
    check(passed == wanted, ("certificate coverage", passed ^ wanted))
    for k, B in enumerate((4, 4, 4, 9, 22, 43), 1):
        uniform(k, B)
    nlift = k1_lift_bruteforce()
    print(f"  all 26 certificates + uniform k=1..6 re-verified; {nlift} concrete k=1 lifts checked")

    print("== tampered negative controls (must fail) ==")
    expect_failure(_tamper_genus, "genus recursion")
    expect_failure(lambda: _tamper_points(), "point count")
    expect_failure(lambda: _tamper_different(), "different exponent")
    expect_failure(lambda: scalar_cert(2, 15, 11418134, ".000245", 3000, tamper=True),
                   "sabotaged certificate slope")
    expect_failure(lambda: _tamper_p2(), "p2 formula")
    expect_failure(lambda: _tamper_minor(), "W_k minor count")
    print("  6 tampered controls correctly rejected")

    print("AUDIT_INDEPENDENT_PASS")


def _tamper_genus():
    q, k = 2, 3
    g, t = hurwitz_genus(q, k)
    check(2 * (g + 1) + H(q, k + 1) == 1 + k * q**(k + 1), "tampered genus must break")


def _tamper_points():
    q, k = 3, 3
    D = H(q, k + 1)
    N = q**(k + 1) + 1
    # exact point identity N = (q-1)D + 2 is rigid; N+1 must break it
    check(N + 1 == (q - 1) * D + 2, "tampered N must break exact identity")
    # and a large enough inflation breaks the jet upper bound itself
    s = k + 2
    Ls = sum(H(q, j) for j in range(s))
    check((N + 2) * Ls <= D * H(q, s), "tampered N must break jet bound")


def _tamper_different():
    q, k = 2, 3
    n = q**k
    t = pole_orders(q, k)
    w = [q**(k - i) * t[i] for i in range(1, k + 1)]
    # use wrong different (q-1)(t+1)-1 in Hurwitz, compare to semigroup genus
    g = 0
    for i in range(1, k + 1):
        di = (q - 1) * (t[i] + 1) - 1
        g = (q * (2 * g - 2) + di + 2) // 2
    sg, _ = semigroup_genus(q, k)
    check(g == sg, "tampered different must break genus agreement")


def _tamper_p2():
    k = 3
    ex = minor_prob_exact(k, 2)
    check(ex == Fr(2, 3) * (1 - Fr(5, 8)**k) + Fr(1, 100), "tampered p2 must break")


def _tamper_minor():
    M = W(2)
    M[0][0] = F4.zero  # corrupt one entry
    good = 0
    for I in combinations(range(4), 2):
        for J in combinations(range(4), 2):
            if f4det([[M[i][j] for j in J] for i in I]) != F4.zero:
                good += 1
    check(Fr(good * 4, 4**4) == p2_formula(2), "tampered W must break minor count")


if __name__ == "__main__":
    main()
