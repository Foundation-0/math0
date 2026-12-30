#!/usr/bin/env python3
r"""Exact algebraic verifier for the binary matroidal / Vec_2 KST construction.

Target: A_m = {(x, y, x^3 + x y^2 + y^3) : x,y in F_{2^m}} subset F_2^{3m}.
Zero floats, zero complex, zero bare asserts. Pure integer / GF(2) arithmetic.
Deterministic stdout for 3x R4 parity (-I -B, -I -O -B, -I -B -W error).

Claims checked:
  (C1) derivative identity D_{(a,b)} f = a x^2 + (a+b) y^2 + (a^2+b^2) x + b^2 y + f(a,b)
       proved symbolically over F_2[a,b,x,y] (valid for every m) and exhaustively for m<=4.
  (C2) conic singularity <=> a^5 + a^4 b + b^5 = 0 <=> (b!=0 and (a/b)^5+(a/b)^4+1=0);
       both criteria computed exhaustively and cross-checked for every m.
  (C3) max #common solutions of two distinct nonzero shifts (distinct-only K_{3,t} threshold).
  (C4) max faithful t (F_2-affine-independent vertex labels = linear copy of Vec_2[K_{3,t}]).
  (C5) alternative bivariate forms search (can any beat K_{3,5} down to K_{3,4}/K_{3,3}?).

Method per field m:
  m <= 4: FULL exhaustive pair analysis (all direction pairs, all point groups).
  m = 5,7 (gcd(m,6)=1, zero degenerate directions): every derivative conic is smooth,
       hence irreducible; two distinct irreducible conics meet in <= 4 points (Bezout),
       so max_common <= 4; a faithful K_{3,4} witness achieves 4, so max_common = 4.
       Premises (smoothness of every direction, injectivity of the conic-coefficient map)
       are verified exhaustively; a deterministic sample of pairs is brute-forced.
  m = 6 (degenerate directions exist): degenerate directions are exactly those whose
       derivative conic splits into two parallel lines; verified via the exact line
       formula Q_{(a,b)}(x,y) = b(t+1) B^2 + b^2 B with t = a/b, B = (t+1)^2 x + y.
       Same-root direction pairs share whole lines (exhaustive class analysis);
       cross-root pairs are bounded exactly by fiber-size products (bijectivity of
       (B_t, B_t') verified exhaustively); all remaining pairs are <= 4 by Bezout.
       The structural method is cross-validated against FULL exhaustive analysis at m=3,4.
"""
import ast
import sys
import itertools
import random
from collections import Counter, defaultdict

# ----------------------------------------------------------------------------
# GF(2^m) arithmetic (polynomial basis, carry-less, exact integers)
# ----------------------------------------------------------------------------
IRRED = {
    1: 0b11,        # x + 1
    2: 0b111,       # x^2 + x + 1
    3: 0b1011,      # x^3 + x + 1
    4: 0b10011,     # x^4 + x + 1
    5: 0b100101,    # x^5 + x^2 + 1
    6: 0b1000011,   # x^6 + x + 1
    7: 0b10000011,  # x^7 + x + 1
}


def cl_mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def cl_rem(a, b):
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db and a:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def cl_divides(g, f):
    return cl_rem(f, g) == 0


def is_irreducible(poly, m):
    if poly.bit_length() - 1 != m:
        return False
    for d in range(1, m // 2 + 1):
        for low in range(1 << d):
            g = (1 << d) | low
            if cl_divides(g, poly):
                return False
    return True


def gf_mul_raw(a, b, poly, m):
    r = 0
    top = 1 << m
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & top:
            a ^= poly
    return r


class Field:
    def __init__(self, m):
        self.m = m
        self.q = 1 << m
        self.poly = IRRED[m]
        if not is_irreducible(self.poly, m):
            raise ValueError("reducible modulus for m=%d" % m)
        q = self.q
        self.mul = [[0] * q for _ in range(q)]
        for a in range(q):
            row = self.mul[a]
            for b in range(q):
                row[b] = gf_mul_raw(a, b, self.poly, m)
        self.sq = [self.mul[a][a] for a in range(q)]
        self.cube = [self.mul[self.sq[a]][a] for a in range(q)]
        # f(x,y) = x^3 + x y^2 + y^3
        self.f = [[self.cube[x] ^ self.mul[x][self.sq[y]] ^ self.cube[y]
                   for y in range(q)] for x in range(q)]

    def D(self, x, y, a, b):
        # ground truth: f(x+a, y+b) + f(x,y)
        return self.f[x ^ a][y ^ b] ^ self.f[x][y]

    def D_formula(self, x, y, a, b):
        m = self.mul
        return (m[a][self.sq[x]] ^ m[a ^ b][self.sq[y]]
                ^ m[self.sq[a] ^ self.sq[b]][x] ^ m[self.sq[b]][y]
                ^ self.f[a][b])

    def Q(self, x, y, a, b):
        # gamma-free part: D = Q + f(a,b)
        m = self.mul
        return (m[a][self.sq[x]] ^ m[a ^ b][self.sq[y]]
                ^ m[self.sq[a] ^ self.sq[b]][x] ^ m[self.sq[b]][y])

    def vec(self, u, v, w):
        return u | (v << self.m) | (w << (2 * self.m))


def rank_f2(vecs):
    basis = []
    for v in vecs:
        cur = v
        for b in basis:
            cur = min(cur, cur ^ b)
        if cur:
            basis.append(cur)
            basis.sort(reverse=True)
    return len(basis)


def basis_f2(vecs):
    basis = []
    for v in vecs:
        cur = v
        for b in basis:
            cur = min(cur, cur ^ b)
        if cur:
            basis.append(cur)
            basis.sort(reverse=True)
    return basis


# ----------------------------------------------------------------------------
# Symbolic GF(2)[a,b,x,y] proof of the derivative identity (valid for all m)
# ----------------------------------------------------------------------------
def p_add(p, q):
    return p ^ q  # sets of monomials; coeff in F_2


def p_mul(p, q):
    r = set()
    for m1 in p:
        for m2 in q:
            mon = tuple(m1[i] + m2[i] for i in range(4))
            if mon in r:
                r.remove(mon)
            else:
                r.add(mon)
    return frozenset(r)


def p_pow(p, n):
    r = frozenset({(0, 0, 0, 0)})
    for _ in range(n):
        r = p_mul(r, p)
    return r


def var(i):
    e = [0, 0, 0, 0]
    e[i] = 1
    return frozenset({tuple(e)})


def symbolic_identity():
    a, b, x, y = var(0), var(1), var(2), var(3)

    def f(X, Y):
        return p_add(p_add(p_pow(X, 3), p_mul(X, p_pow(Y, 2))), p_pow(Y, 3))

    # LHS = f(x+a, y+b) + f(x,y)
    lhs = p_add(f(p_add(x, a), p_add(y, b)), f(x, y))
    # RHS = a x^2 + (a+b) y^2 + (a^2+b^2) x + b^2 y + f(a,b)
    t1 = p_mul(a, p_pow(x, 2))
    t2 = p_mul(p_add(a, b), p_pow(y, 2))
    t3 = p_mul(p_add(p_pow(a, 2), p_pow(b, 2)), x)
    t4 = p_mul(p_pow(b, 2), y)
    rhs = p_add(p_add(p_add(p_add(t1, t2), t3), t4), f(a, b))
    return lhs == rhs, sorted(lhs), sorted(rhs)


# ----------------------------------------------------------------------------
# Singularity criteria (two independent formulations, cross-checked)
# ----------------------------------------------------------------------------
def sing_criterion(F, a, b):
    # conic aX^2+(a+b)Y^2+(a^2+b^2)XZ+b^2YZ+cZ^2 is singular iff a^5+a^4 b+b^5 = 0
    m = F.mul
    a2 = m[a][a]
    a4 = m[a2][a2]
    b2 = m[b][b]
    b4 = m[b2][b2]
    return m[a4][a] ^ m[a4][b] ^ m[b4][b]


def deg_dirs_criterion(F):
    q = F.q
    return [(a, b) for a in range(q) for b in range(q)
            if (a, b) != (0, 0) and sing_criterion(F, a, b) == 0]


_INV_CACHE = {}


def inv(F, a):
    key = (F.m, a)
    if key in _INV_CACHE:
        return _INV_CACHE[key]
    r = 1
    base = a
    e = F.q - 2
    while e:
        if e & 1:
            r = F.mul[r][base]
        base = F.mul[base][base]
        e >>= 1
    _INV_CACHE[key] = r
    return r


def deg_dirs_troot(F):
    # b != 0 and t = a/b satisfies t^5 + t^4 + 1 = 0
    deg = []
    q = F.q
    for a in range(q):
        for b in range(1, q):
            t = F.mul[a][inv(F, b)]
            t2 = F.mul[t][t]
            t3 = F.mul[t2][t]
            t4 = F.mul[t3][t]
            t5 = F.mul[t4][t]
            if t5 ^ t4 ^ 1 == 0:
                deg.append((a, b))
    return deg


def directions(F):
    return [(a, b) for a in range(F.q) for b in range(F.q) if (a, b) != (0, 0)]


# ----------------------------------------------------------------------------
# Exhaustive checks per field
# ----------------------------------------------------------------------------
def check_identity(F, pts=None):
    q = F.q
    if pts is None:
        pts = [(x, y) for x in range(q) for y in range(q)]
    for a in range(q):
        for b in range(q):
            for (x, y) in pts:
                if F.D(x, y, a, b) != F.D_formula(x, y, a, b):
                    return False, (a, b, x, y)
    return True, None


def q_injectivity_check(F):
    # distinct directions give distinct conic coefficient tuples (a, a+b, a^2+b^2, b^2)
    seen = set()
    for (a, b) in directions(F):
        key = (a, a ^ b, F.sq[a] ^ F.sq[b], F.sq[b])
        if key in seen:
            return False
        seen.add(key)
    return True


def line_params(F, a, b):
    # for a degenerate direction: t = a/b, B(x,y) = (t+1)^2 x + y,
    # Q_{(a,b)}(x,y) = b(t+1) B^2 + b^2 B   (exact line-splitting formula)
    t = F.mul[a][inv(F, b)]
    tp1 = t ^ 1
    Bc = F.mul[tp1][tp1]
    return t, tp1, Bc


def line_formula_check(F, deg, pts):
    # verify Q_{(a,b)}(p) = b(t+1) B(p)^2 + b^2 B(p) on the given points
    m = F.mul
    for (a, b) in deg:
        t, tp1, Bc = line_params(F, a, b)
        c2 = m[b][tp1]
        c1 = m[b][b]
        for (x, y) in pts:
            B = m[Bc][x] ^ y
            lhs = F.Q(x, y, a, b)
            rhs = m[c2][m[B][B]] ^ m[c1][B]
            if lhs != rhs:
                return False, (a, b, x, y)
    return True, None


def full_fast(F):
    """FULL exhaustive analysis over all unordered pairs of distinct nonzero
    directions: max common solutions and max faithful t, with witnesses."""
    q = F.q
    pts = [(x, y) for x in range(q) for y in range(q)]
    dirs = directions(F)
    Qall = [[F.Q(x, y, a, b) for (x, y) in pts] for (a, b) in dirs]
    n = len(dirs)
    maxc = 0
    maxt = 0
    wt = None
    for i in range(n):
        Q2 = Qall[i]
        a2, b2 = dirs[i]
        fab2 = F.f[a2][b2]
        for j in range(i + 1, n):
            Q3 = Qall[j]
            a3, b3 = dirs[j]
            c = Counter(zip(Q2, Q3))
            pm = max(c.values())
            if pm > maxc:
                maxc = pm
            if pm > maxt:
                groups = {}
                for idx, k in enumerate(zip(Q2, Q3)):
                    groups.setdefault(k, []).append(idx)
                for (c2, c3), idxs in groups.items():
                    sz = len(idxs)
                    if sz > maxc:
                        maxc = sz
                    if sz > maxt:
                        ga2 = c2 ^ fab2
                        ga3 = c3 ^ F.f[a3][b3]
                        vecs = [F.vec(a2, b2, ga2), F.vec(a3, b3, ga3)]
                        vecs += [F.vec(pts[idx][0], pts[idx][1],
                                       F.f[pts[idx][0]][pts[idx][1]]) for idx in idxs]
                        t = rank_f2(vecs) - 2
                        if t > maxt:
                            maxt = t
                            wt = (a2, b2, ga2, a3, b3, ga3,
                                  [pts[idx] for idx in idxs], t)
    return maxc, maxt, wt


def struct_same_t(F, deg):
    """Exact analysis of same-root degenerate direction pairs via the line
    formula. Returns (max_common, max_faithful_t, witness, class_sizes).
    Groups are unions of parallel lines B_t = z; class sizes are verified."""
    q = F.q
    byt = defaultdict(list)
    for (a, b) in deg:
        t = F.mul[a][inv(F, b)]
        byt[t].append(b)
    maxc = 0
    maxt = 0
    wit = None
    class_sizes = set()
    for t in sorted(byt.keys()):
        bs = sorted(byt[t])
        tp1 = t ^ 1
        Bc = F.mul[tp1][tp1]
        gs = {}
        for b in bs:
            c2 = F.mul[b][tp1]
            c1 = F.mul[b][b]
            gs[b] = [F.mul[c2][F.mul[z][z]] ^ F.mul[c1][z] for z in range(q)]
        LB = []
        for z in range(q):
            vecs = []
            for x in range(q):
                y = F.mul[Bc][x] ^ z
                vecs.append(F.vec(x, y, F.f[x][y]))
            LB.append(basis_f2(vecs))
        UBcache = {}

        def UB(zs):
            key = tuple(sorted(zs))
            if key not in UBcache:
                basis = []
                for z in key:
                    for v in LB[z]:
                        cur = v
                        for bb in basis:
                            cur = min(cur, cur ^ bb)
                        if cur:
                            basis.append(cur)
                            basis.sort(reverse=True)
                UBcache[key] = basis
            return UBcache[key]

        n = len(bs)
        for i in range(n):
            b2 = bs[i]
            g2 = gs[b2]
            f2 = F.f[F.mul[t][b2]][b2]
            for j in range(i + 1, n):
                b3 = bs[j]
                g3 = gs[b3]
                f3 = F.f[F.mul[t][b3]][b3]
                classes = {}
                for z in range(q):
                    classes.setdefault((g2[z], g3[z]), []).append(z)
                for (c2, c3), zs in classes.items():
                    class_sizes.add(len(zs))
                    sz = q * len(zs)
                    if sz > maxc:
                        maxc = sz
                    basis = UB(zs)
                    if len(basis) <= maxt:
                        continue
                    s2 = F.vec(F.mul[t][b2], b2, c2 ^ f2)
                    s3 = F.vec(F.mul[t][b3], b3, c3 ^ f3)
                    bas = list(basis)
                    for v in (s2, s3):
                        cur = v
                        for bb in bas:
                            cur = min(cur, cur ^ bb)
                        if cur:
                            bas.append(cur)
                            bas.sort(reverse=True)
                    tc = len(bas) - 2
                    if tc > maxt:
                        maxt = tc
                        wit = (t, b2, b3, c2 ^ f2, c3 ^ f3, sorted(zs), tc)
    return maxc, maxt, wit, sorted(class_sizes), len(byt)


def cross_root_analysis(F, deg):
    """Exact max common over cross-root degenerate pairs via fiber products.
    Requires: line formula (checked separately) and bijectivity of
    p |-> (B_{t1}(p), B_{t2}(p)) for distinct roots (checked here exhaustively)."""
    q = F.q
    byt = defaultdict(list)
    for (a, b) in deg:
        t = F.mul[a][inv(F, b)]
        byt[t].append(b)
    roots = sorted(byt.keys())
    # bijectivity check for every pair of distinct roots
    bij_ok = True
    for i in range(len(roots)):
        for j in range(i + 1, len(roots)):
            t1, t2 = roots[i], roots[j]
            Bc1 = F.mul[t1 ^ 1][t1 ^ 1]
            Bc2 = F.mul[t2 ^ 1][t2 ^ 1]
            seen = set()
            for x in range(q):
                for y in range(q):
                    seen.add((F.mul[Bc1][x] ^ y, F.mul[Bc2][x] ^ y))
            if len(seen) != q * q:
                bij_ok = False
    # max fiber size of g_b(z) = b(t+1) z^2 + b^2 z per degenerate direction
    maxfib = {}
    for t in roots:
        tp1 = t ^ 1
        for b in byt[t]:
            c2 = F.mul[b][tp1]
            c1 = F.mul[b][b]
            cnt = Counter(F.mul[c2][F.mul[z][z]] ^ F.mul[c1][z] for z in range(q))
            maxfib[(t, b)] = max(cnt.values())
    maxfib_global = max(maxfib.values()) if maxfib else 0
    # exact max common over cross-root pairs = maxfib product
    cross_max = 0
    for i in range(len(roots)):
        for j in range(i + 1, len(roots)):
            t1, t2 = roots[i], roots[j]
            m1 = max(maxfib[(t1, b)] for b in byt[t1])
            m2 = max(maxfib[(t2, b)] for b in byt[t2])
            if m1 * m2 > cross_max:
                cross_max = m1 * m2
    return bij_ok, maxfib_global, cross_max, len(roots)


def sample_pairs_brute(F, pairs):
    """Brute-force max common group size over an explicit list of direction pairs."""
    q = F.q
    pts = [(x, y) for x in range(q) for y in range(q)]
    maxc = 0
    for (d2, d3) in pairs:
        a2, b2 = d2
        a3, b3 = d3
        Q2 = [F.Q(x, y, a2, b2) for (x, y) in pts]
        Q3 = [F.Q(x, y, a3, b3) for (x, y) in pts]
        c = Counter(zip(Q2, Q3))
        v = max(c.values())
        if v > maxc:
            maxc = v
    return maxc


def classify_pairs(F, deg, want, limit, seed):
    """Deterministic sample of direction pairs of the wanted type:
    first `limit` in lexicographic order plus `limit` seeded-random ones.
    want in {'same_root_deg', 'cross_root_deg', 'mixed', 'nondeg'}."""
    q = F.q
    dirs = directions(F)
    degset = set(deg)
    rootof = {}
    for (a, b) in deg:
        rootof[(a, b)] = F.mul[a][inv(F, b)]

    def ptype(d2, d3):
        e2 = d2 in degset
        e3 = d3 in degset
        if e2 and e3:
            return 'same_root_deg' if rootof[d2] == rootof[d3] else 'cross_root_deg'
        if e2 or e3:
            return 'mixed'
        return 'nondeg'

    first = []
    n = len(dirs)
    for i in range(n):
        for j in range(i + 1, n):
            if ptype(dirs[i], dirs[j]) == want:
                first.append((dirs[i], dirs[j]))
                if len(first) >= limit:
                    break
        if len(first) >= limit:
            break
    rng = random.Random(seed)
    rand = []
    tries = 0
    while len(rand) < limit and tries < 200000:
        tries += 1
        i = rng.randrange(n)
        j = rng.randrange(n)
        if i == j:
            continue
        if i > j:
            i, j = j, i
        if ptype(dirs[i], dirs[j]) == want:
            rand.append((dirs[i], dirs[j]))
    return first + rand


def find_faithful_witness(F, target_t, dirs=None):
    """Search for a faithful K_{3,target_t}; return witness or None."""
    q = F.q
    pts = [(x, y) for x in range(q) for y in range(q)]
    if dirs is None:
        dirs = directions(F)
    n = len(dirs)
    for i in range(n):
        a2, b2 = dirs[i]
        Q2 = [F.Q(x, y, a2, b2) for (x, y) in pts]
        fab2 = F.f[a2][b2]
        for j in range(i + 1, n):
            a3, b3 = dirs[j]
            groups = {}
            for idx, (x, y) in enumerate(pts):
                key = (Q2[idx], F.Q(x, y, a3, b3))
                groups.setdefault(key, []).append((x, y))
            for (c2, c3), grp in groups.items():
                if len(grp) < target_t:
                    continue
                ga2 = c2 ^ fab2
                ga3 = c3 ^ F.f[a3][b3]
                vecs = [F.vec(a2, b2, ga2), F.vec(a3, b3, ga3)]
                vecs += [F.vec(x, y, F.f[x][y]) for (x, y) in grp]
                if rank_f2(vecs) - 2 >= target_t:
                    return (a2, b2, ga2, a3, b3, ga3, grp[:target_t], target_t)
    return None


def verify_witness_ground_truth(F, w):
    """Re-verify a witness (a2,b2,g2,a3,b3,g3, base_points, t) directly:
    every base point satisfies both derivative equations, every edge
    a_i + b_j lies in A, and rank({a_2,a_3} + base vectors) - 2 = t
    (so some t base points together with a_2,a_3 are independent)."""
    a2, b2, g2, a3, b3, g3, grp, t = w
    ok = True
    for (x, y) in grp:
        if F.D(x, y, a2, b2) != g2 or F.D(x, y, a3, b3) != g3:
            ok = False
        z = F.f[x][y]
        for (aa, bb, gg) in ((a2, b2, g2), (a3, b3, g3)):
            if F.f[x ^ aa][y ^ bb] != (z ^ gg):
                ok = False
    vecs = [F.vec(a2, b2, g2), F.vec(a3, b3, g3)]
    vecs += [F.vec(x, y, F.f[x][y]) for (x, y) in grp]
    r = rank_f2(vecs)
    return ok and (r - 2 == t) and (t <= len(grp))


# ----------------------------------------------------------------------------
# Alternative forms search (objective 2b): can any beat K_{3,5}?
# ----------------------------------------------------------------------------
def alt_max_common(m, form):
    F = Field(m)
    q = F.q
    if form == "cubic":
        fv = F.f
    elif form == "gold":      # f = x^3 (independent of y) -> degenerate, control
        fv = [[F.cube[x] for y in range(q)] for x in range(q)]
    elif form == "quartic":   # f = x^4 + x y^2 + y^3  (degree 4)
        fv = [[F.mul[F.sq[x]][F.sq[x]] ^ F.mul[x][F.sq[y]] ^ F.cube[y]
               for y in range(q)] for x in range(q)]
    elif form == "norm":      # f = x^3 + y^3 (no xy^2)
        fv = [[F.cube[x] ^ F.cube[y] for y in range(q)] for x in range(q)]
    elif form == "kasami":    # f = x^3 + x^2 y + y^3
        fv = [[F.cube[x] ^ F.mul[F.sq[x]][y] ^ F.cube[y] for y in range(q)] for x in range(q)]
    else:
        raise ValueError(form)
    pts = [(x, y) for x in range(q) for y in range(q)]
    dirs = directions(F)

    def Df(x, y, a, b):
        return fv[x ^ a][y ^ b] ^ fv[x][y]

    maxc = 0
    n = len(dirs)
    for i in range(n):
        a2, b2 = dirs[i]
        D2 = [Df(x, y, a2, b2) for (x, y) in pts]
        for j in range(i + 1, n):
            a3, b3 = dirs[j]
            cnt = Counter(D2[idx] * q + Df(pts[idx][0], pts[idx][1], a3, b3)
                          for idx in range(len(pts)))
            mc = max(cnt.values())
            if mc > maxc:
                maxc = mc
    return maxc


# ----------------------------------------------------------------------------
# AST self-audit: no float literals, no bare asserts, no em/en dashes
# ----------------------------------------------------------------------------
def self_audit(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    floats = 0
    asserts = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            floats += 1
        if isinstance(node, ast.Assert):
            asserts += 1
    bad_dash = ("\u2014" in src) or ("\u2013" in src)
    return floats, asserts, bad_dash


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ----------------------------------------------------------------------------
# Main driver
# ----------------------------------------------------------------------------
def main():
    out = []
    w = out.append
    w("=== binary matroidal KST exact verifier (zero-float, GF(2)) ===")
    fa, asserts, bad_dash = self_audit(__file__)
    w("self_audit: float_literals=%d bare_asserts=%d em_en_dash=%s" % (fa, asserts, bad_dash))
    if fa != 0 or asserts != 0 or bad_dash:
        w("SELF_AUDIT_FAIL")
        print("\n".join(out))
        return 1

    ok, lhs, rhs = symbolic_identity()
    w("C1_symbolic_derivative_identity_over_F2[a,b,x,y]: %s (|LHS|=%d |RHS|=%d)"
      % (ok, len(lhs), len(rhs)))
    if not ok:
        w("IDENTITY_FAIL")
        print("\n".join(out))
        return 1

    for m in range(1, 8):
        w("irreducible_modulus m=%d poly=%d : %s" % (m, IRRED[m], is_irreducible(IRRED[m], m)))

    w("--- per-field analysis ---")
    results = {}
    failures = []
    for m in range(2, 8):
        F = Field(m)
        q = F.q
        g = gcd(m, 6)
        degA = deg_dirs_criterion(F)
        degB = deg_dirs_troot(F)
        agree = (sorted(degA) == sorted(degB))
        deg = degA
        line = "m=%d gcd(m,6)=%d deg_dirs=%d (criterion_agree=%s)" % (m, g, len(deg), agree)
        if not agree:
            failures.append("m=%d deg criterion disagreement" % m)
        # derivative identity
        if m <= 4:
            idok, bad = check_identity(F)
            idstr = "exhaustive=%s" % idok
        else:
            spot = [(0, 0), (1, 2), (3, 1)]
            idok, bad = check_identity(F, pts=spot)
            idstr = "spot%d=%s" % (len(spot), idok)
        line += " identity_%s" % idstr
        if not idok:
            failures.append("m=%d identity fail at %s" % (m, bad))
        # conic coefficient injectivity (premise for Bezout bound)
        qinj = q_injectivity_check(F)
        line += " Q_injective=%s" % qinj
        if not qinj:
            failures.append("m=%d Q map not injective" % m)
        # line formula verification for degenerate directions
        if deg:
            if m <= 4:
                lpts = [(x, y) for x in range(q) for y in range(q)]
                lstr = "exhaustive"
            else:
                lpts = [(x, y) for x in range(8) for y in range(q)]
                lstr = "sample%d" % len(lpts)
            lok, lbad = line_formula_check(F, deg, lpts)
            line += " line_formula_%s=%s" % (lstr, lok)
            if not lok:
                failures.append("m=%d line formula fail at %s" % (m, lbad))

        if m <= 4:
            mc, mt, wt = full_fast(F)
            method = "FULL"
            # cross-validate the structural method against the exhaustive one
            smc, smt, swt, scs, sroots = struct_same_t(F, deg)
            line += " | struct_xcheck max_common=%d/%d same_root_faithful=%d class_sizes=%s" % (
                smc, mc, smt, scs)
            if smc != mc:
                failures.append("m=%d struct max_common %d != full %d" % (m, smc, mc))
            if m == 4 and smt != mt:
                failures.append("m=%d struct faithful %d != full %d" % (m, smt, mt))
            if wt is not None:
                vok = verify_witness_ground_truth(F, wt)
                line += " | witness_ground_truth=%s" % vok
                if not vok:
                    failures.append("m=%d witness ground truth fail" % m)
                a2, b2, g2, a3, b3, g3, grp, t = wt
                line += " | K3,%d_witness shifts=(%d,%d,%d),(%d,%d,%d) nbase=%d" % (
                    t, a2, b2, g2, a3, b3, g3, len(grp))
        elif m in (5, 7):
            # no degenerate directions: all conics smooth hence irreducible;
            # distinct irreducible conics meet in <= 4 points (Bezout).
            if deg:
                failures.append("m=%d expected zero degenerate dirs, got %d" % (m, len(deg)))
            wf = find_faithful_witness(F, 4)
            vok = verify_witness_ground_truth(F, wf) if wf else False
            # deterministic sample confirmation of the <= 4 bound
            sp = classify_pairs(F, deg, 'nondeg', 120 if m == 5 else 40, 20261229 + m)
            smc = sample_pairs_brute(F, sp)
            mc = 4 if (wf and smc <= 4) else None
            mt = 4 if (wf and vok) else None
            method = "BEZOUT+witness+sample"
            line += (" | STRUCT no_deg_dirs => max_common<=4 (Bezout); "
                     "K3,4_witness=%s ground_truth=%s sample_max=%d over %d pairs") % (
                         wf is not None, vok, smc, len(sp))
            if wf is None or not vok or smc > 4:
                failures.append("m=%d struct/witness/sample failure" % m)
            if wf:
                a2, b2, g2, a3, b3, g3, grp, t = wf
                line += " | K3,4_witness shifts=(%d,%d,%d),(%d,%d,%d) base=%s" % (
                    a2, b2, g2, a3, b3, g3, grp)
        else:
            # m = 6: degenerate directions exist; exact structural analysis
            smc, smt, swt, scs, sroots = struct_same_t(F, deg)
            bij_ok, maxfib, cross_max, nroots = cross_root_analysis(F, deg)
            line += (" | STRUCT same_root: max_common=%d faithful=%d roots=%d class_sizes=%s"
                     % (smc, smt, sroots, scs))
            line += " | cross_root: bijective=%s maxfib=%d exact_max=%d" % (
                bij_ok, maxfib, cross_max)
            if not bij_ok or maxfib > 2 or cross_max > 4:
                failures.append("m=6 cross-root analysis failure")
            if scs != [1]:
                failures.append("m=6 same-root class sizes %s != [1]" % scs)
            # sample confirmation for the remaining pair types (<= 4 by Bezout)
            samples = {}
            for want in ('cross_root_deg', 'mixed', 'nondeg'):
                sp = classify_pairs(F, deg, want, 60, 20261229 + len(want))
                samples[want] = (sample_pairs_brute(F, sp), len(sp))
            line += " | samples " + " ".join(
                "%s=max%d/%dp" % (k, v[0], v[1]) for k, v in sorted(samples.items()))
            for k, v in sorted(samples.items()):
                if v[0] > 4:
                    failures.append("m=6 sample %s exceeded 4: %d" % (k, v[0]))
            # same-root sample brute confirmation of the line-sharing phenomenon
            sp = classify_pairs(F, deg, 'same_root_deg', 20, 777)
            sbrute = sample_pairs_brute(F, sp)
            line += " | same_root_sample_brute=max%d/%dp" % (sbrute, len(sp))
            if sbrute != q:
                failures.append("m=6 same-root brute sample %d != q=%d" % (sbrute, q))
            # ground-truth re-verification of the structural faithful witness
            t0, b2, b3, g2, g3, zs, tc = swt
            a2 = F.mul[t0][b2]
            a3 = F.mul[t0][b3]
            Bc = F.mul[t0 ^ 1][t0 ^ 1]
            grp = [(x, F.mul[Bc][x] ^ zs[0]) for x in range(q)]
            wdir = (a2, b2, g2, a3, b3, g3, grp, tc)
            vok = verify_witness_ground_truth(F, wdir)
            line += " | K3,%d_witness_ground_truth=%s (root t=%d b=(%d,%d) z=%s)" % (
                tc, vok, t0, b2, b3, zs)
            if not vok:
                failures.append("m=6 structural witness ground truth fail")
            mc = max(smc, cross_max, 4)
            mt = max(smt, 4)
            method = "STRUCT"
        results[m] = (mc, mt, method, len(deg))
        w(line)

    w("--- summary table (m, gcd(m,6), deg_dirs, max_common, max_faithful_t, free) ---")
    w("|A_m| = 2^2m = 2^(2n/3) with n = 3m; Vec_2[K_{3,5}]-free iff max_faithful_t < 5")
    for m in range(2, 8):
        mc, mt, method, ndeg = results[m]
        w("m=%d gcd=%d deg=%d max_common=%s max_faithful_t=%s matroidal_K3,5_free=%s distinct_K3,5_free=%s method=%s" % (
            m, gcd(m, 6), ndeg, mc, mt, (mt is not None and mt < 5),
            (mc is not None and mc < 5), method))

    w("--- alternative forms search (objective 2b), max_common over distinct shifts ---")
    for m in (2, 3):
        for form in ("cubic", "norm", "kasami", "quartic", "gold"):
            mc = alt_max_common(m, form)
            w("m=%d form=%s max_common=%d beats_K3,5=%s" % (m, form, mc, mc <= 4))

    if failures:
        w("FAILURES: %s" % sorted(failures))
        w("=== END (RC=1) ===")
        print("\n".join(out))
        return 1
    w("ALL_CHECKS_PASSED")
    w("=== END (RC=0) ===")
    print("\n".join(out))
    return 0


if __name__ == "__main__":
    sys.exit(main())
