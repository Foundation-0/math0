#!/usr/bin/env python3
"""Independent verifier for the delta-3 mod-p residue set L3 (pure stdlib, Python 3.10+).

Tensors over F_p are encoded as integer keys:
  p = 2: bit idx set iff entry idx is 1.
  p = 3: bitsliced, key = lo | (hi << N), lo marks entries equal to 1, hi entries equal to 2.
Entry index of (i, j, k) is i*n2*n3 + j*n3 + k.

L3 = S3 u B u C_1 u C_2 u C_3 (see task statement). No bare asserts are used;
every check prints PASS or FAIL and the exit code is 1 if any check fails.
"""
import itertools
import random
import sys

FAILS = []


def check(cond, msg):
    if cond:
        print("PASS " + msg)
    else:
        print("FAIL " + msg)
        FAILS.append(msg)


# ---------------------------------------------------------------- field / keys

class TF:
    """Tensor space F_p^{n1 x n2 x n3} with key encoding."""

    def __init__(self, p, dims):
        self.p = p
        self.dims = dims
        self.N = dims[0] * dims[1] * dims[2]
        self.M = (1 << self.N) - 1

    def enc(self, vals):
        if self.p == 2:
            k = 0
            for idx, x in enumerate(vals):
                if x % 2:
                    k |= 1 << idx
            return k
        lo = hi = 0
        for idx, x in enumerate(vals):
            x %= 3
            if x == 1:
                lo |= 1 << idx
            elif x == 2:
                hi |= 1 << idx
        return lo | (hi << self.N)

    def dec(self, k):
        if self.p == 2:
            return [(k >> i) & 1 for i in range(self.N)]
        lo = k & self.M
        hi = k >> self.N
        return [((lo >> i) & 1) + 2 * ((hi >> i) & 1) for i in range(self.N)]

    def add(self, x, y):
        if self.p == 2:
            return x ^ y
        N = self.N
        M = self.M
        a1 = x & M
        a2 = x >> N
        b1 = y & M
        b2 = y >> N
        nb = ~(b1 | b2)
        na = ~(a1 | a2)
        s1 = (a1 & nb) | (b1 & na) | (a2 & b2)
        s2 = (a2 & nb) | (b2 & na) | (a1 & b1)
        return s1 | (s2 << N)

    def neg(self, x):
        if self.p == 2:
            return x
        return (x >> self.N) | ((x & self.M) << self.N)

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def dot(self, h, t):
        if self.p == 2:
            return (h & t).bit_count() & 1
        M = self.M
        N = self.N
        h1 = h & M
        h2 = h >> N
        t1 = t & M
        t2 = t >> N
        return ((h1 & t1).bit_count() + (h2 & t2).bit_count()
                + 2 * ((h1 & t2).bit_count() + (h2 & t1).bit_count())) % 3

    def outer(self, x, y, z):
        vals = []
        for i in range(self.dims[0]):
            for j in range(self.dims[1]):
                for k in range(self.dims[2]):
                    vals.append(x[i] * y[j] * z[k])
        return self.enc(vals)

    def place(self, d):
        return self.outer(d[0], d[1], d[2])


def all_vecs(p, n):
    return [list(v) for v in itertools.product(range(p), repeat=n)]


def nonzero_vecs(p, n):
    return [v for v in all_vecs(p, n) if any(v)]


def proj_vecs(p, n):
    out = []
    for v in nonzero_vecs(p, n):
        first = [x for x in v if x][0]
        if first == 1:
            out.append(v)
    return out


def std_basis(n):
    return [[1 if i == j else 0 for i in range(n)] for j in range(n)]


def rank_mod(rows, p):
    rows = [list(r) for r in rows]
    if not rows:
        return 0
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
        if r == len(rows):
            break
    return r


def nullspace_mod(rows, ncols, p):
    """Basis of {h : row . h = 0 for all rows}."""
    rows = [[x % p for x in r] for r in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c]:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    basis = []
    for fc in range(ncols):
        if fc in pivots:
            continue
        h = [0] * ncols
        h[fc] = 1
        for ri, pc in enumerate(pivots):
            h[pc] = (-rows[ri][fc]) % p
        basis.append(h)
    return basis


def indep_keys(F, keys):
    kept = []
    rows = []
    for k in keys:
        cand = rows + [F.dec(k)]
        if rank_mod(cand, F.p) == len(cand):
            rows = cand
            kept.append(k)
    return kept


def span_list(F, gens):
    sp = [0]
    for g in gens:
        if F.p == 2:
            sp = sp + [s ^ g for s in sp]
        else:
            g2 = F.add(g, g)
            sp = sp + [F.add(s, g) for s in sp] + [F.add(s, g2) for s in sp]
    return sp


def subspaces2(p, n):
    """Bases of 2-dim subspaces of F_p^n (whole space if n <= 2)."""
    if n <= 2:
        return [std_basis(n)]
    seen = set()
    out = []
    P = proj_vecs(p, n)
    for a, b in itertools.combinations(P, 2):
        span = frozenset(tuple((s * x + t * y) % p for x, y in zip(a, b))
                         for s in range(p) for t in range(p))
        if span not in seen:
            seen.add(span)
            out.append([a, b])
    return out


def rank_one_nonzero(F):
    """Each nonzero rank-one tensor exactly once, with factors."""
    n1, n2, n3 = F.dims
    p = F.p
    out = {}
    for u in proj_vecs(p, n1):
        for v in proj_vecs(p, n2):
            for w in nonzero_vecs(p, n3):
                out[F.outer(u, v, w)] = (u, v, w)
    return out


def tangent_gens(F, u, v, w):
    n1, n2, n3 = F.dims
    g = [F.outer(e, v, w) for e in std_basis(n1)]
    g += [F.outer(u, e, w) for e in std_basis(n2)]
    g += [F.outer(u, v, e) for e in std_basis(n3)]
    return g


def c_spaces(F):
    """Yield (mode, generator keys) for all (u, v, W) defining C_mode."""
    p = F.p
    for m in range(3):
        q, r = [x for x in range(3) if x != m]
        for u in proj_vecs(p, F.dims[q]):
            for v in proj_vecs(p, F.dims[r]):
                for W in subspaces2(p, F.dims[m]):
                    gens = []
                    for e in std_basis(F.dims[m]):
                        gens.append(F.place({q: u, r: v, m: e}))
                    for w in W:
                        for e in std_basis(F.dims[q]):
                            gens.append(F.place({q: e, r: v, m: w}))
                        for e in std_basis(F.dims[r]):
                            gens.append(F.place({q: u, r: e, m: w}))
                    yield m, gens


def flat_ranks(F, T):
    n1, n2, n3 = F.dims
    vals = F.dec(T)
    A = lambda i, j, k: vals[i * n2 * n3 + j * n3 + k]
    m1 = [[A(i, j, k) for j in range(n2) for k in range(n3)] for i in range(n1)]
    m2 = [[A(i, j, k) for i in range(n1) for k in range(n3)] for j in range(n2)]
    m3 = [[A(i, j, k) for i in range(n1) for j in range(n2)] for k in range(n3)]
    return (rank_mod(m1, F.p), rank_mod(m2, F.p), rank_mod(m3, F.p))


def fmt(F, T):
    return "".join(str(x) for x in F.dec(T))


# ---------------------------------------------------------------- self test

def self_test_f3():
    F = TF(3, (1, 1, 2))
    bad = 0
    for a in range(9):
        for b in range(9):
            x = [a % 3, a // 3]
            y = [b % 3, b // 3]
            s = F.dec(F.add(F.enc(x), F.enc(y)))
            if s != [(x[0] + y[0]) % 3, (x[1] + y[1]) % 3]:
                bad += 1
            if F.dec(F.neg(F.enc(x))) != [(-x[0]) % 3, (-x[1]) % 3]:
                bad += 1
            d = F.dot(F.enc(x), F.enc(y))
            if d != (x[0] * y[0] + x[1] * y[1]) % 3:
                bad += 1
    check(bad == 0, "F_3 bitsliced add/neg/dot exhaustive self-test (errors=%d)" % bad)


# ---------------------------------------------------------------- check 1

def proportional(x, y, p):
    n = len(x)
    for i in range(n):
        for j in range(i + 1, n):
            if (x[i] * y[j] - x[j] * y[i]) % p:
                return False
    return True


def rigidity(p, dims):
    F = TF(p, dims)
    R1 = rank_one_nonzero(F)
    keys = sorted(R1)
    triples = 0
    viol = 0
    for a in keys:
        fa = R1[a]
        for b in keys:
            c = F.neg(F.add(a, b))
            if c not in R1:
                continue
            triples += 1
            fb = R1[b]
            fc = R1[c]
            good = 0
            for m in range(3):
                if (proportional(fa[m], fb[m], p) and proportional(fa[m], fc[m], p)
                        and proportional(fb[m], fc[m], p)):
                    good += 1
            if good < 2:
                viol += 1
    tag = "p=%d %dx%dx%d" % (p, dims[0], dims[1], dims[2])
    print("  rigidity %s: ordered zero-sum triples of nonzero rank-ones = %d, violations = %d"
          % (tag, triples, viol))
    check(viol == 0 and triples > 0, "rigidity lemma %s" % tag)


# ---------------------------------------------------------------- census

def census(p, dims, lowflat=False):
    F = TF(p, dims)
    size = (1 << F.N) if p == 2 else (1 << (2 * F.N))
    bm = bytearray(size)
    R1 = rank_one_nonzero(F)
    S1 = [0] + sorted(R1)
    add = F.add
    S2 = set()
    for a in S1:
        for b in S1:
            S2.add(add(a, b))
    if p == 2:
        for s in S2:
            for r in S1:
                bm[s ^ r] |= 1
    else:
        for s in S2:
            for r in S1:
                bm[add(s, r)] |= 1
    n1, n2, n3 = dims
    tan = set()
    for u in proj_vecs(p, n1):
        for v in proj_vecs(p, n2):
            for w in proj_vecs(p, n3):
                tan.update(span_list(F, indep_keys(F, tangent_gens(F, u, v, w))))
    for t in tan:
        for r in S1:
            bm[add(t, r)] |= 2
    for m, gens in c_spaces(F):
        for x in span_list(F, indep_keys(F, gens)):
            bm[x] |= 4
    if lowflat:
        # tensors with some flattening rank < 3 (3x3x3 only): T in H (x) rest, H a hyperplane
        for m in range(3):
            q, r = [x for x in range(3) if x != m]
            for H in subspaces2(p, dims[m]):
                gens = []
                for w in H:
                    for e in std_basis(dims[q]):
                        for f in std_basis(dims[r]):
                            gens.append(F.place({m: w, q: e, r: f}))
                for x in span_list(F, indep_keys(F, gens)):
                    bm[x] |= 8
    cnt = [bm.count(v) for v in range(16)]
    total = p ** F.N
    inS3 = sum(cnt[v] for v in range(16) if v & 1)
    inB = sum(cnt[v] for v in range(16) if v & 2)
    inC = sum(cnt[v] for v in range(16) if v & 4)
    inL3 = sum(cnt[v] for v in range(16) if v & 7)
    conly = sum(cnt[v] for v in range(16) if (v & 4) and not (v & 3))
    excl = total - inL3
    tag = "p=%d %dx%dx%d" % (p, dims[0], dims[1], dims[2])
    print("  census %s: total=%d |S3|=%d |B|=%d |C1uC2uC3|=%d |L3|=%d excluded=%d C_not_in_S3uB=%d"
          % (tag, total, inS3, inB, inC, inL3, excl, conly))
    res = {"F": F, "bm": bm, "excl": excl, "conly": conly, "R1": R1}
    if excl > 0 and p == 2:
        first = min(i for i in (bm.find(0), bm.find(8)) if i >= 0)
        print("    first excluded tensor (entries in (i,j,k) order) = %s, flattening ranks = %s"
              % (fmt(F, first), flat_ranks(F, first)))
        res["first"] = first
    if lowflat:
        ex333 = cnt[0]
        print("    excluded with flattening ranks exactly (3,3,3) = %d" % ex333)
        res["ex333"] = ex333
        if ex333:
            t = bm.find(0)
            fr = flat_ranks(F, t)
            print("    first such tensor = %s, recomputed flattening ranks = %s" % (fmt(F, t), fr))
            check(fr == (3, 3, 3), "%s first excluded (3,3,3) tensor has flattening ranks (3,3,3)" % tag)
    return res


# ---------------------------------------------------------------- 3x3x3 membership tests

class Members333:
    """Membership tests in S3, B, C_m for 3x3x3 over F_p, independent of the census."""

    def __init__(self, p):
        self.p = p
        F = TF(p, (3, 3, 3))
        self.F = F
        self.R1 = rank_one_nonzero(F)
        self.S1 = [0] + sorted(self.R1)
        tan = set()
        for u in proj_vecs(p, 3):
            for v in proj_vecs(p, 3):
                for w in proj_vecs(p, 3):
                    tan.update(span_list(F, indep_keys(F, tangent_gens(F, u, v, w))))
        self.tan = tan
        self.ann = []
        for m, gens in c_spaces(F):
            rows = [F.dec(g) for g in gens]
            hs = nullspace_mod(rows, F.N, p)
            self.ann.append((m, [F.enc(h) for h in hs]))
        # rank-one 3x3 matrices (as tuples, length 9)
        r1m = set()
        for u in proj_vecs(p, 3):
            for v in nonzero_vecs(p, 3):
                r1m.add(tuple((u[i] * v[j]) % p for i in range(3) for j in range(3)))
        self.r1m = r1m
        self.r1m_list = sorted(r1m)

    def _span_elems(self, basis):
        p = self.p
        out = []
        for co in itertools.product(range(p), repeat=len(basis)):
            out.append(tuple(sum(c * b[i] for c, b in zip(co, basis)) % p for i in range(9)))
        return out

    def _indep_rank_ones(self, basis):
        ones = [e for e in self._span_elems(basis) if e in self.r1m]
        return rank_mod(ones, self.p) if ones else 0

    def in_S3(self, T):
        """Exact S3 test via mode-3 slice span V (dimension d).
        d = 3: T in S3 iff V contains 3 independent rank-one matrices.
        d = 2: iff V contains 2 independent rank-ones, or V + <R> (R rank-one not in V)
               contains 3 independent rank-ones.
        d <= 1: rank T = matrix rank of the slice generator <= 3, always in S3."""
        p = self.p
        vals = self.F.dec(T)
        slices = [[vals[i * 9 + j * 3 + k] for i in range(3) for j in range(3)] for k in range(3)]
        basis = []
        for s in slices:
            if rank_mod(basis + [s], p) == len(basis) + 1:
                basis.append(s)
        d = len(basis)
        if d <= 1:
            return True
        if d == 3:
            return self._indep_rank_ones(basis) >= 3
        if self._indep_rank_ones(basis) >= 2:
            return True
        for R in self.r1m_list:
            ext = basis + [list(R)]
            if rank_mod(ext, p) < 3:
                continue
            if self._indep_rank_ones(ext) >= 3:
                return True
        return False

    def in_B(self, T):
        F = self.F
        tan = self.tan
        for r in self.S1:
            if F.sub(T, r) in tan:
                return True
        return False

    def in_C(self, T, mode=None):
        F = self.F
        for m, hs in self.ann:
            if mode is not None and m != mode:
                continue
            ok = True
            for h in hs:
                if F.dot(h, T):
                    ok = False
                    break
            if ok:
                return True
        return False

    def in_L3(self, T):
        return self.in_S3(T) or self.in_B(T) or self.in_C(T)


def e3(i):
    return [1 if t == i else 0 for t in range(3)]


def ALG_vals():
    v = [0] * 27
    for (i, j, k) in [(0, 0, 0), (1, 0, 1), (0, 1, 1), (2, 0, 2), (0, 2, 2)]:
        v[i * 9 + j * 3 + k] = 1
    return v


def STR_vals():
    M0 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    M1 = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]
    M2 = [[0, 0, 0], [1, 0, 0], [0, 0, 0]]
    Ms = [M0, M1, M2]
    v = [0] * 27
    for i in range(3):
        for j in range(3):
            for k in range(3):
                v[i * 9 + j * 3 + k] = Ms[k][i][j]
    return v, Ms


def matmul(A, B, p):
    n = len(A)
    return [[sum(A[i][t] * B[t][j] for t in range(n)) % p for j in range(n)] for i in range(n)]


def adj3(A, p):
    def minor(i, j):
        rr = [r for r in range(3) if r != i]
        cc = [c for c in range(3) if c != j]
        return A[rr[0]][cc[0]] * A[rr[1]][cc[1]] - A[rr[0]][cc[1]] * A[rr[1]][cc[0]]
    return [[((-1) ** (i + j) * minor(j, i)) % p for j in range(3)] for i in range(3)]


def int_outer(a, b, c):
    return [a[i] * b[j] * c[k] for i in range(3) for j in range(3) for k in range(3)]


def residue(triples, p):
    X = [0] * 27
    for a, b, c in triples:
        for idx, x in enumerate(int_outer(a, b, c)):
            X[idx] += x
    if any(x % p for x in X):
        return None
    return [(x // p) % p for x in X]


def check_witnesses(p, mem, bm333):
    F = mem.F
    tag = "p=%d" % p
    ALG = F.enc(ALG_vals())
    c3 = mem.in_C(ALG, mode=2)
    s3 = mem.in_S3(ALG)
    b = mem.in_B(ALG)
    print("  ALG %s: in C_3=%s in S3=%s in B=%s flattening ranks=%s"
          % (tag, c3, s3, b, flat_ranks(F, ALG)))
    check(c3, "ALG in C_3 (%s)" % tag)
    check(not s3, "ALG not in S3 (%s)" % tag)
    check(not b, "ALG not in B = TanSp + S1 (%s)" % tag)
    if bm333 is not None:
        v = bm333[ALG]
        check((v & 4) and not (v & 3), "ALG census flags agree: in C, not in S3 u B (%s)" % tag)
    e0, e1, e2 = e3(0), e3(1), e3(2)
    padd = lambda x, y: [a + p * b for a, b in zip(x, y)]
    a1 = padd(e0, e1)
    a2 = padd(e0, e2)
    a3 = e0
    b1 = padd(e0, e1)
    b2 = padd(e0, e2)
    b3 = e0
    c1 = e1
    c2 = padd(e2, e0)
    c3v = [-(x + y) for x, y in zip(e1, e2)]
    R = residue([(a1, b1, c1), (a2, b2, c2), (a3, b3, c3v)], p)
    check(R is not None, "ALG integer lift: X = 0 mod p (%s)" % tag)
    check(R is not None and F.enc(R) == ALG, "ALG integer lift: X/p = ALG mod p (%s)" % tag)

    STRv, Ms = STR_vals()
    STR = F.enc(STRv)
    fr = flat_ranks(F, STR)
    A = adj3(Ms[0], p)
    K1 = matmul(matmul(Ms[1], A, p), Ms[2], p)
    K2 = matmul(matmul(Ms[2], A, p), Ms[1], p)
    K = [[(K1[i][j] - K2[i][j]) % p for j in range(3)] for i in range(3)]
    s3 = mem.in_S3(STR)
    b = mem.in_B(STR)
    cc = [mem.in_C(STR, mode=m) for m in range(3)]
    print("  STR %s: flattening ranks=%s Strassen commutator K=%s in S3=%s in B=%s in C_1,C_2,C_3=%s"
          % (tag, fr, K, s3, b, cc))
    check(fr == (3, 3, 3), "STR flattening ranks (3,3,3) (%s)" % tag)
    check(any(any(r) for r in K), "STR Strassen commutator nonzero (%s)" % tag)
    check(not s3 and not b and not any(cc), "STR not in L3 (%s)" % tag)
    if bm333 is not None:
        check((bm333[STR] & 7) == 0, "STR census flags agree: not in L3 (%s)" % tag)


# ---------------------------------------------------------------- check 4

def random_lifts(p, nper, member_fn, rng):
    def rv():
        return [rng.randrange(-2 * p, 2 * p + 1) for _ in range(3)]

    def nz():
        return rng.randrange(1, p)

    def pert(x):
        return [a + p * rng.randrange(-2, 3) for a in x]

    def inv(x):
        return pow(x % p, p - 2, p)

    stats = {}
    for branch in ("all_divisible", "one_div_two_cancel", "three_cancel"):
        ok = bad = nonzero_fail = 0
        for _ in range(nper):
            if branch == "all_divisible":
                trip = []
                for s in range(3):
                    f = [rv(), rv(), rv()]
                    t = rng.randrange(3)
                    f[t] = [p * x for x in f[t]]
                    trip.append(tuple(f))
            elif branch == "one_div_two_cancel":
                f = [rv(), rv(), rv()]
                t = rng.randrange(3)
                f[t] = [p * x for x in f[t]]
                a2, b2, c2 = rv(), rv(), rv()
                lam, mu = nz(), nz()
                nu = (-inv(lam * mu)) % p
                a3 = pert([lam * x for x in a2])
                b3 = pert([mu * x for x in b2])
                c3 = pert([nu * x for x in c2])
                trip = [tuple(f), (a2, b2, c2), (a3, b3, c3)]
            else:
                m = rng.randrange(3)
                q, r = [x for x in range(3) if x != m]
                u, v = rv(), rv()
                lams = [nz() for _ in range(3)]
                mus = [nz() for _ in range(3)]
                cs = [rv(), rv()]
                acc = [lams[0] * mus[0] * cs[0][i] + lams[1] * mus[1] * cs[1][i] for i in range(3)]
                k3 = inv(lams[2] * mus[2])
                cs.append([(-k3 * x) % p for x in acc])
                trip = []
                for s in range(3):
                    d = {q: pert([lams[s] * x for x in u]),
                         r: pert([mus[s] * x for x in v]),
                         m: pert(cs[s])}
                    trip.append((d[0], d[1], d[2]))
            R = residue(trip, p)
            if R is None:
                nonzero_fail += 1
                continue
            if member_fn(R):
                ok += 1
            else:
                bad += 1
        print("  lifts p=%d branch=%s: samples=%d R in L3=%d R not in L3=%d sum-not-0-mod-p=%d"
              % (p, branch, nper, ok, bad, nonzero_fail))
        check(bad == 0 and nonzero_fail == 0, "random lifts p=%d %s all in L3" % (p, branch))
        stats[branch] = (ok, bad)
    return stats


# ---------------------------------------------------------------- main

def main():
    print("verify_delta3.py: independent check of L3 = S3 u (TanSp+S1) u C_1 u C_2 u C_3")
    self_test_f3()

    print("[1] rigidity lemma")
    for p, dims in [(2, (2, 2, 2)), (2, (2, 2, 3)), (3, (2, 2, 2)), (3, (2, 2, 3)), (2, (3, 3, 3))]:
        rigidity(p, dims)
    print("  (3x3x3 over F_3 skipped: 4394^2 pairs is too slow in pure Python)")

    print("[5] census (run before [2]-[4] so the F_2 3x3x3 bitmap can be cross-checked)")
    smallest = None
    for dims in [(2, 2, 2), (2, 2, 3), (2, 3, 3)]:
        res = census(2, dims)
        if res["excl"] > 0 and smallest is None:
            smallest = "p=2 %dx%dx%d" % dims
    for dims in [(2, 2, 2), (2, 2, 3)]:
        res = census(3, dims)
        if res["excl"] > 0 and smallest is None:
            smallest = "p=3 %dx%dx%d" % dims
    print("  (p=3 sizes 2x3x3 and 3x3x3 skipped: universe 3^18 / 3^27 too large)")
    big = census(2, (3, 3, 3), lowflat=True)
    if big["excl"] > 0 and smallest is None:
        smallest = "p=2 3x3x3"
    print("  smallest size (in the order 2x2x2, 2x2x3, 2x3x3, 3x3x3) with an excluded tensor: %s"
          % smallest)
    bm = big["bm"]

    print("[2]+[3] witnesses ALG and STR")
    mems = {}
    for p in (2, 3):
        mems[p] = Members333(p)
        check_witnesses(p, mems[p], bm if p == 2 else None)
    print("  CONCLUSION: Branch C produces residues outside sigma_3 u (TanSp + S1) (ALG, p=2 and p=3).")

    print("[x] consistency of membership tests against the F_2 3x3x3 census bitmap")
    rng = random.Random(20261224)
    F2 = mems[2].F
    mism = 0
    nchk = 1500
    for _ in range(nchk):
        T = rng.getrandbits(27)
        if rng.random() < 0.5:
            # bias toward low-rank / structured tensors
            T = 0
            for _ in range(rng.randrange(1, 5)):
                T ^= rng.choice(mems[2].S1)
        v = bm[T]
        got = (1 if mems[2].in_S3(T) else 0) | (2 if mems[2].in_B(T) else 0) | (4 if mems[2].in_C(T) else 0)
        if got != (v & 7):
            mism += 1
    print("  random tensors compared: %d, flag mismatches: %d" % (nchk, mism))
    check(mism == 0, "independent S3/B/C tests agree with census bitmap on F_2 3x3x3")

    print("[4] random integer lifts, 3x3x3")
    random_lifts(2, 1500, lambda R: (bm[F2.enc(R)] & 7) != 0, rng)
    F3 = mems[3].F
    random_lifts(3, 400, lambda R: mems[3].in_L3(F3.enc(R)), rng)

    print("SUMMARY: %d check(s) failed" % len(FAILS))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
