#!/usr/bin/env python3
"""Dual singular-locus sieve for the Witt carry class.

Exact integer arithmetic only (no floats).  Standard library only.

For a prime p, a shape (n_1, ..., n_d) and a dual tensor L over F_p, the
singular locus S(L) is the set of tuples (x_1, ..., x_d) of projective points
(first nonzero coordinate 1) such that every contraction of L with all but one
of the x_m vanishes.  Every tuple U of points of S(L) has L in T(U)^perp.

For a multiplicity vector n on S(L) with sum_a n_a t_a = 0 mod p (that is,
n in K(L) = ker M_L), the carry pairing is

    <L, kappa(n)> = sum_a n_a c_a  (mod p),   c_a = L~(x~_a) / p,

where L~ and x~_a are the 0..p-1 integer lifts (proved in the Lean library as
`pairing_carry_eq_sum`).  So the pairing is a linear functional on K(L), and it
vanishes on K(L) exactly when the row vector c lies in the row space of M_L.
One rank comparison per L decides every Delta at once.

For p = 2 the script also evaluates the quadratic form
    Q_L(x) = sum_{a<b} x_a x_b <L, t_a o t_b>
of the problem statement on sampled kernel vectors and pairs of them, and the
direct carry <L, (sum_a x_a t~_a)/p>, and checks that all three agree.

Usage:
    python3 -I -B dual_sieve.py            # full receipt (slow: about an hour)
    python3 -I -B dual_sieve.py quick      # small shapes only
    python3 -I -B dual_sieve.py JOB ...    # named jobs, see JOBS below
"""

import itertools
import random
import sys


class SieveError(Exception):
    """Raised when an internal consistency check fails."""


def check(cond, msg):
    if not cond:
        raise SieveError(msg)


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def proj_points(n, p):
    """Nonzero vectors of F_p^n whose first nonzero coordinate is 1."""
    pts = []
    for v in itertools.product(range(p), repeat=n):
        nz = [x for x in v if x]
        if nz and nz[0] == 1:
            pts.append(v)
    return pts


def contract(T, shape, j, x, p):
    """Contract mode j of the flat tensor T with the vector x (mod p)."""
    pre = prod(shape[:j])
    n = shape[j]
    post = prod(shape[j + 1:])
    out = [0] * (pre * post)
    for a in range(pre):
        base = a * n * post
        ob = a * post
        for k in range(n):
            xk = x[k]
            if xk:
                off = base + k * post
                for b in range(post):
                    out[ob + b] += xk * T[off + b]
    return [v % p for v in out], shape[:j] + shape[j + 1:]


def zero_set(L, shape, P, p, keep):
    """Index tuples (ascending mode order, mode `keep` omitted) whose contraction
    of L with all modes except `keep` vanishes."""
    d = len(shape)
    others = [j for j in range(d) if j != keep][::-1]
    res = set()

    def rec(T, sh, level, chosen):
        if level == len(others):
            if not any(T):
                res.add(tuple(reversed(chosen)))
            return
        j = others[level]
        for idx, x in enumerate(P[j]):
            T2, sh2 = contract(T, sh, j, x, p)
            rec(T2, sh2, level + 1, chosen + [idx])

    rec(L, shape, 0, [])
    return res


def singular_locus(L, shape, P, p):
    d = len(shape)
    Z = [zero_set(L, shape, P, p, m) for m in range(d)]
    sig = []
    for rest in sorted(Z[0]):
        for i0 in range(len(P[0])):
            x = (i0,) + rest
            if all(x[:m] + x[m + 1:] in Z[m] for m in range(1, d)):
                sig.append(x)
    return sig


def outer(vecs):
    """Flat outer product of integer vectors (row-major, exact integers)."""
    out = [1]
    for v in vecs:
        out = [a * b for a in out for b in v]
    return out


def trilinear_value(L, vecs):
    """Exact integer value L~(x_1, ..., x_d) = <L~, x_1 o ... o x_d>."""
    t = outer(vecs)
    return sum(a * b for a, b in zip(L, t))


# ---------------------------------------------------------------- linear algebra

def rank_and_test_f2(rows, c):
    """rows, c: Python ints used as bit sets over the points.  Returns
    (rank of rows, True iff c lies in their span)."""
    basis = {}
    for r in rows:
        while r:
            h = r.bit_length() - 1
            if h in basis:
                r ^= basis[h]
            else:
                basis[h] = r
                break
    r = c
    while r:
        h = r.bit_length() - 1
        if h in basis:
            r ^= basis[h]
        else:
            return len(basis), False
    return len(basis), True


def rref(rows, ncols, p):
    """Reduced row echelon form over F_p.  Returns (reduced rows, pivot cols)."""
    A = [list(r) for r in rows]
    piv = []
    ri = 0
    for col in range(ncols):
        sel = None
        for k in range(ri, len(A)):
            if A[k][col] % p:
                sel = k
                break
        if sel is None:
            continue
        A[ri], A[sel] = A[sel], A[ri]
        inv = pow(A[ri][col], p - 2, p)
        A[ri] = [(v * inv) % p for v in A[ri]]
        for k in range(len(A)):
            if k != ri and A[k][col] % p:
                f = A[k][col]
                A[k] = [(a - f * b) % p for a, b in zip(A[k], A[ri])]
        piv.append(col)
        ri += 1
        if ri == len(A):
            break
    return A[:ri], piv


def kernel_basis(rows, ncols, p, limit):
    """Up to `limit` basis vectors of {x : rows . x = 0} over F_p."""
    R, piv = rref(rows, ncols, p)
    pivset = set(piv)
    out = []
    for f in range(ncols):
        if f in pivset:
            continue
        x = [0] * ncols
        x[f] = 1
        for r, pc in zip(R, piv):
            x[pc] = (-r[f]) % p
        out.append(x)
        if len(out) >= limit:
            break
    return out


def solve_witness(rows, c, ncols, p):
    """Some x with rows . x = 0 and c . x = 1 (assumes one exists)."""
    aug = [list(r) + [0] for r in rows] + [list(c) + [1]]
    R, piv = rref(aug, ncols + 1, p)
    check(ncols not in piv, "witness system inconsistent")
    x = [0] * ncols
    for r, pc in zip(R, piv):
        x[pc] = r[ncols] % p
    return x


# ---------------------------------------------------------------- one dual tensor

XCHK_MAX_POINTS = 600


class Context:
    def __init__(self, shape, p):
        self.shape = tuple(shape)
        self.p = p
        self.N = prod(shape)
        self.P = [proj_points(n, p) for n in shape]


def sieve_one(ctx, L, crosscheck=0):
    """Run the sieve on L.  Returns a dict with |S|, rank, dim K and the verdict.
    With crosscheck > 0, also compares the linear formula with the direct carry
    (and, for p = 2, with the quadratic form Q_L) on up to `crosscheck` kernel
    basis vectors and all pairs of them."""
    p, shape, N, P = ctx.p, ctx.shape, ctx.N, ctx.P
    sig = singular_locus(L, shape, P, p)
    m = len(sig)
    terms = []
    cvec = []
    for x in sig:
        vecs = [P[j][x[j]] for j in range(len(shape))]
        t = outer(vecs)
        val = trilinear_value(L, vecs)
        check(val % p == 0, "singular point with nonzero value")
        terms.append(t)
        cvec.append((val // p) % p)
    if p == 2:
        rows = [0] * N
        for a, t in enumerate(terms):
            bit = 1 << a
            for r in range(N):
                if t[r] & 1:
                    rows[r] |= bit
        cbits = 0
        for a, ca in enumerate(cvec):
            if ca:
                cbits |= 1 << a
        rank, ok = rank_and_test_f2(rows, cbits)
    else:
        rows = [[terms[a][r] % p for a in range(m)] for r in range(N)]
        R, piv = rref(rows, m, p)
        rank = len(piv)
        R2, piv2 = rref(rows + [cvec], m, p)
        ok = len(piv2) == rank
    res = {"sigma": m, "rank": rank, "dimK": m - rank, "hit": not ok}
    if not ok:
        rowsl = [[terms[a][r] % p for a in range(m)] for r in range(N)]
        x = solve_witness(rowsl, cvec, m, p)
        res["witness"] = [(sig[a], x[a]) for a in range(m) if x[a]]
    if crosscheck and 0 < m <= XCHK_MAX_POINTS:
        rowsl = [[terms[a][r] % p for a in range(m)] for r in range(N)]
        kb = kernel_basis(rowsl, m, p, crosscheck)
        vals = []
        for x in kb:
            vals.append(direct_checks(ctx, L, terms, cvec, x))
        for i in range(len(kb)):
            for j in range(i + 1, len(kb)):
                y = [(a + b) % p for a, b in zip(kb[i], kb[j])]
                v = direct_checks(ctx, L, terms, cvec, y)
                check(v == (vals[i] + vals[j]) % p, "pairing not additive on K")
        res["checked"] = len(kb)
    return res


def direct_checks(ctx, L, terms, cvec, x):
    """For a kernel vector x (entries 0..p-1 used as multiplicities), compare the
    direct carry pairing <L, (sum x_a t~_a)/p> with sum x_a c_a, and for p = 2
    with Q_L(x).  Returns the common value mod p."""
    p, N = ctx.p, ctx.N
    S = [0] * N
    for a, xa in enumerate(x):
        if xa:
            t = terms[a]
            for r in range(N):
                S[r] += xa * t[r]
    check(all(s % p == 0 for s in S), "kernel vector is not cancelling")
    direct = sum(L[r] * (S[r] // p) for r in range(N)) % p
    lin = sum(xa * ca for xa, ca in zip(x, cvec)) % p
    check(direct == lin, "linear formula disagrees with direct carry")
    if p == 2:
        supp = [a for a, xa in enumerate(x) if xa]
        q = 0
        for i in range(len(supp)):
            ta = terms[supp[i]]
            for j in range(i + 1, len(supp)):
                tb = terms[supp[j]]
                q += sum(L[r] * ta[r] * tb[r] for r in range(N))
        check(q % 2 == direct, "quadratic form disagrees with direct carry")
    return direct


# ---------------------------------------------------------------- dual tensor families

def all_tensors(N, p):
    for v in itertools.product(range(p), repeat=N):
        yield list(v)


def subspaces(dim_ambient, max_dim, p):
    """All subspaces of F_p^dim_ambient of dimension <= max_dim, each as its RREF
    basis (list of row vectors)."""
    yield []
    for k in range(1, max_dim + 1):
        for pivots in itertools.combinations(range(dim_ambient), k):
            free = []
            for r, pc in enumerate(pivots):
                for col in range(pc + 1, dim_ambient):
                    if col not in pivots:
                        free.append((r, col))
            for vals in itertools.product(range(p), repeat=len(free)):
                rows = [[0] * dim_ambient for _ in range(k)]
                for r, pc in enumerate(pivots):
                    rows[r][pc] = 1
                for (r, col), v in zip(free, vals):
                    rows[r][col] = v
                yield rows


def slice_reduced(shape, p):
    """One dual tensor per GL(n_d)-orbit class of slice spans along the last mode.
    The last-mode slices are the RREF rows of a subspace of F_p^(N/n_d) of
    dimension <= n_d, padded with zero slices.  Every tensor is GL(n_d)-equivalent
    to exactly one of these, and the sieve verdict is GL-invariant."""
    nd = shape[-1]
    M = prod(shape[:-1])
    for rows in subspaces(M, nd, p):
        sl = rows + [[0] * M for _ in range(nd - len(rows))]
        L = [0] * (M * nd)
        for k in range(nd):
            for a in range(M):
                L[a * nd + k] = sl[k][a]
        yield L


def rank_one(vecs):
    return outer(vecs)


def add_mod(A, B, p):
    return [(a + b) % p for a, b in zip(A, B)]


def structured(shape, p, rng, count):
    """Structured and random dual tensors for larger shapes."""
    N = prod(shape)
    d = len(shape)
    fams = []

    def rand_vec(n):
        while True:
            v = [rng.randrange(p) for _ in range(n)]
            if any(v):
                return v

    def low_rank(r):
        L = [0] * N
        for _ in range(r):
            L = add_mod(L, rank_one([rand_vec(n) for n in shape]), p)
        return L

    def sparse(w):
        L = [0] * N
        for idx in rng.sample(range(N), w):
            L[idx] = 1 + rng.randrange(p - 1)
        return L

    def block(sub):
        L = [0] * N
        st = [prod(shape[j + 1:]) for j in range(d)]
        for idx in itertools.product(*[range(s) for s in sub]):
            if rng.randrange(2):
                L[sum(i * s for i, s in zip(idx, st))] = 1 + rng.randrange(p - 1)
        return L

    def from_fibre(delta):
        """Uniform element of T(U)^perp for random points U, so U lies in S(L)."""
        pts = [[rand_vec(n) for n in shape] for _ in range(delta)]
        gens = []
        for vecs in pts:
            for m in range(d):
                for e in range(shape[m]):
                    unit = [1 if i == e else 0 for i in range(shape[m])]
                    gens.append(outer(vecs[:m] + [unit] + vecs[m + 1:]))
        gens = [[g % p for g in row] for row in gens]
        kb = kernel_basis(gens, N, p, N)
        L = [0] * N
        for b in kb:
            L = add_mod(L, [rng.randrange(p) * x for x in b], p)
        return L

    def index_tensor(f):
        L = [0] * N
        for idx in itertools.product(*[range(n) for n in shape]):
            if f(idx):
                st = 0
                for j in range(d):
                    st = st * shape[j] + idx[j]
                L[st] = 1
        return L

    named = []
    named.append(("unit", index_tensor(lambda t: len(set(t)) == 1)))
    named.append(("sum0", index_tensor(lambda t: sum(t) % min(shape) == 0)))
    named.append(("xor0", index_tensor(lambda t: _xor(t) == 0)))
    named.append(("W", index_tensor(lambda t: sorted(t)[:-1] == [0] * (d - 1) and sorted(t)[-1] == 1)))
    named.append(("allones", [1] * N))
    if d == 3 and shape[0] == shape[1] == shape[2] == 4:
        named.append(("matmul222", matmul_tensor(2)))
        named.append(("gf16mul", gf_mult_tensor()))
    for name, L in named:
        fams.append((name, L))
    for _ in range(count):
        kind = rng.randrange(5)
        if kind == 0:
            fams.append(("lowrank", low_rank(1 + rng.randrange(5))))
        elif kind == 1:
            fams.append(("sparse", sparse(1 + rng.randrange(min(N, 10)))))
        elif kind == 2:
            sub = [1 + rng.randrange(n) for n in shape]
            fams.append(("block", block(sub)))
        elif kind == 3:
            fams.append(("fibre", from_fibre(2 + rng.randrange(5))))
        else:
            fams.append(("dense", [rng.randrange(p) for _ in range(N)]))
    return fams


def _xor(t):
    r = 0
    for x in t:
        r ^= x
    return r


def matmul_tensor(n):
    """<n,n,n> matrix multiplication tensor, modes indexed by (i,j),(j,k),(k,i)."""
    m = n * n
    L = [0] * (m * m * m)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                a = i * n + j
                b = j * n + k
                c = k * n + i
                L[(a * m + b) * m + c] = 1
    return L


def gf_mult_tensor():
    """Structure tensor of multiplication in GF(16) = F_2[t]/(t^4 + t + 1):
    L[i][j][k] = coefficient of t^k in t^i * t^j."""
    L = [0] * 64
    for i in range(4):
        for j in range(4):
            v = 1 << (i + j)
            for deg in range(6, 3, -1):
                if v >> deg & 1:
                    v ^= 0b10011 << (deg - 4)
            for k in range(4):
                if v >> k & 1:
                    L[(i * 4 + j) * 4 + k] = 1
    return L


# ---------------------------------------------------------------- jobs

class Tally:
    def __init__(self, label):
        self.label = label
        self.count = 0
        self.max_sigma = 0
        self.max_dimK = 0
        self.nonzeroK = 0
        self.hits = 0
        self.checked = 0
        self.first_hit = None

    def add(self, res):
        self.count += 1
        self.max_sigma = max(self.max_sigma, res["sigma"])
        self.max_dimK = max(self.max_dimK, res["dimK"])
        if res["dimK"]:
            self.nonzeroK += 1
        self.checked += res.get("checked", 0)
        if res["hit"]:
            self.hits += 1
            if self.first_hit is None:
                self.first_hit = res["witness"]

    def line(self):
        s = "%-34s duals=%-8d max|S|=%-6d maxdimK=%-6d dimK>0=%-8d xchk=%-6d hits=%d" % (
            self.label, self.count, self.max_sigma, self.max_dimK, self.nonzeroK,
            self.checked, self.hits)
        if self.first_hit is not None:
            s += "  witness=" + repr(self.first_hit)
        return s


def run_job(name, shape, p, mode, count=0, seed=0, xchk_every=0):
    ctx = Context(shape, p)
    label = "%s p=%d %s" % ("x".join(map(str, shape)), p, mode)
    tally = Tally(label)
    if mode == "all":
        gen = ((None, L) for L in all_tensors(ctx.N, p))
    elif mode == "slices":
        gen = ((None, L) for L in slice_reduced(shape, p))
    else:
        rng = random.Random(seed)
        gen = iter(structured(shape, p, rng, count))
    for idx, (_, L) in enumerate(gen):
        xc = 4 if (xchk_every and idx % xchk_every == 0) else 0
        tally.add(sieve_one(ctx, L, crosscheck=xc))
    return tally


JOBS = {
    # name: (shape, p, mode, count, seed, crosscheck stride)
    "o3_222_f2": ((2, 2, 2), 2, "all", 0, 0, 1),
    "o3_223_f2": ((2, 2, 3), 2, "all", 0, 0, 7),
    "o3_233_f2": ((2, 3, 3), 2, "slices", 0, 0, 97),
    "o3_333_f2": ((3, 3, 3), 2, "slices", 0, 0, 997),
    "o3_344_f2": ((3, 4, 4), 2, "structured", 10000, 344, 11),
    "o3_444_f2": ((4, 4, 4), 2, "structured", 30000, 444, 11),
    "o3_445_f2": ((4, 4, 5), 2, "structured", 8000, 445, 11),
    "o3_555_f2": ((5, 5, 5), 2, "structured", 4000, 555, 11),
    "o4_2222_f2": ((2, 2, 2, 2), 2, "all", 0, 0, 101),
    "o4_2223_f2": ((2, 2, 2, 3), 2, "slices", 0, 0, 997),
    "o4_2233_f2": ((2, 2, 3, 3), 2, "structured", 20000, 2233, 11),
    "o4_3333_f2": ((3, 3, 3, 3), 2, "structured", 8000, 3333, 11),
    "o3_222_f3": ((2, 2, 2), 3, "all", 0, 0, 13),
    "o3_223_f3": ((2, 2, 3), 3, "slices", 0, 0, 13),
    "o3_233_f3": ((2, 3, 3), 3, "slices", 0, 0, 97),
    "o3_333_f3": ((3, 3, 3), 3, "structured", 20000, 3333, 11),
    "o4_2222_f3": ((2, 2, 2, 2), 3, "slices", 0, 0, 997),
    "o3_222_f5": ((2, 2, 2), 5, "slices", 0, 0, 7),
}

QUICK = ["o3_222_f2", "o3_223_f2", "o3_222_f3", "o4_2222_f2"]


def main(argv):
    names = argv[1:] or list(JOBS)
    if names == ["quick"]:
        names = QUICK
    total_hits = 0
    for nm in names:
        check(nm in JOBS, "unknown job " + nm)
        shape, p, mode, count, seed, xs = JOBS[nm]
        t = run_job(nm, shape, p, mode, count, seed, xs)
        print(t.line(), flush=True)
        total_hits += t.hits
    print("TOTAL HITS %d" % total_hits)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except SieveError as e:
        print("SIEVE ERROR: %s" % e)
        sys.exit(1)
