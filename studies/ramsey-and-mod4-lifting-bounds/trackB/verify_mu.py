"""Independent exact F2 / integer checker for the Track B lifting obstruction.

Shares no code with mu.cpp.  Python big integers as F2 bit vectors (bit x <-> tensor entry
x = (i*b + j)*c + k).  Subcommands:

  jac  <fac>                      rank J, left-kernel dim, b not in im J  (primal elimination)
  certs <fac> <certfile>          stream of "mode p lambda_hex": checks every certificate
                                  J^T lambda = 0, <lambda,b> = 1, p^T flatten_mode(lambda) = 0,
                                  and that all 2^d - 1 vectors p of every listed mode occur
  sample <fac> <mode> <count> <seed>
                                  PRIMAL re-test of random p: b + p (x) Q in im J for some Q ?
  echeck <fac> <mode> <E_hex>     E in b + im J (primal), flattening ranks of E, explicit
                                  integer mod-4 lift with R + rank(E-pieces) terms, checked by
                                  full integer expansion modulo 4.
"""
import random
import sys


def load(path):
    with open(path) as fh:
        rows = fh.read().split('\n')
    m, k, n, sym, kind, R, den = map(int, rows[0].split())
    if not (sym == 0):
        raise SystemExit('check failed: sym == 0')
    a, b, c = m * k, k * n, m * n
    terms = []
    for line in rows[1:R + 1]:
        x = [int(t) % 2 for t in line.split()]
        if not (len(x) == a + b + c):
            raise SystemExit('check failed: len(x) == a + b + c')
        terms.append((x[:a], x[a:a + b], x[a + b:]))
    T = [0] * (a * b * c)
    for i in range(m):
        for j in range(k):
            for l in range(n):
                T[((i * k + j) * b + (j * n + l)) * c + (i * n + l)] += 1
    return (a, b, c), terms, T


def tensor_of(terms, dims):
    a, b, c = dims
    F = [0] * (a * b * c)
    for u, v, w in terms:
        for i in range(a):
            if u[i]:
                for j in range(b):
                    if v[j]:
                        for k in range(c):
                            if w[k]:
                                F[(i * b + j) * c + k] += u[i] * v[j] * w[k]
    return F


def jac_columns(terms, dims):
    a, b, c = dims
    cols = []
    for u, v, w in terms:
        vw = [(j, k) for j in range(b) if v[j] for k in range(c) if w[k]]
        uw = [(i, k) for i in range(a) if u[i] for k in range(c) if w[k]]
        uv = [(i, j) for i in range(a) if u[i] for j in range(b) if v[j]]
        for i in range(a):
            cols.append(sum(1 << ((i * b + j) * c + k) for j, k in vw))
        for j in range(b):
            cols.append(sum(1 << ((i * b + j) * c + k) for i, k in uw))
        for k in range(c):
            cols.append(sum(1 << ((i * b + j) * c + k) for i, j in uv))
    return cols


class Basis:
    """echelon basis keyed by highest set bit, with optional combination tracking"""

    def __init__(self):
        self.piv = {}

    def reduce(self, x, track=0):
        while x:
            h = x.bit_length() - 1
            if h not in self.piv:
                break
            bx, bt = self.piv[h]
            x ^= bx
            track ^= bt
        return x, track

    def add(self, x, track=0):
        x, track = self.reduce(x, track)
        if x:
            self.piv[x.bit_length() - 1] = (x, track)
            return True
        return False


def setup(path):
    dims, terms, T = load(path)
    F = tensor_of(terms, dims)
    if not (all((f - t) % 2 == 0 for f, t in zip(F, T))):
        raise SystemExit('not a mod-2 decomposition')
    bvec = sum(1 << x for x, (f, t) in enumerate(zip(F, T)) if ((f - t) // 2) % 2)
    cols = jac_columns(terms, dims)
    JB = Basis()
    for idx, col in enumerate(cols):
        JB.add(col, 1 << idx)
    return dims, terms, T, F, bvec, cols, JB


def pos(dims, mode, p, m):
    a, b, c = dims
    if mode == 1:
        return (p * b + m // c) * c + m % c
    if mode == 2:
        return ((m // c) * b + p) * c + m % c
    return ((m // b) * b + m % b) * c + p


def dim_rest(dims, mode):
    a, b, c = dims
    d = (a, b, c)[mode - 1]
    return d, a * b * c // d


def cmd_jac(path):
    dims, terms, T, F, bvec, cols, JB = setup(path)
    rank = len(JB.piv)
    rb, _ = JB.reduce(bvec)
    print(f'{path}: dims {dims} R {len(terms)} vars {len(cols)} rankJ {rank} '
          f'leftkernel {dims[0]*dims[1]*dims[2]-rank} b_in_imJ {rb == 0}')


def flat_rows(lam, dims, mode):
    """rows of flatten_mode(lam) as ints over the rest index"""
    d, nr = dim_rest(dims, mode)
    return [sum(1 << m for m in range(nr) if lam >> pos(dims, mode, p, m) & 1) for p in range(d)]


def cmd_certs(path, certfile):
    dims, terms, T, F, bvec, cols, JB = setup(path)
    seen = {}
    n = 0
    with open(certfile) as fh:
        for line in fh:
            mode, p, hx = line.split()
            mode, p, lam = int(mode), int(p), int(hx, 16)
            if not (all(bin(col & lam).count('1') % 2 == 0 for col in cols)):
                raise SystemExit('lambda not in ker J^T')
            if not (bin(lam & bvec).count('1') % 2 == 1):
                raise SystemExit('<lambda,b> != 1')
            rows = flat_rows(lam, dims, mode)
            acc = 0
            for i, r in enumerate(rows):
                if p >> i & 1:
                    acc ^= r
            if not (acc == 0):
                raise SystemExit('p^T Lambda != 0')
            seen.setdefault(mode, set()).add(p)
            n += 1
    for mode, ps in sorted(seen.items()):
        d, _ = dim_rest(dims, mode)
        full = len(ps) == (1 << d) - 1 and 0 not in ps
        print(f'{path}: mode {mode} certificates verified {len(ps)} / {(1 << d) - 1} complete={full}')
    print(f'{path}: total certificate lines verified {n}')


def cmd_sample(path, mode, count, seed):
    dims, terms, T, F, bvec, cols, JB = setup(path)
    d, nr = dim_rest(dims, mode)
    rng = random.Random(seed)
    feas = 0
    for _ in range(count):
        p = 0
        while p == 0:
            p = rng.getrandbits(d)
        B2 = Basis()
        for m in range(nr):
            v = 0
            for i in range(d):
                if p >> i & 1:
                    v |= 1 << pos(dims, mode, i, m)
            r, _ = JB.reduce(v)
            B2.add(r)
        r, _ = JB.reduce(bvec)
        r, _ = B2.reduce(r)
        feas += (r == 0)
    print(f'{path}: PRIMAL sample mode {mode}: {count} random p tested, feasible {feas}')


def gf2_rank_factor(rows):
    """rows: list of ints; returns rank and a list of (rowmask, vector) rank-one pieces summing to rows"""
    # factor M = sum_t e_t-combination (x) basis_t via echelon basis with tracking
    B = Basis()
    for idx, r in enumerate(rows):
        B.add(r, 1 << idx)
    basis = [v for v, _ in B.piv.values()]
    # express each row in terms of basis
    BB = Basis()
    for t, v in enumerate(basis):
        BB.add(v, 1 << t)
    pieces = {t: 0 for t in range(len(basis))}
    for idx, r in enumerate(rows):
        z, tr = BB.reduce(r)
        if not (z == 0):
            raise SystemExit('check failed: z == 0')
        for t in range(len(basis)):
            if tr >> t & 1:
                pieces[t] |= 1 << idx
    return len(basis), [(pieces[t], basis[t]) for t in range(len(basis))]


def cmd_echeck(path, mode, ehex):
    dims, terms, T, F, bvec, cols, JB = setup(path)
    a, b, c = dims
    E = int(ehex, 16)
    r, track = JB.reduce(bvec ^ E)
    if not (r == 0):
        raise SystemExit('E not in b + im J')
    # explicit X (perturbation) with J X = b + E over F2
    X = track
    ranks = []
    for md in (1, 2, 3):
        rk, _ = gf2_rank_factor(flat_rows(E, dims, md))
        ranks.append(rk)
    print(f'{path}: E in b+imJ: True; weight {bin(E).count("1")}; flattening ranks of E {ranks}')
    # rank-one decomposition of E: per mode-1 slice i, factor the b x c slice matrix
    pieces = []
    for i in range(a):
        rows = []
        for j in range(b):
            rows.append(sum(1 << k for k in range(c) if E >> ((i * b + j) * c + k) & 1))
        if any(rows):
            rk, pcs = gf2_rank_factor(rows)
            for jm, kv in pcs:
                pieces.append(([int(t == i) for t in range(a)], [jm >> j & 1 for j in range(b)],
                               [kv >> k & 1 for k in range(c)]))
    # build the integer lift: lifted terms u + 2 du etc. from X, extra terms (2u') (x) v (x) w
    R = len(terms)
    lifted = []
    stride = a + b + c
    for rr, (u, v, w) in enumerate(terms):
        base = rr * stride
        du = [X >> (base + i) & 1 for i in range(a)]
        dv = [X >> (base + a + j) & 1 for j in range(b)]
        dw = [X >> (base + a + b + k) & 1 for k in range(c)]
        lifted.append(([u[i] + 2 * du[i] for i in range(a)], [v[j] + 2 * dv[j] for j in range(b)],
                       [w[k] + 2 * dw[k] for k in range(c)]))
    extra = [([2 * x for x in u], v, w) for u, v, w in pieces]
    G = tensor_of(lifted + extra, dims)
    ok = all((g - t) % 4 == 0 for g, t in zip(G, T))
    print(f'{path}: explicit integer decomposition with {R} lifted + {len(extra)} extra (even-factor) terms '
          f'= T mod 4: {ok}')
    if not (ok):
        raise SystemExit('check failed: ok')


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'jac':
        cmd_jac(sys.argv[2])
    elif cmd == 'certs':
        cmd_certs(sys.argv[2], sys.argv[3])
    elif cmd == 'sample':
        cmd_sample(sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]))
    elif cmd == 'echeck':
        cmd_echeck(sys.argv[2], int(sys.argv[3]), sys.argv[4])
