"""Cross-family exact audit of the beyond-companion study.

Standalone: imports nothing from the earlier verifier and reads no earlier
certificate. Integer and Fraction arithmetic only. Writes
TAO_AUTOPEEL_CROSSFAMILY_CERT.json beside this file and prints its SHA-256.

Sections
  A  Definition 14.3 (strong left/right pair) read directly from the subspace
     inclusions, on Tao's right-shift example and on every d=6 witness.
  B  Target 1: trace column, balanced packets on the j/256 grid with a
     brute-force minimum, fixed-link and scaled overlap at small grid points,
     and the shear determinant behind c > 2/(3M).
  C  Target 2: d=6 witnesses with exact anchors (8 core, 9/11 reflected band,
     11/12/13 overlap) and approximate anchors (3, 4, 5).
  D  Target 3 and d=9: harmonic Toeplitz lower bounds and exact witnesses at
     d=3,5,7,9; the d=9 bracket 554 <= D* <= 558 at eps=1/2.
  E  Neighbour check: the continuous optimum against 4^M.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json


class VerificationError(RuntimeError):
    pass


def check(ok, message):
    if not ok:
        raise VerificationError(message)


def encode(data):
    def rational(x):
        if isinstance(x, Q):
            return str(x)
        raise TypeError(type(x).__name__)
    return (json.dumps(data, default=rational, sort_keys=True,
                       separators=(",", ":")) + "\n").encode()


def floor_dec(x, places=6):
    x = Q(x)
    scale = 10**places
    v = (x.numerator*scale)//x.denominator
    sign = "-" if v < 0 else ""
    v = abs(v)
    return f"{sign}{v//scale}.{v % scale:0{places}d}"


def ceil_dec(x, places=6):
    x = Q(x)
    scale = 10**places
    v = -((-x.numerator*scale)//x.denominator)
    sign = "-" if v < 0 else ""
    v = abs(v)
    return f"{sign}{v//scale}.{v % scale:0{places}d}"


# ---------------------------------------------------------------- linear algebra

def zeros(r, c):
    return [[Q(0)]*c for _ in range(r)]


def matmul(a, b):
    out = zeros(len(a), len(b[0]))
    nzb = [[(k, v) for k, v in enumerate(row) if v] for row in b]
    for i, row in enumerate(a):
        o = out[i]
        for j, x in enumerate(row):
            if x:
                for k, v in nzb[j]:
                    o[k] += x*v
    return out


def rank(rows):
    m = [list(r) for r in rows]
    rk, col = 0, 0
    ncol = len(m[0]) if m else 0
    while rk < len(m) and col < ncol:
        piv = next((i for i in range(rk, len(m)) if m[i][col]), None)
        if piv is None:
            col += 1
            continue
        m[rk], m[piv] = m[piv], m[rk]
        p = m[rk][col]
        for i in range(rk+1, len(m)):
            if m[i][col]:
                f = m[i][col]/p
                m[i] = [x - f*y for x, y in zip(m[i], m[rk])]
        rk += 1
        col += 1
    return rk


def solve_columns(cols, rhs):
    """Coordinates c with sum_k c_k cols[k] = v for each v in rhs. cols must be a basis."""
    n = len(cols)
    # Augmented system A c = v where A has columns cols.
    aug = [[cols[k][i] for k in range(n)] + [v[i] for v in rhs] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if aug[i][c]), None)
        check(piv is not None, "chain is not a basis")
        aug[c], aug[piv] = aug[piv], aug[c]
        p = aug[c][c]
        aug[c] = [x/p for x in aug[c]]
        for i in range(n):
            if i != c and aug[i][c]:
                f = aug[i][c]
                aug[i] = [x - f*y for x, y in zip(aug[i], aug[c])]
    return [[aug[i][n+j] for i in range(n)] for j in range(len(rhs))]


def gram_pivots(e, cap):
    """Pivots of cap^2 I - E^T E by symmetric elimination; all positive iff ||E|| < cap."""
    n = len(e[0])
    g = zeros(n, n)
    for i in range(n):
        g[i][i] = Q(cap)**2
    for row in e:
        nz = [(j, x) for j, x in enumerate(row) if x]
        for j, x in nz:
            for k, y in nz:
                g[j][k] -= x*y
    piv = []
    for j in range(n):
        p = g[j][j]
        piv.append(p)
        if p <= 0:
            break
        nz = [(k, g[j][k]) for k in range(j+1, n) if g[j][k]]
        for i, x in nz:
            f = x/p
            gi = g[i]
            for k, y in nz:
                gi[k] -= f*y
    return piv


def strictly_inside(e, cap):
    p = gram_pivots(e, cap)
    return len(p) == len(e[0]) and min(p) > 0, p


# ---------------------------------------------------------------- the ring R = Q[t]/t^d

class Ring:
    def __init__(self, d):
        self.d = d

    def zero(self):
        return [Q(0)]*self.d

    def mul(self, a, b):
        out = [Q(0)]*self.d
        for i, x in enumerate(a):
            if x:
                for j in range(self.d - i):
                    if b[j]:
                        out[i+j] += x*b[j]
        return out

    def add(self, a, b):
        return [x+y for x, y in zip(a, b)]

    def mono(self, k, v):
        p = self.zero()
        if k < self.d:
            p[k] = Q(v)
        return p


def block_zero(R, D):
    return [[R.zero() for _ in range(D)] for _ in range(D)]


def block_mul(R, a, b):
    D = len(a)
    out = block_zero(R, D)
    for i in range(D):
        for k in range(D):
            if any(a[i][k]):
                for j in range(D):
                    if any(b[k][j]):
                        out[i][j] = R.add(out[i][j], R.mul(a[i][k], b[k][j]))
    return out


def block_is_zero(a):
    return not any(any(x) for row in a for x in row)


def scalar_of_block(R, a):
    """Slot s, degree p -> coordinate s*d+p. Entry poly c at (i,j) sends t^p e_j to c t^p e_i."""
    d, D = R.d, len(a)
    m = zeros(d*D, d*D)
    for i in range(D):
        for j in range(D):
            for k, c in enumerate(a[i][j]):
                if c:
                    for p in range(d-k):
                        m[d*i+p+k][d*j+p] += c
    return m


def ring_trace(R, a):
    tr = R.zero()
    for i in range(len(a)):
        tr = R.add(tr, a[i][i])
    return tr


# ---------------------------------------------------------------- Section A: Definition 14.3

def def143_direct(chain, vminus_rows, vplus_rows):
    """Tao, Definition 14.3, verbatim as subspace inclusions.

    chain[k] = S^k e' (any nonzero rescaling is harmless). Strong pair iff for
    some 0 <= j < N: span(chain[j:]) is annihilated by V^-, and
    ker(V^+)^perp = rowspace(V^+) lies in span(chain[j+1:]).
    Condition 1 is upward closed in j and condition 2 downward closed, so it
    suffices to test condition 2 at the least j satisfying condition 1.
    Returns (holds, j0, also_at_j0_plus_1). The last flag is the stricter
    'gap three' reading, i.e. inclusion in span(chain[j0+2:]).
    """
    N = len(chain)

    def killed(v):
        return all(sum(r[i]*v[i] for i in range(N) if v[i]) == 0 for r in vminus_rows)
    j0 = next((j for j in range(N+1) if all(killed(v) for v in chain[j:])), None)
    check(j0 is not None, "V^- kills the empty tail at least")

    def contains(start):
        tail = chain[start:]
        if not tail:
            return not any(any(r) for r in vplus_rows)
        return rank(tail + vplus_rows) == rank(tail)
    if j0 >= N:
        return False, j0, False
    return contains(j0+1), j0, contains(j0+2)


def right_shift_audit():
    """Tao's example after Definition 14.3: strong iff i < j-1."""
    rows = []
    disagreements = 0
    for d0 in range(2, 10):
        chain = [[Q(int(r == k)) for r in range(d0)] for k in range(d0)]
        for i in range(1, d0+1):
            for j in range(1, d0+1):
                vm = [[Q(int(c == r)) for c in range(d0)] for r in range(i)]
                vp = [[Q(int(c == r)) for c in range(d0)] for r in range(j-1, d0)]
                holds, j0, gap3 = def143_direct(chain, vm, vp)
                check(holds == (i < j-1), f"Tao example d={d0}, i={i}, j={j}")
                check(gap3 == (i < j-2), "gap-three reading")
                # In chain indices: L = i-1 (last index seen by V^-), R+ = j-1.
                check(holds == ((j-1)-(i-1) >= 2), "gap two")
                if holds != gap3:
                    disagreements += 1
                    check(j == i+2, "readings differ only at j=i+2")
        rows.append(d0)
    return dict(dims=rows, pairs_where_gap3_reading_wrongly_rejects=disagreements)


# ---------------------------------------------------------------- d=6 witnesses

def build(R, D, entries):
    Y = block_zero(R, D)
    for (i, j, k, v) in entries:
        check(0 <= i < D and 0 <= j < D and 0 <= k < R.d, "entry outside")
        Y[i][j] = R.add(Y[i][j], R.mono(k, v))
    return Y


def anchors(D):
    return [(0, 0, 1, -1), (D-1, D-1, 1, 1)]


def core8():
    s, b = Q(93, 100), Q(83, 100)
    e = anchors(8)
    e += [(1, 0, 0, Q(1, 100)), (3, 2, 0, Q(1, 100)), (7, 6, 0, Q(1, 100))]
    # C2 on slots 1,2 and C4 on slots 3..6; local (i,j) carries t^(1+j-i).
    c2 = {(0, 1): Q(-5, 7), (1, 0): Q(7, 10)}
    c4 = {(0, 1): -1/(4*s), (0, 3): Q(-11, 16)/(b*s), (1, 0): s,
          (2, 1): b/s, (2, 3): -1/(4*s), (3, 2): s}
    for off, blk in ((1, c2), (3, c4)):
        for (i, j), v in blk.items():
            e.append((off+i, off+j, 1+j-i, v))
    return e


def reflected_band(D):
    lists = [[Q(1, 5), Q(13, 25), Q(13, 25)],
             [Q(-14, 25), Q(-13, 25), Q(-313, 625)],
             [Q(-2, 25), Q(-4, 25)],
             [Q(-13, 25), Q(-107844, 390625)],
             [Q(-6, 25)]]
    e = anchors(D) + [(j+1, j, 0, Q(1, 2)) for j in range(D-1)]
    for k, lst in enumerate(lists, 1):
        for i, v in enumerate(lst):
            e.append((i+1, i+k, k, v))
            e.append((8-i-k, 7-i, k, (-1)**k*v))
    return e


def overlap(n, s):
    h1 = 1/((n-1)*s)
    h2 = (1-Q(comb(n-2, 2), (n-1)**2))/((n-3)*s**3)
    e = anchors(n+2) + [(j+1, j, 0, s) for j in range(n+1)]
    for k, h in ((1, h1), (2, h2)):
        for j in range(2*k, n+1):
            e.append((j-2*k+1, j, 2*k, -h))
    return e, (h1, h2)


def approx_corners(D):
    u = Q(1, 8)
    e = [(j+1, j, 0, u) for j in range(D-1)]
    for j in (0, D-2):
        e += [(j, j, 1, -u), (j+1, j+1, 1, u), (j, j+1, 2, -u)]
    return e


def approx_three():
    u = Q(1, 8)
    return [(0, 0, 1, -u), (2, 2, 1, u), (1, 0, 0, u), (2, 1, 0, u),
            (0, 1, 2, -u/2), (1, 2, 2, -u/2)]


def analyse(name, D, entries, exact_anchor, d=6, expect_norm=True):
    R = Ring(d)
    N = d*D
    Y = build(R, D, entries)
    # E = Y - A0, A0 = diag(-t, 0, ..., 0, t).
    E = build(R, D, entries + [(0, 0, 1, 1), (D-1, D-1, 1, -1)])
    ok, piv = strictly_inside(scalar_of_block(R, E), 1)
    check(ok == expect_norm, f"strict norm {name}")
    if not expect_norm:
        return dict(name=name, D=D, strict_norm=False, last_pivot=piv[-1])
    powers = [block_zero(R, D)]
    for i in range(D):
        powers[0][i][i] = R.mono(0, 1)
    for _ in range(D):
        powers.append(block_mul(R, powers[-1], Y))
    check(block_is_zero(powers[D]) and not block_is_zero(powers[D-1]), f"Y^D=0 {name}")
    # XY = YX: X = T (x) 1 is the scalar t on every slot; ring entries commute.
    Ys = scalar_of_block(R, Y)
    Xs = scalar_of_block(R, build(R, D, [(j, j, 1, 1) for j in range(D)]))
    check(matmul(Xs, Ys) == matmul(Ys, Xs), "commutator")
    # Chain S^{dj+i} e' ~ X^i Y^j g, g = 1 in slot 0.
    chain = []
    for j in range(D):
        col = [powers[j][s][0] for s in range(D)]
        for i in range(d):
            v = [Q(0)]*N
            for s in range(D):
                sh = R.mul(R.mono(i, 1), col[s])
                for p in range(d):
                    v[d*s+p] = sh[p]
            chain.append(v)
    check(rank(chain) == N, f"cyclic rank {name}")
    vm = [[Q(int(c == r)) for c in range(N)] for r in range(d)]
    vp = [[Q(int(c == N-d+r)) for c in range(N)] for r in range(d)]
    holds, j0, gap3 = def143_direct(chain, vm, vp)
    L = max(k for k, v in enumerate(chain) if any(v[:d]))
    coords = solve_columns(chain, vp)
    Rp = min(k for c in coords for k, x in enumerate(c) if x)
    check(j0 == L+1, "least admissible tail")
    check(holds == (Rp - L >= 2) and gap3 == (Rp - L >= 3), "two computations agree")
    # Whole rows (d),(e): some 1<k<=D with first block row of Y^{D-k} zero
    # and last block column of Y^{k-1} zero.
    whole = any(not any(any(x) for x in powers[D-k][0]) and
                not any(any(powers[k-1][s][D-1]) for s in range(D))
                for k in range(2, D+1))
    out = dict(name=name, D=D, rank=N, strict_norm=True, min_pivot=min(piv),
               L=L, R_plus=Rp, gap=Rp-L, def_14_3=holds, gap3_reading=gap3,
               whole_rows=whole)
    if exact_anchor:
        check(not any(any(x) for x in E[0]) and not any(any(E[s][D-1]) for s in range(D)),
              "exact endpoint actions")
        F = [row[1:-1] for row in Y[1:-1]]
        P = [row[:] for row in F]
        for k in range(1, D-1):
            tr = ring_trace(R, P)
            check(tr == (R.mono(k, -2) if k % 2 == 0 else R.zero()), f"ring trace F^{k}")
            P = block_mul(R, P, F)
        check(L == d*(d-1) and Rp == d*(D-d)+d-1, "forced indices under exact anchors")
    return out


def target2():
    cases = [analyse("core (paired factors)", 8, core8(), True)]
    for D in (9, 11):
        cases.append(analyse("reflected band, links 1/2", D, reflected_band(D), True))
    hs = {}
    for D, s in ((11, Q(2, 3)), (12, Q(2, 3)), (13, Q(1, 2))):
        e, h = overlap(D-2, s)
        hs[D] = h
        cases.append(analyse(f"overlap, link {s}", D, e, True))
    check(hs[13] == (Q(1, 5), Q(16, 25)), "13-slot coefficients")
    e, h = overlap(10, Q(1, 2))
    check(h == (Q(2, 9), Q(424, 567)), "forced 12-slot pair")
    null12 = analyse("overlap, link 1/2", 12, e, True, expect_norm=False)
    check(null12["last_pivot"] == Q(-34903, 555660), "reported negative pivot")
    approx = [analyse("approximate tridiagonal", 3, approx_three(), False)]
    for D in (4, 5):
        approx.append(analyse("approximate corners", D, approx_corners(D), False))
    exp = {8: (30, 17), 9: (30, 23), 11: (30, 35), 12: (30, 41), 13: (30, 47)}
    for c in cases:
        check((c["L"], c["R_plus"]) == exp[c["D"]], "table indices")
        check(c["def_14_3"] == (c["D"] >= 11) and c["whole_rows"] == (c["D"] >= 13),
              "exact-anchor thresholds")
    for c, (L, Rp) in zip(approx, ((15, 2), (10, 13), (10, 19))):
        check((c["L"], c["R_plus"]) == (L, Rp), "approximate indices")
        check(c["def_14_3"] == (c["D"] >= 4), "approximate strong pair threshold")
    # Determinant target at d=6: 1/(1-v) mod v^3 with v=w^2 t^2 is 1+v+v^2,
    # of w-degree 4, so fewer than 4 middle slots cannot carry it.
    check(ppow([Q(1), Q(1)], 1, 3) == [Q(1), Q(1)] and
          pmul([Q(1), Q(-1)], [Q(1), Q(1), Q(1)], 3) == [Q(1), Q(0), Q(0)], "geometric target")
    return dict(exact_anchor=cases, twelve_slot_null=null12, approximate_anchor=approx)


def gap_formula_table():
    """Under exact anchors L=d(d-1), R+=d(D-d)+d-1, so gap = d(D-2d+2)-1 == -1 mod d."""
    rows = []
    for d in range(3, 13):
        def gap(D):
            return d*(D-2*d+2)-1
        two = next(D for D in range(d, 10*d) if gap(D) >= 2)
        three = next(D for D in range(d, 10*d) if gap(D) >= 3)
        check(two == 2*d-1, "corrected threshold 2d-1")
        check((three == two) == (d >= 4), "off-by-one bites only at d=3")
        rows.append(dict(d=d, min_D_def_14_3=two, min_D_gap3_reading=three))
    return rows


# ---------------------------------------------------------------- Section B: Target 1

TABLE = {  # (M,q): (trace, balanced, fixed, scaled), middle slots
    (2, 4): (32, 64, 92, 50), (2, 6): (162, 228, 439, 227),
    (2, 8): (512, 628, 1372, 701), (2, 10): (1250, 1428, 3340, 1700),
    (3, 4): (128, 264, 930, 193), (3, 6): (1458, 2046, 10398, 2012),
    (3, 8): (8192, 9972, 58298, 11172), (3, 10): (31250, 35532, 222284, 42495),
    (4, 4): (512, 1064, 11018, 753), (4, 6): (13122, 18624, 280340, 18063),
    (4, 8): (131072, 161136, 2797436, 178750), (4, 10): (781250, 895712, 16669649, 1062823),
    (5, 4): (2048, 4370, 140697, 2986), (5, 6): (118098, 171050, 8071918, 162510),
    (5, 8): (2097152, 2608760, 143220242, 2860483),
    (5, 10): (19531250, 22536370, 1333541733, 26577076),
    (6, 4): (8192, 18072, 1874723, 11905), (6, 6): (1062882, 1572744, 242133815, 1462552),
    (6, 8): (33554432, 42394248, 7638182869, 45772724),
    (6, 10): (488281250, 569266824, 111127113743, 664515106),
}


def pmul(f, g, keep):
    out = [Q(0)]*min(keep, len(f)+len(g)-1)
    for i, x in enumerate(f):
        if x:
            for j, y in enumerate(g):
                if i+j < keep and y:
                    out[i+j] += x*y
    return out


def ppow(f, m, keep):
    out = [Q(1)]
    base = f[:keep]
    while m:
        if m & 1:
            out = pmul(out, base, keep)
        m >>= 1
        if m:
            base = pmul(base, base, keep)
    return out


def binom_series(M, mu):
    a = [Q(1)]
    for j in range(1, M+1):
        a.append(a[-1]*(j-1+Q(1, mu))/j)
    return a


def packet_cost(M, mu, cap, j):
    s = cap*j/256
    a = binom_series(M, mu)
    col = [a[k]/s**(2*k-1) for k in range(1, M+1)]
    return col[-1]**2/cap**2 + sum(x*x for x in col[:-1])/(cap**2-s**2)


def best_on_grid(M, mu, cap):
    """Brute force over all 255 grid points; no unimodality used."""
    return min((packet_cost(M, mu, cap, j), j) for j in range(1, 256))


def quick_best(M, mu, cap):
    # Search aid only. Soundness comes from best_on_grid at the final pair.
    lo, hi = 1, 255
    while hi - lo > 2:
        m1, m2 = lo + (hi-lo)//3, hi - (hi-lo)//3
        if packet_cost(M, mu, cap, m1) <= packet_cost(M, mu, cap, m2):
            hi = m2
        else:
            lo = m1
    return min(packet_cost(M, mu, cap, j) for j in range(lo, hi+1))


def first_pass(start, good):
    lo = start
    if good(lo):
        return lo
    hi = 2*lo
    while not good(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo+hi)//2
        if good(mid):
            hi = mid
        else:
            lo = mid
    return hi


def balanced(M, q):
    cap = Q(2, q)
    mu = first_pass(1, lambda z: quick_best(M, z, cap) < 1)
    cost, j = best_on_grid(M, mu, cap)
    prev = best_on_grid(M, mu-1, cap)[0] if mu > 1 else Q(1)
    check(cost < 1 <= prev, f"packet certificate M={M} q={q}")
    a = binom_series(M, mu)
    check(ppow(a, mu, M+1) == [Q(1)]*(M+1), "powered binomial series")
    # Internal K x K block: subdiagonal s, last column -a_k/s^(2k-1) at row K - 2k.
    K, s = 2*M, cap*j/256
    blk = zeros(K, K)
    for t in range(1, K):
        blk[t][t-1] = s
    for k in range(1, M+1):
        blk[K - 2*k][K - 1] = -a[k]/s**(2*k-1)
    ok, piv = strictly_inside(blk, cap)
    check(ok and piv[-1] == cap**2*(1-cost), "Schur complement equals packet cost")
    beta = cap/4
    while not strictly_inside(blk, cap-beta)[0]:
        beta /= 2
    return dict(n=K*mu, mu=mu, j=j, cost=cost, previous_cost_min=prev, link_reserve=beta)


def overlap_coeffs(M, n):
    """b_k with [w^k] P_n = 1, P_N = P_{N-1} + sum_j b_j w^j P_{N-2j} (deg <= M)."""
    b = []
    for k in range(1, M+1):
        trial = b + [Q(0)]
        c0 = tile_poly(M, n, trial)[k]
        b.append((1-c0)/(n-2*k+1))
    check(tile_poly(M, n, b) == [Q(1)]*(M+1), "tile identity")
    return b


def tile_poly(M, n, b):
    P = [[Q(1)] + [Q(0)]*M]
    for N in range(1, n+1):
        row = P[N-1][:]
        for j, bj in enumerate(b, 1):
            if 2*j <= N and bj:
                src = P[N-2*j]
                for e in range(M+1-j):
                    row[e+j] += bj*src[e]
        P.append(row)
    return P[n]


def overlap_norm_ok(M, n, s, cap):
    b = overlap_coeffs(M, n)
    h = [bj/s**(2*j-1) for j, bj in enumerate(b, 1)]
    A = [[s if i == j else (-h[j-i-1] if i < j else Q(0)) for j in range(M+1)]
         for i in range(M+1)]
    return strictly_inside(A, cap)[0]


def overlap_column(M, q, alpha):
    cap, s = Q(2, q), alpha/q
    lb = max(2*M, int(2/cap**(2*M))+1)
    n = first_pass(lb, lambda t: overlap_norm_ok(M, t, s, cap))
    check(overlap_norm_ok(M, n, s, cap), "overlap passes")
    check(n == lb or not overlap_norm_ok(M, n-1, s, cap), "predecessor fails")
    return n


def target1():
    rows = []
    for (M, q), (tr, bal, fixed, scaled) in sorted(TABLE.items()):
        r = q*q
        check(2*Q(q, 2)**(2*M) == tr, "trace column")
        got = balanced(M, q)
        check(got["n"] == bal, f"balanced column M={M} q={q}")
        check(tr < bal < 2*r**M and fixed*3*M > 2*r**M, "ordering and fixed-link constant")
        rows.append(dict(M=M, q=q, trace=tr, balanced=got, fixed=fixed, scaled=scaled,
                         fixed_over_rM=floor_dec(Q(fixed, r**M)),
                         balanced_over_rM=floor_dec(Q(bal, r**M))))
    # Fixed-link and scaled-overlap columns recomputed at the small grid points.
    recomputed = []
    for (M, q) in ((2, 4), (2, 6), (3, 4)):
        f = overlap_column(M, q, Q(1))
        sc = overlap_column(M, q, 2-Q(1, M))
        check((f, sc) == TABLE[(M, q)][2:], f"overlap columns M={M} q={q}")
        recomputed.append(dict(M=M, q=q, fixed=f, scaled=sc))
    # Fixed links approach c = 2/(3M) from above at q=10, within 0.3%.
    for M in range(2, 7):
        ratio = Q(TABLE[(M, 10)][2], 10**(2*M))
        c = Q(2, 3*M)
        check(c < ratio < c*Q(1003, 1000), "fixed-link limit")
        seq = [Q(TABLE[(M, q)][2], q**(2*M)) for q in (4, 6, 8, 10)]
        check(all(x > y for x, y in zip(seq, seq[1:])), "fixed-link ratios decrease")
        bseq = [Q(TABLE[(M, q)][1], q**(2*M)) for q in (4, 6, 8, 10)]
        check(all(x > y > Q(2, 4**M) for x, y in zip(bseq, bseq[1:])),
              "balanced ratios decrease toward 2/4^M")
    # Shear: det(4I - A^T A) for A=[[a,-h],[0,a]] equals (4-a^2)^2 - 4h^2.
    for a in (Q(1), Q(1, 2), Q(3, 2), Q(7, 4)):
        for h in (Q(0), Q(1, 3), Q(1), Q(5, 4)):
            g = [[4-a*a, a*h], [a*h, 4-a*a-h*h]]
            check(g[0][0]*g[1][1]-g[0][1]*g[1][0] == (4-a*a)**2-4*h*h, "shear determinant")
    # alpha=1 threshold: h < 3/2 with h = 1/(M c) gives c > 2/(3M).
    for M in range(2, 7):
        c = Q(2, 3*M)
        check(1/(M*c) == Q(3, 2), "c threshold")
    # b_k * k n -> 1.
    conv = []
    for n in (200, 400, 800):
        b = overlap_coeffs(3, n)
        conv.append([floor_dec(bk*k*n) for k, bk in enumerate(b, 1)])
        for k, bk in enumerate(b, 1):
            check(abs(bk*k*n-1) < Q(20, n), "b_k asymptotics")
    return dict(grid=rows, overlap_recomputed=recomputed, b_k_times_kn=conv)


# ---------------------------------------------------------------- Section D: disk problem

def toeplitz_C(M):
    return [[0 if i == j else 4**abs(i-j) for j in range(M+1)] for i in range(M+1)]


def perron_bracket(M, steps=60):
    """Exact bracket of rho(C): Rayleigh quotient below, Collatz-Wielandt max above."""
    C = toeplitz_C(M)
    x = [1]*(M+1)
    for _ in range(steps):
        x = [sum(C[i][j]*x[j] for j in range(M+1)) for i in range(M+1)]
        g = 0
        for v in x:
            g = gcd_int(g, v)
        x = [v//g for v in x]
    Cx = [sum(C[i][j]*x[j] for j in range(M+1)) for i in range(M+1)]
    ray = Q(sum(a*b for a, b in zip(x, Cx)), sum(a*a for a in x))
    cw_low = min(Q(a, b) for a, b in zip(Cx, x))
    cw_up = max(Q(a, b) for a, b in zip(Cx, x))
    check(all(v > 0 for v in x) and cw_low <= ray <= cw_up, "Perron bracket order")
    return x, ray, cw_up


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def harmonic_lower(M):
    """Any n points s_j in the closed unit disk with sum s^m = -2*4^(m/2) for even
    0<m<=2M and 0 for odd m satisfy n >= 2 x^T C x / x^T x for every real x.
    Proof: h(s) = sum_{a,b} c_a c_b H_{a-b}(s), H_m = s^m (m>=0), conj(s)^{-m} (m<0),
    is harmonic and equals |sum c_a s^a|^2 >= 0 on the circle, so sum_j h(s_j) >= 0,
    which reads n|c|^2 - c^T K c >= 0; c on even indices gives K = 2C."""
    x, ray, up = perron_bracket(M)
    return dict(M=M, vector=x, n_cont_lower=2*ray, n_cont_upper=2*up,
                n_lower_int=-((-2*ray.numerator)//ray.denominator),
                lower_dec=floor_dec(2*ray), upper_dec=ceil_dec(2*up))


def cheb(x, k):
    a, b = Q(1), Q(x)
    if k == 0:
        return a
    for _ in range(k-1):
        a, b = b, 2*x*b - a
    return b


def newton_e(p):
    """Elementary symmetric e_1..e_m from power sums p_1..p_m."""
    e = [Q(1)]
    for k in range(1, len(p)+1):
        e.append(sum((-1)**(i-1)*e[k-i]*p[i-1] for i in range(1, k+1))/k)
    return e


def schur_inside(p):
    """All roots of the real polynomial p (low -> high) lie in |z|<1 (Schur-Cohn via Rouche)."""
    p = [Q(c) for c in p]
    while len(p) > 1:
        a0, an = p[0], p[-1]
        if not abs(a0) < abs(an):
            return False
        n = len(p)-1
        q = [an*p[k] - a0*p[n-k] for k in range(n+1)]
        check(q[0] == 0, "Schur step")
        p = q[1:]
    return True


def anchored(G, M):
    """(1-w) G(w) == 1 mod w^(M+1)."""
    return pmul([Q(1), Q(-1)], G, M+1) == [Q(1)] + [Q(0)]*M


def disk():
    out = {}
    lows = {M: harmonic_lower(M) for M in (1, 2, 3, 4)}
    # d=3 (M=1): lower bound n >= 8 exactly.
    check(lows[1]["n_cont_lower"] == 8 == lows[1]["n_cont_upper"], "d3 Toeplitz")
    G = ppow([Q(1), Q(1, 4)], 4, 2)
    check(anchored(G, 1), "d3 closed witness: 8 points +-i/2")
    # Open side: n=9 impossible. Imaginary parts y_j: sum y = 0, |y_j| <= eps,
    # sum y^2 >= 2. Vertices of the slab have <= one free coordinate, so the
    # maximum of sum y^2 with 9 coordinates is 8 eps^2 (< 2 iff eps < 1/2).
    best = 0
    for mask in range(256):
        signs = [1 if mask >> i & 1 else -1 for i in range(8)]
        free = -sum(signs)
        if abs(free) <= 1:
            best = max(best, 8 + free*free)
    check(best == 8, "d3 nine-point vertex maximum")
    G = ppow([Q(1), Q(1, 5)], 5, 2)
    check(anchored(G, 1) and Q(1, 5) < Q(1, 4), "d3 open witness: 10 points +-i/sqrt5")
    out["d3"] = dict(D_closed=10, D_open=12, lower=lows[1])
    # d=5 (M=2).
    check(35 < lows[2]["n_cont_lower"] and lows[2]["n_cont_upper"] < 36, "d5 Toeplitz")
    quad = [Q(1), Q(1, 9), Q(5, 81)]
    G = ppow(quad, 9, 3)
    check(anchored(G, 2), "d5 witness")
    check(quad[1]**2 < 4*quad[2] and quad[2] < Q(1, 16), "d5 roots complex, |y|^2=5/81<1/16")
    out["d5"] = dict(D=38, lower=lows[2], y_abs_squared=quad[2])
    # d=7 (M=3).
    check(140 < lows[3]["n_cont_lower"] and lows[3]["n_cont_upper"] < 141, "d7 Toeplitz")
    out["d7"] = dict(D=146, lower=lows[3], witness=d7_witness(),
                     gap_note="n in {141,142,143} is excluded only by the earlier integer cover")
    # d=9 (M=4).
    check(551 < lows[4]["n_cont_lower"] and lows[4]["n_cont_upper"] < 552, "d9 Toeplitz")
    w9 = d9_witness()
    out["d9"] = dict(lower=lows[4], witness=w9, D_lower=lows[4]["n_lower_int"]+2,
                     D_upper=w9["D"])
    check(out["d9"]["D_lower"] == 554 and out["d9"]["D_upper"] == 558, "d9 bracket")
    return out


def d7_witness():
    r = Q(4027, 1000)
    a = Q(3123303, 5000000)
    x = (21 + a - r)/50
    v = 29 - r*r - a*a - 100*x*x          # sum of t_i^2 = v/4
    # Third moment: -21 - a^3 + 44 T3(x) + 2 sum T3(x+t_i) = -r^3 fixes e3.
    e3 = (21 + a**3 - r**3 + 150*x - 200*x**3 - 6*x*v)/24
    e = [Q(1), Q(0), -v/8, e3]            # cubic t^3 - (v/8) t - e3
    cubic = [-e[3], e[2], -e[1], Q(1)]    # low -> high
    pts = [Q(-1, 4), Q(-1, 100), Q(1, 100), Q(1, 4)]
    vals = [sum(c*p**k for k, c in enumerate(cubic)) for p in pts]
    check(all(u*w < 0 for u, w in zip(vals, vals[1:])), "three real deviations")
    check(0 < a < 1 and -1 < x - Q(1, 4) and x + Q(1, 4) < 1, "cosines interior")
    # Power sums of t_i via Newton, then moments sum s^k = -r^k for k=1,2,3.
    pt = [Q(0), 2*(v/8), 3*e[3]]          # p1=e1, p2=e1^2-2e2, p3=e1^3-3e1e2+3e3
    for k in (1, 2, 3):
        # sum_i T_k(x+t_i) by expanding T_k as a polynomial in its argument.
        tk = cheb_poly(k)
        s_pairs = Q(0)
        for deg, c in enumerate(tk):
            ps = sum(comb(deg, i)*x**(deg-i)*(pt[i-1] if i else 3) for i in range(deg+1))
            s_pairs += c*ps
        mom = 21*(-1)**k + (-a)**k + 44*cheb(x, k) + 2*s_pairs
        check(mom == -r**k, f"d7 moment {k}")
    # Second path: the product polynomial.
    A = [Q(1), -2*x/r, 1/r**2]
    B = [Q(0), 1/r]
    keep = 4
    last = ppow(A, 3, keep)
    t2 = pmul(pmul(B, B, keep), A, keep)
    t3 = pmul(pmul(B, B, keep), B, keep)
    last = [p + 4*e[2]*q_ - 8*e[3]*z for p, q_, z in
            zip(last, t2 + [Q(0)]*(keep-len(t2)), t3 + [Q(0)]*(keep-len(t3)))]
    G = pmul(pmul(pmul(ppow([Q(1), 1/r], 21, keep), [Q(1), a/r], keep),
                  ppow(A, 22, keep), keep), last, keep)
    check(anchored(G, 3), "d7 product")
    check(r > 4, "strictly below 1/2")
    return dict(r=r, a=a, cos=x, nodes_w=72, n=144, D=146)


def cheb_poly(k):
    a, b = [Q(1)], [Q(0), Q(1)]
    if k == 0:
        return a
    for _ in range(k-1):
        nb = [Q(0)] + [2*c for c in b]
        for i, c in enumerate(a):
            nb[i] -= c
        a, b = b, nb
    return b


def d9_witness():
    """At r=4 (eps=1/2): 74 pairs at cos 623/1000, 63 pairs at cos -943/1250 on the
    unit circle in s = r*y, plus four nodes fixed by Newton's identities."""
    r, M = Q(4), 4
    x1, x2, m1, m2 = Q(623, 1000), Q(-943, 1250), 74, 63
    check(-1 < x2 < 0 < x1 < 1, "cosines")
    p = [-r**k - 2*m1*cheb(x1, k) - 2*m2*cheb(x2, k) for k in range(1, M+1)]
    e = newton_e(p)
    quartic = [e[4], -e[3], e[2], -e[1], Q(1)]   # s^4 - e1 s^3 + e2 s^2 - e3 s + e4
    check(schur_inside(quartic), "four free nodes strictly inside the unit disk")
    # Second path: product polynomial in w with y = s/r.
    keep = M+1
    pair = lambda x: [Q(1), -2*x/r, 1/r**2]
    rev = [Q(1), -e[1]/r, e[2]/r**2, -e[3]/r**3, e[4]/r**4]
    G = pmul(pmul(ppow(pair(x1), m1, keep), ppow(pair(x2), m2, keep), keep), rev, keep)
    check(anchored(G, M), "d9 product")
    nodes = 2*(m1+m2) + 4
    return dict(r=r, cos=[x1, x2], pair_counts=[m1, m2], elementary=e[1:],
                nodes_w=nodes, n=2*nodes, D=2*nodes+2)


# ---------------------------------------------------------------- Section E: neighbour

def neighbour():
    rows = []
    limit = Q(32, 15)
    prev_up = None
    for M in range(1, 11):
        x, ray, up = perron_bracket(M)
        lo_r, up_r = 2*ray/4**M, 2*up/4**M
        if M >= 2:
            check(lo_r > limit, "above 32/15")
        if prev_up is not None and M >= 3:
            check(up_r < prev_lo, "ratio strictly decreasing")
        prev_up, prev_lo = up_r, lo_r
        rows.append(dict(M=M, n_cont_lower=floor_dec(2*ray, 4), n_cont_upper=ceil_dec(2*up, 4),
                         ratio_lower=floor_dec(lo_r), ratio_upper=ceil_dec(up_r),
                         trace_bound=2*4**M))
    n_star = {1: 8, 2: 36, 3: 144}
    lo9, hi9 = 552, 556
    check(Q(n_star[2], n_star[1]) == Q(9, 2) and Q(n_star[3], n_star[2]) == 4, "early ratios")
    check(Q(lo9, 144) > Q(38, 10) and Q(hi9, 144) < Q(39, 10), "d9 ratio in (3.8, 3.9)")
    check(4*n_star[3] > hi9, "naive geometric continuation 576 is excluded")
    check(9*4**3 > hi9, "closed form 9*4^(M-1) fails at M=4")
    return dict(continuous=rows, n_star_closed_half={"3": 8, "5": 36, "7": 144,
                "9": [lo9, hi9]}, limit_ratio_candidate=limit)


# ---------------------------------------------------------------- main

def main():
    data = dict(
        schema="tao.autopeel.crossfamily.v1",
        definition_14_3=dict(
            source="Tao arXiv:2612.21477v1, Definition 14.3 and the example after it",
            reading="exists 0<=j<N: span(S^j e',...) in ker V^-, ker(V^+)^perp in span(S^(j+1) e',...)",
            criterion="R_plus - L >= 2",
            report_wording="R_plus - L >= 3 (off by one)",
            right_shift=right_shift_audit(),
            exact_anchor_gap_table=gap_formula_table()),
        target2=target2(),
        target1=target1(),
        disk=disk(),
        neighbour=neighbour(),
    )
    raw = encode(data)
    out = Path(__file__).resolve().parent/"TAO_AUTOPEEL_CROSSFAMILY_CERT.json"
    out.write_bytes(raw)
    check(out.read_bytes() == raw, "write parity")
    print(json.dumps(dict(file=out.name, sha256=sha256(raw).hexdigest(), verified=True),
                     sort_keys=True))


if __name__ == "__main__":
    main()
