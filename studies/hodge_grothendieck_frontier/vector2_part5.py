#!/usr/bin/env python3
"""Vector 2 Part 5: validation cross-checks + rank-1/rank-2 dictionary +
companion study A Theorem 4 quadratic rank-1 arc, all exact (ints/Fractions, zero floats).

Element ops on J_3(O) in coords [d1,d2,d3, x1(8), x2(8), x3(8)].
N(X) = d1d2d3 - d1|x1|^2 - d2|x2|^2 - d3|x3|^2 + 2*coord0((x1 x2) x3).
X^# = X^2 - tr(X) X + s(X)*1, s(X) = (tr(X)^2 - tr(X^2))/2  (matrix product).
"""
from fractions import Fraction as Fr
from collections import defaultdict, Counter
import itertools, random, sys

FANO = [(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)]
TAB = {}
for i in range(8):
    for j in range(8):
        if i == 0 or j == 0: s, k = 1, i+j
        elif i == j: s, k = -1, 0
        else:
            for line in FANO:
                if i in line and j in line:
                    k = next(a for a in line if a not in (i,j))
                    s = 1 if (line.index(j)-line.index(i)) % 3 == 1 else -1
                    break
        TAB[(i,j)] = (s, k)

def omul(x, y):
    z = [Fr(0)]*8
    for i in range(8):
        if x[i] == 0: continue
        xi = x[i]
        for j in range(8):
            if y[j] == 0: continue
            s, k = TAB[(i,j)]
            z[k] += s*xi*y[j]
    return z
def oconj(x): return [x[0]] + [-c for c in x[1:]]
def odot(x, y): return sum(a*b for a, b in zip(x, y))
def E(i): return [Fr(1) if k == i else Fr(0) for k in range(8)]
S = [Fr(1,2)]*8
def _sub(x, y): return [a-b for a, b in zip(x, y)]
def _add(x, y): return [a+b for a, b in zip(x, y)]
def basis_D8star(): return [E(i) for i in range(7)] + [S]

# ---- element ops in 27-coords ----
def jadd(X, Y): return [a+b for a, b in zip(X, Y)]
def jsub(X, Y): return [a-b for a, b in zip(X, Y)]
def jscal(c, X): return [c*a for a in X]
def jzero(): return [Fr(0)]*27
def jd(d1, d2, d3): return [Fr(d1), Fr(d2), Fr(d3)] + [Fr(0)]*24
def jslot(s, u):
    c = [Fr(0)]*27
    for a in range(8): c[3+(s-1)*8+a] = u[a]
    return c
def jdet(X):
    d1, d2, d3 = X[0], X[1], X[2]
    x1 = X[3:11]; x2 = X[11:19]; x3 = X[19:27]
    return (d1*d2*d3 - d1*odot(x1,x1) - d2*odot(x2,x2) - d3*odot(x3,x3)
            + 2*omul(omul(x1,x2), x3)[0])
def jtr(X): return X[0]+X[1]+X[2]
def sc(v): return [Fr(v)] + [Fr(0)]*7
def jmat(X):
    d1, d2, d3 = X[0], X[1], X[2]
    x1 = X[3:11]; x2 = X[11:19]; x3 = X[19:27]
    return [[sc(d1), x3, oconj(x2)],
            [oconj(x3), sc(d2), x1],
            [x2, oconj(x1), sc(d3)]]
def junmat(M):
    return [M[0][0][0], M[1][1][0], M[2][2][0]] + M[1][2] + M[2][0] + M[0][1]
def jmm(A, B):
    out = [[[Fr(0)]*8 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            acc = [Fr(0)]*8
            for k in range(3):
                p = omul(A[i][k], B[k][j])
                acc = [a+b for a, b in zip(acc, p)]
            out[i][j] = acc
    return out
def jsquare(X):
    M = jmat(X)
    return junmat(jmm(M, M))
def jor(X, Y):
    MX, MY = jmat(X), jmat(Y)
    P = jmm(MX, MY); Q = jmm(MY, MX)
    R = [[[(a+b)/2 for a, b in zip(P[i][j], Q[i][j])] for j in range(3)] for i in range(3)]
    return junmat(R)
def jadjoint(X):
    X2 = jsquare(X)
    t = jtr(X); trX2 = jtr(X2)
    s = (t*t - trX2)/2
    Y = jsub(X2, jscal(t, X))
    return jadd(Y, jd(s, s, s))
def jcross(X, Y):
    return jsub(jsub(jadjoint(jadd(X, Y)), jadjoint(X)), jadjoint(Y))
def jtrace(X, Y):
    return (X[0]*Y[0] + X[1]*Y[1] + X[2]*Y[2]
            + 2*sum(odot(X[3+i*8:11+i*8], Y[3+i*8:11+i*8]) for i in range(3)))

out = []
def rep(s=""):
    print(s, flush=True); out.append(s)

rep("="*70)
rep("PART 5a: validation cross-checks (direct evaluation vs tensor analysis)")
rep("="*70)
ob = basis_D8star()
B = [jd(1,0,0), jd(0,1,0), jd(0,0,1)] + [jslot(s, u) for s in (1,2,3) for u in ob]
n = 27
rng = random.Random(31337)
# random lattice elements: check det integral, Jordan identity, adjoint formula
bad = 0
for _ in range(60):
    X = jzero()
    for b in B:
        c = rng.randint(-2, 2)
        if c: X = jadd(X, jscal(Fr(c), b))
    if jdet(X).denominator != 1: bad += 1
    # Jordan identity X o X^# = N(X)*1
    if jor(X, jadjoint(X)) != jd(jdet(X), jdet(X), jdet(X)): bad += 1
    # cross identity: X x X = 2 X^#
    if jcross(X, X) != jscal(Fr(2), jadjoint(X)): bad += 1
    # polarization: N(X+Y)-N(X)-N(Y) = <X^#,Y> + <X,Y^#>
    Y = jzero()
    for b in B:
        c = rng.randint(-2, 2)
        if c: Y = jadd(Y, jscal(Fr(c), b))
    lhs = jdet(jadd(X, Y)) - jdet(X) - jdet(Y)
    rhs = jtrace(jadjoint(X), Y) + jtrace(X, jadjoint(Y))
    if lhs != rhs: bad += 1
if bad:
    raise ValueError("bad: %d mismatches" % bad)
rep(f"  random-element checks (det integral, Jordan identity, X x X = 2X^#, polarization): bad = {bad}/60")

# trace form nondegeneracy: det of Gram matrix
G = [[jtrace(B[i], B[j]) for j in range(n)] for i in range(n)]
# exact determinant via fraction-free Bareiss
def bareiss_det(M):
    M = [row[:] for row in M]
    nn = len(M); sign = 1; prev = Fr(1)
    for k in range(nn-1):
        if M[k][k] == 0:
            sw = next((i for i in range(k+1, nn) if M[i][k] != 0), None)
            if sw is None: return Fr(0)
            M[k], M[sw] = M[sw], M[k]; sign = -sign
        for i in range(k+1, nn):
            for j in range(k+1, nn):
                M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j]) / prev
        prev = M[k][k]
    return sign * M[nn-1][nn-1]
detG = bareiss_det(G)
if detG != 2 ** 18:
    raise ValueError("trace Gram determinant differs")
rep(f"  det of trace-form Gram matrix on J_3(D8*) basis: {detG}  (nonzero => T nondegenerate)")

# mod-2 / mod-3 direct-vs-tensor cross-check on J_3(D8*)
B2 = [[int(2*v) for v in b] for b in B]
def det_int2(c2):
    d1, d2, d3 = c2[0], c2[1], c2[2]
    x1 = c2[3:11]; x2 = c2[11:19]; x3 = c2[19:27]
    n1 = sum(a*a for a in x1); n2 = sum(a*a for a in x2); n3 = sum(a*a for a in x3)
    def omuli(x, y):
        z = [0]*8
        for i in range(8):
            if x[i] == 0: continue
            for j in range(8):
                if y[j] == 0: continue
                s, k = TAB[(i,j)]
                z[k] += s*x[i]*y[j]
        return z
    t = omuli(omuli(x1, x2), x3)
    return d1*d2*d3 - d1*n1 - d2*n2 - d3*n3 + 2*t[0]
def Nmod_point(x, p):
    c2 = [0]*27
    for i, v in x.items():
        if v == 0: continue
        bi = B2[i]
        for k in range(27): c2[k] += v*bi[k]
    d2 = det_int2(c2)
    if d2 % 8 != 0: raise ValueError("det not integral in mod-p point eval")
    return (d2//8) % p
# tensor-based mod-2 monomial representation (recompute quickly)
N = []
for b2 in B2:
    d2 = det_int2(b2)
    if d2 % 8 != 0: raise ValueError("det not integral on basis")
    N.append(d2//8)
def Nsum(idxs):
    c2 = [0]*27
    for i in idxs:
        for k in range(27): c2[k] += B2[i][k]
    d2 = det_int2(c2)
    if d2 % 8 != 0: raise ValueError("det not integral in Nsum")
    return d2//8
T = {}
for a in range(n):
    for b in range(a, n):
        for c in range(b, n):
            T[(a,b,c)] = (Nsum((a,b,c)) - Nsum((a,b)) - Nsum((a,c)) - Nsum((b,c)) + N[a]+N[b]+N[c])
ml = defaultdict(int)
for a in range(n):
    for b in range(n):
        for c in range(n):
            t = T.get(tuple(sorted((a,b,c))))
            if t: ml[frozenset((a,b,c))] += t
red2 = {s: v % 12 for s, v in ml.items() if v % 12}
nmod2 = {s: (v//6) % 2 for s, v in red2.items() if v % 6 == 0 and (v//6) % 2}
def Nmod2_via_monomials(x):
    v = 0
    for s, c in nmod2.items():
        if all(x.get(i, 0) % 2 == 1 for i in s):
            v = (v + c) % 2
    return v
bad2 = 0
for _ in range(300):
    x = {i: rng.randint(0, 5) for i in range(n) if rng.randrange(10) < 3}
    direct = Nmod_point(x, 2)
    via = Nmod2_via_monomials({i: v % 2 for i, v in x.items()})
    if direct != via: bad2 += 1
if bad2:
    raise ValueError("bad2: %d mismatches" % bad2)
rep(f"  mod-2 cross-check (direct det vs tensor monomials) on 300 random points: mismatches = {bad2}")

rep("")
rep("="*70)
rep("PART 5b: rank-1 / rank-2 dictionary (exact)")
rep("="*70)
D1, D2, D3 = jd(1,0,0), jd(0,1,0), jd(0,0,1)
one = E(0)
rep(f"  D1^# = {jadjoint(D1)[:3]}... (zero?) {all(v==0 for v in jadjoint(D1))}, det(D1) = {jdet(D1)}")
rep(f"  D1 x D2 = D3? {jcross(D1, D2) == D3}")
X = jadd(jd(1,1,0), jslot(3, one))   # [[1,1,0],[1,1,0],[0,0,0]] rank-1 matrix
rep(f"  X = diag(1,1,0)+slot3(1): X^# zero? {all(v==0 for v in jadjoint(X))}, det = {jdet(X)}")
Y = jadd(D1, D2)                       # rank 2
rep(f"  Y = D1+D2: det = {jdet(Y)} (rank<=2), Y^# = D3? {jadjoint(Y) == D3} (nonzero => rank 2)")
if any(jadjoint(D1)) or jcross(D1, D2) != D3:
    raise ValueError("diagonal rank witnesses differ")
if jdet(X) != 0 or any(jadjoint(X)) or jdet(Y) != 0 or jadjoint(Y) != D3:
    raise ValueError("rank-one or rank-two witness differs")
rep("  For a nonzero class, rank one is equivalent to vanishing adjoint.")

rep("")
rep("="*70)
rep("PART 5c: companion study A Thm 4 arc f(m) = f1 + m w + m^2 q f2 - exact verification")
rep("="*70)
f1 = D1; f2 = D2; w = jslot(3, one)   # slot x3 = X12; |w|^2 = 1 => q = |w|^2/(alpha*beta) = 1
q = Fr(1)
if (any(jcross(f1, w)) or any(jcross(f2, w))
        or jcross(w, w) != jscal(-2 * q, jcross(f1, f2))):
    raise ValueError("arc cross-product identities differ")
rep(f"  f1=D1, f2=D2, w=slot3(1); |w|^2 = {odot(one,one)}; q = {q}")
rep(f"  W-condition: f1 x w = 0? {all(v==0 for v in jcross(f1, w))}; f2 x w = 0? {all(v==0 for v in jcross(f2, w))}")
rep(f"  w^2 = -2q f1 f2?  w x w = {jcross(w, w)[:3]}... vs -2q (f1 x f2) = {jscal(-2*q, jcross(f1, f2))[:3]}... "
    f"equal: {jcross(w, w) == jscal(-2*q, jcross(f1, f2))}")
def f_of_m(m):
    return jadd(jadd(f1, jscal(Fr(m), w)), jscal(Fr(m*m)*q, f2))
# f(m)^# is a polynomial in m of degree <= 4; interpolate at m=0..4 and check all coeffs vanish
vals = [jadjoint(f_of_m(m)) for m in range(5)]
# finite differences of order 5 must vanish; check via Newton coefficients
def newton_coeffs(vals):
    # vals[i] = P(i); returns coefficients c_k with P(m) = sum c_k * binom(m, k)
    cs = []
    cur = vals[:]
    for k in range(len(vals)):
        cs.append(cur[0])
        cur = [cur[i+1]-cur[i] for i in range(len(cur)-1)]
    return cs
allzero = True
for coord in range(27):
    cs = newton_coeffs([v[coord] for v in vals])
    if any(c != 0 for c in cs):
        allzero = False
        rep(f"  coord {coord}: Newton coeffs {cs}")
if not allzero or any(jdet(f_of_m(m)) != 0 for m in range(7)):
    raise ValueError("arc adjoint or determinant differs")
rep(f"  f(m)^# = 0 for all m (polynomial identity, degree<=4, checked at m=0..4): {allzero}")
rep(f"  det(f(m)) = 0 for m=0..6: {all(jdet(f_of_m(m)) == 0 for m in range(7))}")
if any(jtr(f_of_m(m)) != 1 + m * m for m in range(3)):
    raise ValueError("arc trace coefficients differ")
rep("  tr(f(m)) = 1 + m^2 by the degree-two grid")
# c2 growth: for any linear c2, c2.f(m) = c2(f1) + m c2(w) + m^2 q c2(f2)
rep(f"  c2.f(m) is quadratic in m with leading coeff q*c2(f2) = c2(D2) - growth m^2 iff c2(D2) > 0")

rep("")
rep("="*70)
rep("PART 5d: ray parabola in V = span(f1, w, f2): rank-1 locus = quadric ab = q m^2")
rep("="*70)
def X_of(a, m, b):
    return jadd(jadd(jscal(Fr(a), f1), jscal(Fr(m), w)), jscal(Fr(b), f2))
# X^# coords are polynomials of total degree <= 2 in (a,m,b); interpolate on grid {0,1,2}^3
grid = list(itertools.product((0,1,2), repeat=3))
# monomials of total degree <=2 in 3 vars
mons = [(i,j,k) for i in range(3) for j in range(3) for k in range(3) if i+j+k <= 2]
def solve_frac(mat, rhs):
    m = [list(row)+[r] for row, r in zip(mat, rhs)]
    rows = len(m); cols = len(mat[0]); r = 0; piv = []
    for c in range(cols):
        pr = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if pr is None: continue
        m[r], m[pr] = m[pr], m[r]
        pv = m[r][c]
        m[r] = [v/pv for v in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                f = m[i][c]
                m[i] = [a - f*b for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
        if r == rows: break
    sol = [Fr(0)]*cols
    for i, c in enumerate(piv): sol[c] = m[i][cols]
    return sol
polys = []  # per coordinate: dict monomial -> coeff
for coord in range(27):
    mat = []; rhs = []
    for (a, m, b) in grid:
        X = X_of(a, m, b)
        Xs = jadjoint(X)
        rhs.append(Xs[coord])
        mat.append([Fr(a**i * m**j * b**k) for (i, j, k) in mons])
    sol = solve_frac(mat, rhs)
    polys.append({mons[i]: sol[i] for i in range(len(mons)) if sol[i] != 0})
# verify on off-grid points
badp = 0
for _ in range(200):
    a, m, b = rng.randint(-3, 3), rng.randint(-3, 3), rng.randint(-3, 3)
    X = X_of(a, m, b); Xs = jadjoint(X)
    for coord in range(27):
        v = sum(c * Fr(a**i * m**j * b**k) for (i, j, k), c in polys[coord].items())
        if v != Xs[coord]: badp += 1
if badp:
    raise ValueError("badp: %d mismatches" % badp)
rep(f"  polynomial interpolation of X^#(a,m,b) verified on 200 random off-grid points: mismatches = {badp}")
want = [{(1, 0, 1): Fr(1), (0, 2, 0): Fr(-1)} if i == 2 else {}
        for i in range(27)]
if polys != want:
    raise ValueError("quadric adjoint polynomial differs")
rep("  X^# = (ab - m^2) D3. Nonzero points on the quadric have rank one.")
# verify rank-1 on the quadric
okq = all(all(v == 0 for v in jadjoint(X_of(a, m, b)))
          for (a, m, b) in [(1,1,1), (2,2,2), (1,2,4), (4,2,1), (1,3,9), (9,3,1), (2,4,8)])
rep(f"  X^# = 0 on quadric points ab=m^2 (sampled): {okq}")
# and off-quadric nonzero
okoff = all(any(v != 0 for v in jadjoint(X_of(a, m, b)))
            for (a, m, b) in [(1,0,1), (0,1,0), (1,1,2), (2,1,1), (1,2,1)])
rep(f"  X^# != 0 off the quadric (sampled): {okoff}")
if not (okq and okoff):
    raise ValueError("sampled rank on or off the quadric differs")

rep("PART 5 analysis complete: %d report lines generated" % len(out))
