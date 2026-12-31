#!/usr/bin/env python3
"""Vector 2 Wall-1 computation (v3, corrected): exact RR congruence analysis on
integral Albert lattices J_3(O_int), O_int in {D8*, E8, Z8, D8}.

Conventions: FANO table; slots x1=X23, x2=X31, x3=X12;
N(X) = d1d2d3 - d1|x1|^2 - d2|x2|^2 - d3|x3|^2 + 2*Re((x1 x2) x3)
     [verified: 6N = tr(X^3) on the slot triple (e1,e2,e3) gives N=-2]
T(X,Y,Z) = <X x Y, Z>,  T(X,X,X) = 6N(X),
T(b_a,b_b,b_c) = N(a+b+c)-N(a+b)-N(a+c)-N(b+c)+N(a)+N(b)+N(c)   (NO factor 6).

RR master condition: exists integral linear c2 with
    2*kappa*N(D) + c2.D = 0 (mod 12)  for all D in Lambda.
phi_kappa(D) := 2*kappa*N(D) mod 12 must be additive. CRT:
  mod 3: kappa*B = 0 mod 3  <=>  kappa=0 mod 3  or  N mod 3 linear on Lambda/3L
  mod 4: 2*kappa*B = 0 mod 4 <=>  kappa even       or  N mod 2 linear on Lambda/2L
B(D,D') = N(D+D')-N(D)-N(D').
All arithmetic exact: integers / Fractions; mod-p work with integer coords of 2X.
"""
from fractions import Fraction as Fr
from collections import defaultdict, Counter
import itertools, sys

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

def omul_int(x, y):
    """integer octonion product (coords are ints)"""
    z = [0]*8
    for i in range(8):
        if x[i] == 0: continue
        xi = x[i]
        for j in range(8):
            if y[j] == 0: continue
            s, k = TAB[(i,j)]
            z[k] += s*xi*y[j]
    return z

def odot(x, y): return sum(a*b for a, b in zip(x, y))
def E(i): return [Fr(1) if k == i else Fr(0) for k in range(8)]
S = [Fr(1,2)]*8
def _sub(x, y): return [a-b for a, b in zip(x, y)]
def _add(x, y): return [a+b for a, b in zip(x, y)]

def basis_D8star(): return [E(i) for i in range(7)] + [S]
def basis_E8(): return [_sub(E(i), E(7)) for i in range(1, 7)] + [_add(E(6), E(7)), S]
def basis_Z8(): return [E(i) for i in range(8)]
def basis_D8(): return [_sub(E(i), E(7)) for i in range(7)] + [_add(E(6), E(7))]
LATTICES = {'D8*': basis_D8star(), 'E8': basis_E8(), 'Z8': basis_Z8(), 'D8': basis_D8()}

# J_3 element coords: 27-vector [d1,d2,d3, x1(8), x2(8), x3(8)]
def jcoords_d(d1, d2, d3): return [Fr(d1), Fr(d2), Fr(d3)] + [Fr(0)]*24
def jcoords_slot(s, u):
    c = [Fr(0)]*27
    for a in range(8): c[3 + (s-1)*8 + a] = u[a]
    return c
def build_basis_coords(obasis):
    B = [jcoords_d(1,0,0), jcoords_d(0,1,0), jcoords_d(0,0,1)]
    for s in (1,2,3):
        for u in obasis:
            B.append(jcoords_slot(s, u))
    return B

def det_frac(c):
    """det from Fraction coords (correct Re term: 2*coord0((x1 x2) x3))"""
    d1, d2, d3 = c[0], c[1], c[2]
    x1 = c[3:11]; x2 = c[11:19]; x3 = c[19:27]
    return (d1*d2*d3 - d1*odot(x1,x1) - d2*odot(x2,x2) - d3*odot(x3,x3)
            + 2*omul(omul(x1,x2), x3)[0])

def det_int2(c2):
    """det(2X) from INTEGER coords of 2X; returns exact integer (divisible by 8
    when X is in the lattice)."""
    d1, d2, d3 = c2[0], c2[1], c2[2]
    x1 = c2[3:11]; x2 = c2[11:19]; x3 = c2[19:27]
    n1 = sum(a*a for a in x1); n2 = sum(a*a for a in x2); n3 = sum(a*a for a in x3)
    t = omul_int(omul_int(x1, x2), x3)
    return d1*d2*d3 - d1*n1 - d2*n2 - d3*n3 + 2*t[0]

out = []
def rep(s=""):
    print(s, flush=True); out.append(s)

def solve_mod(mat, rhs, p):
    m = [list(row) + [r] for row, r in zip(mat, rhs)]
    rows = len(m); cols = len(mat[0]) if mat else 0
    r = 0; piv = []
    for c in range(cols):
        pr = next((i for i in range(r, rows) if m[i][c] % p != 0), None)
        if pr is None: continue
        m[r], m[pr] = m[pr], m[r]
        inv = pow(m[r][c] % p, -1, p)
        m[r] = [(v*inv) % p for v in m[r]]
        for i in range(rows):
            if i != r and m[i][c] % p != 0:
                f = m[i][c] % p
                m[i] = [(a - f*b) % p for a, b in zip(m[i], m[r])]
        piv.append(c); r += 1
        if r == rows: break
    for i in range(r, rows):
        if all(v % p == 0 for v in m[i][:cols]) and m[i][cols] % p != 0:
            return None
    sol = [0]*cols
    for i, c in enumerate(piv):
        sol[c] = m[i][cols] % p
    return sol

def analyze(name, B, kappas=range(1, 25)):
    """B: list of 27-coord Fraction vectors (a Z-basis of the lattice)."""
    n = len(B)
    rep(f"--- lattice {name} : rank {n} ---")
    # integer coords of 2*b_i
    B2 = [[int(2*v) for v in b] for b in B]
    if B2 != [[2 * v for v in b] for b in B]:
        raise ValueError("doubled coordinates are not integral")
    # N on basis (exact): det(b_i) = det(2b_i)/8
    N = []
    for b2 in B2:
        d2 = det_int2(b2)
        if d2 % 8 != 0: raise ValueError("det not integral on basis!")
        N.append(d2 // 8)
    rep(f"  N(b_i) = {N}")
    # ---- tensor T_ijk (NO factor 6) ----
    def Nsum(idxs):
        c2 = [0]*27
        for i in idxs:
            bi = B2[i]
            for k in range(27): c2[k] += bi[k]
        d2 = det_int2(c2)
        if d2 % 8 != 0: raise ValueError("det not integral in Nsum")
        return d2 // 8
    T = {}
    for a in range(n):
        for b in range(a, n):
            for c in range(b, n):
                T[(a,b,c)] = (Nsum((a,b,c)) - Nsum((a,b)) - Nsum((a,c)) - Nsum((b,c))
                              + N[a] + N[b] + N[c])
    rep(f"  tensor T_ijk computed ({len(T)} entries); T(0,1,2)={T.get((0,1,2))}, T(0,0,0)={T.get((0,0,0))} (should be 6N(b_0)=0)")
    # sanity: T(a,a,a) = 6N(a)
    if not all(T[(a,a,a)] == 6*N[a] for a in range(n)): raise ValueError("T(a,a,a) != 6N(a)")
    # ---- N mod 2 via multilinear reduction of T mod 12 over field Z/2 ----
    ml = defaultdict(int)
    for a in range(n):
        for b in range(n):
            for c in range(n):
                t = T.get(tuple(sorted((a,b,c))))
                if t: ml[frozenset((a,b,c))] += t
    red2 = {s: v % 12 for s, v in ml.items() if v % 12 != 0}
    integ2 = all(v % 6 == 0 for v in red2.values())
    nmod2 = {s: (v//6) % 2 for s, v in red2.items() if v % 6 == 0 and (v//6) % 2 != 0}
    lin2 = all(len(s) <= 1 for s in nmod2)
    zero2 = len(nmod2) == 0
    rep(f"  N mod 2: integral={integ2}, nonzero coeffs={len(nmod2)}, LINEAR={lin2}, ZERO={zero2}")
    if nmod2:
        rep(f"    mod-2 monomials: {sorted((sorted(s), c) for s, c in nmod2.items())[:10]}")
    # ---- N mod 3 via direct evaluation + interpolation over field Z/3 ----
    p = 3
    def Nmod3_point(x):  # x: dict var->val in {0,1,2}; returns N mod 3
        c2 = [0]*27
        for i, v in x.items():
            if v == 0: continue
            bi = B2[i]
            for k in range(27): c2[k] += v*bi[k]
        d2 = det_int2(c2)
        if d2 % 8 != 0: raise ValueError("det not integral in mod-3 point eval")
        return (d2 // 8) % p
    coeffs3 = {}
    by_support = {}
    def monomial_value(m, pt, S_):
        v = 1
        for (var, e) in m:
            v = v * pow(pt[S_.index(var)], e, p) % p
        return v
    nmon = 0
    for d in (1, 2, 3):
        for S_ in itertools.combinations(range(n), d):
            mons = [tuple(sorted(zip(S_, exps))) for exps in itertools.product((1,2), repeat=d)
                    if sum(exps) <= 3]
            if not mons: continue
            nmon += len(mons)
            pts = list(itertools.product((0,1,2), repeat=d))
            mat = []; rhs = []
            for pt in pts:
                x = {S_[i]: pt[i] for i in range(d) if pt[i] != 0}
                val = Nmod3_point(x)
                for size in range(1, d):
                    for support in itertools.combinations(S_, size):
                        for m, c in by_support[support].items():
                            val = (val - c * monomial_value(m, pt, S_)) % p
                rhs.append(val)
                mat.append([monomial_value(m, pt, S_) for m in mons])
            sol = solve_mod(mat, rhs, p)
            if sol is None:
                rep(f"  ERROR inconsistent on support {S_}"); sys.exit(1)
            by_support[S_] = {m: c % p for m, c in zip(mons, sol) if c % p}
            coeffs3.update(by_support[S_])
    if not integ2:
        raise ValueError("nonintegral reduced mod-2 coefficients")
    lin3 = all(sum(e for _, e in m) <= 1 for m in coeffs3)
    zero3 = len(coeffs3) == 0
    rep(f"  N mod 3: nonzero coeffs={len(coeffs3)}/{nmon}, LINEAR={lin3}, ZERO={zero3}")
    if coeffs3 and not lin3:
        rep(f"    mod-3 deg>=2 monomials: {sorted((m, c) for m, c in coeffs3.items() if sum(e for _,e in m)>=2)[:8]}")
    # ---- cross-check mod-3 condition via tensor polynomial P2 = 2B ----
    P2 = defaultdict(int)
    for a in range(n):
        for b in range(n):
            for c in range(n):
                t = T.get(tuple(sorted((a,b,c))))
                if not t: continue
                t %= 3
                if not t: continue
                cc = Counter(); cc[a] += 1; cc[b] += 1; cc[n+c] += 1
                P2[tuple(sorted(cc.items()))] += t
                cc = Counter(); cc[a] += 1; cc[n+b] += 1; cc[n+c] += 1
                P2[tuple(sorted(cc.items()))] += t
    red = defaultdict(int)
    for key, v in P2.items():
        mm = Counter()
        for (var, e) in key:
            while e >= 3: e -= 2
            mm[var] += e
        red[tuple(sorted((var, e) for var, e in mm.items() if e))] += v
    red = {k: v % 3 for k, v in red.items() if v % 3}
    # P2 = 2B; B=0 mod 3 <=> P2=0 mod 3 <=> N mod 3 additive <=> linear
    rep(f"  P2=2B mod 3 nonzero reduced coeffs: {len(red)} (expect 0 iff N mod 3 linear: {lin3})")
    if (not red) != lin3:
        raise ValueError("mod-3 additivity routes disagree")
    # ---- admissible kappa ----
    adm = []
    for kap in kappas:
        ok3 = (kap % 3 == 0) or lin3
        ok4 = (kap % 2 == 0) or lin2
        if ok3 and ok4: adm.append(kap)
    rep(f"  ADMISSIBLE kappa (phi_kappa additive mod 12): {adm}")
    for kap in adm:
        allN0 = all(v == 0 for v in N)
        c2mod12 = [(-2*kap*N[i]) % 12 for i in range(n)]
        rep(f"    kappa={kap}: forced c2 mod 12 on basis: {c2mod12 if not allN0 else 'ALL ZERO'}"
            + ("" if not allN0 else " => phi=0 => c2 = 0 (mod 12) FORCED, c2 in 12*Lambda^v"))
        c2z = ((kap % 2 == 0) or zero2) and ((kap % 3 == 0) or zero3)
        rep(f"    kappa={kap}: c2=0 RR-admissible (kap*N=0 mod 6 everywhere)? {c2z}")
    rep("")
    return adm, N, lin2, lin3, zero2, zero3

results = {}
for name in ('D8*', 'E8', 'Z8', 'D8'):
    B = build_basis_coords(LATTICES[name])
    results[name] = analyze(name, B)
    if results[name][0] != [6, 12, 18, 24]:
        raise ValueError(name + ': RR scan differs')

# sanity: J_3(Z) rank-6 sublattice (real symmetric integer matrices) - E^3: kappa=6, c2=0
rep("--- sanity: J_3(Z) rank-6 sublattice (E^3 model: expect kappa=6 admissible, c2=0 ok) ---")
B6 = [jcoords_d(1,0,0), jcoords_d(0,1,0), jcoords_d(0,0,1),
      jcoords_slot(1, E(0)), jcoords_slot(2, E(0)), jcoords_slot(3, E(0))]
if analyze('J_3(Z) sub', B6, [1, 2, 3, 4, 5, 6, 7, 12])[0] != [6, 12]:
    raise ValueError('J_3(Z): RR scan differs')

rep("RR lock analysis complete: %d report lines generated" % len(out))
