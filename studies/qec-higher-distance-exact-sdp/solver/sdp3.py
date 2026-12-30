"""Exact model + float dual solve + exact rational certificate for the Terwilliger SDP of ((n,K,d))_2 codes."""
import numpy as np, cvxpy as cp, scipy.sparse as sps
from fractions import Fraction as Fr
from math import comb
from functools import lru_cache
from terw import Iset, gamma, block_matrix_coeffs
from lpcore import constraints

def canon(v):
    i,j,t,p = v; k = i+j-t-p
    a,b,c = sorted((i,j,k)); return (a,b,c,t-p)
KEY0 = (0,0,0,0)

@lru_cache(None)
def structure(n):
    Is = Iset(n); BMc = block_matrix_coeffs(n)
    keys = sorted({canon(v) for v in Is if (v[2]-v[3]) % 2 == 0}); kid = {c:r for r,c in enumerate(keys)}
    return Is, BMc, keys, kid

def terms(n, v, which, Kf):
    i,j,t,p = v; k = i+j-t-p; diag = (i==j==t==p)
    G = [] if (t-p) % 2 else [(canon(v), Fr(1))]
    Bk = [(canon((k,0,0,0)), Fr(1))]
    D = [(canon((i,0,0,0)), Fr(1))] if diag else []
    N = Fr(2**n)/Kf
    if which == 'G1': return G
    if which == 'G2': return Bk + [(a,-c) for a,c in G]
    if which == 'G3': return [(a, N*c) for a,c in D] + [(a,-c) for a,c in G]
    if which == 'G4': return ([(KEY0, N)] if diag else []) + [(a,-N*c) for a,c in D] + [(a,-c) for a,c in Bk] + G
    chi = 1 if (t-p) % 2 == 0 else -1
    if which == 'G2s': return [(a, chi*c) for a,c in Bk] + [(a,-c) for a,c in G]
    if which == 'G4s': return ([(KEY0, N)] if diag else []) + [(a,-N*c) for a,c in D] + [(a,-chi*c) for a,c in Bk] + G
    raise ValueError(which)

def exact_blocks(n, Kf, which):
    """list of (label, sz, entries) where entries[(r,c)] = {key: Fraction}"""
    Is, BMc, keys, kid = structure(n)
    out = []
    for (a,k),(sz,ent) in BMc.items():
        E = {}
        for r in range(sz):
            for c in range(sz):
                acc = {}
                for v,cf in ent[(r,c)]:
                    for key,w in terms(n, v, which, Kf):
                        acc[key] = acc.get(key, Fr(0)) + cf*w
                E[(r,c)] = {kk:vv for kk,vv in acc.items() if vv != 0}
        out.append(((which,a,k), sz, E))
    return out

def exact_linear_rows(n, Kf, d, shadow=True, extra=()):
    """rows: (kind, name, {key: Fraction}) kind in eq/ge, all homogeneous in z (z_KEY0 = 1)."""
    Is, BMc, keys, kid = structure(n)
    rows = []
    Akey = [canon((i,0,0,0)) for i in range(n+1)]
    Am = [3**i*comb(n,i) for i in range(n+1)]
    for kind, name, c in constraints(n, Kf, d, 2, extra=extra):
        if name.startswith('SH') and not shadow: continue
        r = {}
        for i in range(n+1):
            if c[i]: r[Akey[i]] = r.get(Akey[i], Fr(0)) + Fr(c[i])*Am[i]
        rows.append((kind, name, {k:v for k,v in r.items() if v != 0}))
    if Kf == 1:   # ((n,1,d)): pure state => A_j = 0 (1<=j<d) and A_j = B_j for all j
        rows = [(('eq', 'PS'+nm[2:], dc) if nm.startswith('BA') else (kd, nm, dc)) for kd, nm, dc in rows]
        for j in range(1, d):
            rows.append(('eq', f'PU{j}', {Akey[j]: Fr(Am[j])}))
    for i in range(1, n+1):
        rows.append(('ge', f'A{i}', {Akey[i]: Fr(Am[i])}))
    N = Fr(2**n)/Kf
    for k in range(n+1):
        r = {}
        for v in Is:
            if (v[2]-v[3]) % 2 or v[0]+v[1]-v[2]-v[3] != k: continue
            r[canon(v)] = r.get(canon(v), Fr(0)) + gamma(n,*v)
        r[Akey[k]] = r.get(Akey[k], Fr(0)) - N*Am[k]
        rows.append(('eq', f'RS{k}', {kk:vv for kk,vv in r.items() if vv != 0}))
    return rows

def solve_dual(n, K, d, use=('G1','G2','G3','G4'), shadow=True, extra=(), interior=True, verbose=False):
    Kf = Fr(K)
    Is, BMc, keys, kid = structure(n); m = len(keys)
    blocks = []
    for w in use: blocks += exact_blocks(n, Kf, w)
    rows = exact_linear_rows(n, Kf, d, shadow, extra)
    # normalisation of blocks: s_r = 1/sqrt(diag of identity image) -- use G1 identity structure
    BI = {}
    for (a,k),(sz,ent) in BMc.items():
        BI[(a,k)] = np.array([float(sum(cf for v,cf in ent[(r,r)] if v[0]==v[1]==v[2]==v[3])) for r in range(sz)])
    # assemble: coefficient identity  sum_b A_b^T vec(Y_b) + G^T nu + H^T mu = c e0
    Ys, cols = [], []
    ident_terms = [0]*m
    tr = 0
    for (lab, sz, E) in blocks:
        s = 1/np.sqrt(BI[lab[1:]])
        Y = cp.Variable((sz,sz), symmetric=True); Ys.append((lab, sz, E, s, Y))
        tr = tr + cp.trace(Y)
        # contribution to each key
        coef = {}
        for (r,c),dct in E.items():
            for key,val in dct.items():
                coef.setdefault(kid[key], []).append((r,c,float(val)*s[r]*s[c]))
        for kk, lst in coef.items():
            R = np.zeros((sz,sz))
            for r,c,v in lst: R[r,c] += v
            R = (R+R.T)/2
            ident_terms[kk] = ident_terms[kk] + cp.sum(cp.multiply(R, Y))
    nus = []
    for (kind,name,dct) in rows:
        sc = max(abs(float(v)) for v in dct.values())
        u = cp.Variable(nonneg=(kind=='ge')); nus.append((kind,name,dct,sc,u))
        for key,val in dct.items():
            ident_terms[kid[key]] = ident_terms[kid[key]] + float(val)/sc*u
    c = cp.Variable()
    cons = [Y >> 0 for (_,_,_,_,Y) in Ys] + [tr == 1]
    k0 = kid[KEY0]
    for kk in range(m):
        cons.append(ident_terms[kk] == (c if kk == k0 else 0))
    prob = cp.Problem(cp.Minimize(c), cons)
    prob.solve(solver='CLARABEL', verbose=verbose)
    cstar = c.value
    info = {'status': prob.status, 'c': cstar}
    if interior and cstar is not None and cstar < 0:
        t = cp.Variable()
        cons2 = [Y - t*np.eye(Y.shape[0]) >> 0 for (_,_,_,_,Y) in Ys] + [tr == 1, c <= cstar/2]
        cons2 += [ident_terms[kk] == (c if kk == k0 else 0) for kk in range(m)]
        prob2 = cp.Problem(cp.Maximize(t), cons2)
        prob2.solve(solver='CLARABEL', verbose=verbose)
        info.update(status2=prob2.status, t=t.value, c2=c.value)
    sol = {'Y': [(lab, sz, E, s, Y.value) for (lab,sz,E,s,Y) in Ys],
           'nu': [(kind,name,dct,sc,u.value) for (kind,name,dct,sc,u) in nus], 'keys': keys}
    return info, sol

def exactify(n, K, sol, den=2**40, eps_shift=None):
    """Round float dual to rationals, then project exactly so identity holds; returns exact certificate dict."""
    from flint import fmpq_mat, fmpq
    keys = sol['keys']; kid = {k:i for i,k in enumerate(keys)}; m = len(keys); k0 = kid[KEY0]
    def rat(x): return Fr(round(x*den), den)
    # Y in Phi (unnormalised) space: Y_phi = S Y_psi S
    Yb = []
    for (lab, sz, E, s, Yv) in sol['Y']:
        Yp = np.diag(s) @ Yv @ np.diag(s)
        Yr = [[rat((Yp[r,c]+Yp[c,r])/2) for c in range(sz)] for r in range(sz)]
        Yb.append((lab, sz, E, Yr))
    nu = []
    for (kind,name,dct,sc,u) in sol['nu']:
        val = u/sc
        q = rat(val)
        if kind == 'ge' and q < 0: q = Fr(0)
        nu.append((kind,name,dct,q))
    def residual(Yb, nu):
        v = [Fr(0)]*m
        for (lab,sz,E,Yr) in Yb:
            for (r,c),dct in E.items():
                y = Yr[r][c]
                if y == 0: continue
                for key,val in dct.items(): v[kid[key]] += y*val
        for (kind,name,dct,q) in nu:
            if q == 0: continue
            for key,val in dct.items(): v[kid[key]] += q*val
        return v
    v = residual(Yb, nu)
    # correction unknowns: equality multipliers (free) + symmetric perturbations of Y along each key-direction
    # dY_b = sum_k lam_k * Sym(E_b[k]) ; plus delta mu_e for eq rows.
    target = [-v[k] for k in range(m)]; target[k0] = Fr(0)   # we only need v_k = 0 for k != k0
    rowsidx = [k for k in range(m) if k != k0]
    # build linear map columns
    colvecs = []
    dirs = []
    for kk in range(m):
        # direction: matrices D_b = Sym(E_b coefficient of key kk)
        Dl = []
        vec = [Fr(0)]*m
        for bi,(lab,sz,E,Yr) in enumerate(Yb):
            Dm = {}
            for (r,c),dct in E.items():
                if keys[kk] in dct:
                    val = dct[keys[kk]]
                    Dm[(r,c)] = Dm.get((r,c),Fr(0)) + val/2; Dm[(c,r)] = Dm.get((c,r),Fr(0)) + val/2
            if Dm:
                Dl.append((bi, Dm))
                for (r,c),dv in Dm.items():
                    for key,val in E[(r,c)].items(): vec[kid[key]] += dv*val
        if Dl:
            dirs.append(('Y', Dl)); colvecs.append(vec)
    for ei,(kind,name,dct,q) in enumerate(nu):
        if kind != 'eq': continue
        vec = [Fr(0)]*m
        for key,val in dct.items(): vec[kid[key]] += val
        dirs.append(('mu', ei)); colvecs.append(vec)
    A = [[colvecs[j][k] for j in range(len(colvecs))] for k in rowsidx]
    b = [target[k] for k in rowsidx]
    # least-norm exact solution: solve (A A^T) w = b, x = A^T w  (use flint); fall back to rank handling
    import flint
    Am = flint.fmpq_mat(len(A), len(colvecs), [flint.fmpq(x.numerator, x.denominator) for row in A for x in row])
    bm = flint.fmpq_mat(len(b), 1, [flint.fmpq(x.numerator, x.denominator) for x in b])
    AAt = Am * Am.transpose()
    try:
        w = AAt.solve(bm)
    except Exception:
        # rank deficient: use rref-based particular solution of A x = b
        aug = Am.tolist()
        raise
    x = Am.transpose() * w
    xs = [Fr(int(x[j,0].p), int(x[j,0].q)) for j in range(len(colvecs))]
    for j,(typ, data) in enumerate(dirs):
        if xs[j] == 0: continue
        if typ == 'Y':
            for bi, Dm in data:
                lab,sz,E,Yr = Yb[bi]
                for (r,c),dv in Dm.items(): Yr[r][c] += xs[j]*dv
        else:
            kind,name,dct,q = nu[data]; nu[data] = (kind,name,dct,q+xs[j])
    v2 = residual(Yb, nu)
    assert all(v2[k] == 0 for k in rowsidx), 'projection failed'
    return {'Y': [(lab,sz,Yr) for (lab,sz,E,Yr) in Yb], 'nu': [(kind,name,q) for (kind,name,dct,q) in nu], 'c': v2[k0]}

def ldl_psd(M):
    """exact LDL^T; returns (ok, D) ok if PSD (allows zero pivots with zero rows)."""
    n = len(M); A = [row[:] for row in M]; D = []
    for k in range(n):
        p = A[k][k]
        if p < 0: return False, None
        if p == 0:
            if any(A[i][k] != 0 for i in range(k+1, n)): return False, None
            D.append(p); continue
        D.append(p)
        for i in range(k+1, n):
            f = A[i][k]/p
            if f == 0: continue
            for j in range(k+1, n): A[i][j] -= f*A[k][j]
    return True, D
