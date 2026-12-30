"""Margin-maximizing Terwilliger SDP for general ((n,K,d))_2 codes. Floats only (solver side)."""
import numpy as np, cvxpy as cp, scipy.sparse as sps
from math import comb
from functools import lru_cache
from terw import Iset, gamma, block_matrix_coeffs
from lpcore import constraints

def canon(v):
    i,j,t,p = v; k = i+j-t-p
    a,b,c = sorted((i,j,k)); return (a,b,c,t-p)

@lru_cache(None)
def structure(n):
    Is = Iset(n); BMc = block_matrix_coeffs(n)
    keys = sorted({canon(v) for v in Is if (v[2]-v[3]) % 2 == 0}); kid = {c:r for r,c in enumerate(keys)}
    return Is, BMc, keys, kid

def affine_terms(n, v, which, K):
    """coefficient of M_v in matrix `which` as list of (key|None, coeff); None = constant."""
    i,j,t,p = v; k = i+j-t-p; diag = (i==j==t==p); out = []
    G = [] if (t-p) % 2 else [(canon(v), 1.0)]
    Bk = [(canon((k,0,0,0)), 1.0)]
    D = [(canon((i,0,0,0)), 1.0)] if diag else []
    if which == 'G1': return G
    if which == 'G2': return Bk + [(a,-c) for a,c in G]
    if which == 'G3': return [(a, 2**n/K*c) for a,c in D] + [(a,-c) for a,c in G]
    if which == 'G4': return ([(None, 2**n/K)] if diag else []) + [(a,-2**n/K*c) for a,c in D] + [(a,-c) for a,c in Bk] + G

def block_maps(n, K, which):
    Is, BMc, keys, kid = structure(n)
    # identity normalisation
    out = []
    for (a,k),(sz,ent) in BMc.items():
        Iblk = np.zeros((sz,sz))
        for r in range(sz):
            for v,cf in ent[(r,r)]:
                if v[0]==v[1]==v[2]==v[3]: Iblk[r,r] += float(cf)
        s = 1/np.sqrt(np.diag(Iblk))
        Mlin = np.zeros((sz*sz, len(keys))); c0 = np.zeros(sz*sz)
        for r in range(sz):
            for c in range(sz):
                for v,cf in ent[(r,c)]:
                    for key,w in affine_terms(n, v, which, K):
                        if key is None: c0[r*sz+c] += float(cf)*w*s[r]*s[c]
                        else: Mlin[r*sz+c, kid[key]] += float(cf)*w*s[r]*s[c]
        out.append(((which,a,k), sz, Mlin, c0, s))
    return out

def lp_rows(n, K, d, shadow=True, extra=()):
    Is, BMc, keys, kid = structure(n)
    rows = []
    for kind, name, c in constraints(n, K, d, 2, extra=extra):
        if name.startswith('SH') and not shadow: continue
        rows.append((kind, name, c))
    return rows

def solve_margin(n, K, d, use=('G1','G2'), shadow=True, extra=(), verbose=False, rowsum=True):
    Is, BMc, keys, kid = structure(n)
    z = cp.Variable(len(keys)); lam = cp.Variable()
    Avec = lambda i: 3**i*comb(n,i)*z[kid[canon((i,0,0,0))]]
    cons = [z[kid[canon((0,0,0,0))]] == 1]
    for kind,name,c in lp_rows(n,K,d,shadow,extra):
        s = max(abs(x) for x in c)
        e = sum(float(c[i])/s*Avec(i) for i in range(n+1))
        cons.append(e == 0 if kind=='eq' else e >= 0)
    if rowsum:
        R = np.zeros((n+1, len(keys)))
        for v in Is:
            if (v[2]-v[3]) % 2: continue
            k = v[0]+v[1]-v[2]-v[3]; R[k, kid[canon(v)]] += gamma(n,*v)
        for k in range(n+1):
            R[k, kid[canon((k,0,0,0))]] -= 2**n/K*3**k*comb(n,k)
            sc = np.abs(R[k]).max(); cons.append((R[k]/sc) @ z == 0)
    for which in use:
        for (lab, sz, Mlin, c0, s) in block_maps(n, K, which):
            sc = 2.0**n*K
            X = cp.reshape(sc*(Mlin @ z + c0), (sz,sz), order='C')
            cons.append((X+X.T)/2 - lam*np.eye(sz) >> 0)
    prob = cp.Problem(cp.Maximize(lam), cons + [lam <= 1])
    try:
        prob.solve(solver='CLARABEL', verbose=verbose, max_iter=500)
    except Exception:
        try:
            prob.solve(solver='SCS', verbose=verbose, max_iters=200000, eps=1e-9)
        except Exception as e:
            return 'fail', None
    return prob.status, lam.value
