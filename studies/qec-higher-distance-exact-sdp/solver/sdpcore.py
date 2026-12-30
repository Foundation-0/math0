import numpy as np, cvxpy as cp
from math import comb
from terw import Iset, gamma, block_matrix_coeffs
from lpcore import constraints

def canon(n, v):
    i,j,t,p = v; m3 = t-p; k = i+j-t-p
    a,b,c = sorted((i,j,k))
    return (a,b,c,m3)

def build(n, K, d, blocks_use=('G1','G2'), shadow=True, extra_lp=(), objective=None):
    Is = Iset(n); BMc = block_matrix_coeffs(n)
    classes = {}
    for v in Is:
        if (v[2]-v[3]) % 2: continue
        classes.setdefault(canon(n, v), []).append(v)
    keys = sorted(classes); kid = {c:r for r,c in enumerate(keys)}
    z = cp.Variable(len(keys))
    def yv(v):
        if (v[2]-v[3]) % 2: return 0
        return z[kid[canon(n, v)]]
    cons = [z[kid[canon(n,(0,0,0,0))]] == 1]
    A = [3**i*comb(n,i)*yv((i,0,0,0)) for i in range(n+1)]
    # LP constraints (scaled integer rows)
    for kind, name, c in constraints(n, K, d, 2, extra=extra_lp):
        if name.startswith('SH') and not shadow: continue
        expr = sum(c[i]*A[i] for i in range(n+1))
        s = max(abs(x) for x in c) or 1
        cons.append(expr/s == 0 if kind == 'eq' else expr/s >= 0)
    # row sums
    for k in range(n+1):
        expr = sum(gamma(n,*v)*yv(v) for v in Is if v[0]+v[1]-v[2]-v[3] == k)
        sc = float(3**k*comb(n,k))*2**n/K
        cons.append(expr/sc == A[k]*(2**n/K)/sc)
    def coef(v, which):
        i,j,t,p = v; k = i+j-t-p
        G = yv(v); B = yv((k,0,0,0)); diag = (i==j==t==p)
        D = yv((i,0,0,0)) if diag else 0; Id = 1 if diag else 0
        if which == 'G1': return G
        if which == 'G2': return B - G
        if which == 'G3': return (2**n/K)*D - G
        if which == 'G4': return (2**n/K)*(Id - D) - B + G
    mats = []
    for which in blocks_use:
        for (a,k),(sz,ent) in BMc.items():
            rows = []
            for r in range(sz):
                row = []
                for c in range(sz):
                    lst = ent[(r,c)]
                    row.append(sum(float(cf)*coef(v, which) for v,cf in lst) if lst else 0)
                rows.append(row)
            M = cp.bmat([[e if not isinstance(e,(int,float)) else cp.Constant(e) for e in row] for row in rows]) if sz>1 else cp.reshape(rows[0][0], (1,1))
            S = cp.Variable((sz,sz), symmetric=True)
            cons += [S == M, S >> 0]
            mats.append(((which,a,k),S))
    return z, cons, keys, kid, A, mats

def sdp_feasible(n, K, d, blocks_use=('G1','G2'), shadow=True, extra_lp=(), verbose=False):
    z, cons, keys, kid, A, mats = build(n, K, d, blocks_use, shadow, extra_lp)
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver='CLARABEL', verbose=verbose)
    except Exception as e:
        return 'error:'+str(e)[:80]
    return prob.status
