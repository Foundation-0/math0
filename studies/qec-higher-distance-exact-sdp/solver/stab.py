"""Stabilizer code utilities (symplectic F2 representation). Pauli label per site: 0=I,1=X,2=Y,3=Z  <-> (x,z): X=(1,0),Y=(1,1),Z=(0,1)."""
import numpy as np, itertools
def lab2xz(l):
    x=np.array([1 if c in (1,2) else 0 for c in l],dtype=np.uint8); z=np.array([1 if c in (2,3) else 0 for c in l],dtype=np.uint8); return np.concatenate([x,z])
def xz2lab(v,n):
    return tuple({(0,0):0,(1,0):1,(1,1):2,(0,1):3}[(int(v[i]),int(v[n+i]))] for i in range(n))
def symp(u,v,n): return int((u[:n]@v[n:] + u[n:]@v[:n])%2)
def rank2(M):
    M=M.copy()%2; r=0; rows,cols=M.shape
    for c in range(cols):
        piv=[i for i in range(r,rows) if M[i,c]]
        if not piv: continue
        M[[r,piv[0]]]=M[[piv[0],r]]
        for i in range(rows):
            if i!=r and M[i,c]: M[i]^=M[r]
        r+=1
        if r==rows: break
    return r
def random_stabilizer(n,m,rng):
    gens=[]
    while len(gens)<m:
        v=rng.integers(0,2,2*n,dtype=np.uint8)
        if not v.any(): continue
        if any(symp(v,g,n) for g in gens): continue
        if rank2(np.array(gens+[v]))<len(gens)+1: continue
        gens.append(v)
    return np.array(gens)
def low_weight_paulis(n,w):
    for wt in range(1,w+1):
        for supp in itertools.combinations(range(n),wt):
            for letters in itertools.product((1,2,3),repeat=wt):
                l=[0]*n
                for s,c in zip(supp,letters): l[s]=c
                yield tuple(l)
def distance(gens,n,maxd=None):
    m=len(gens); r0=rank2(gens)
    maxd=maxd or n
    for wt in range(1,maxd+1):
        for l in low_weight_paulis(n,wt) if False else _paulis_of_weight(n,wt):
            v=lab2xz(l)
            if any(symp(v,g,n) for g in gens): continue
            if rank2(np.vstack([gens,v]))==r0: continue   # in S (degenerate)
            return wt
    return maxd+1
def _paulis_of_weight(n,wt):
    for supp in itertools.combinations(range(n),wt):
        for letters in itertools.product((1,2,3),repeat=wt):
            l=[0]*n
            for s,c in zip(supp,letters): l[s]=c
            yield tuple(l)
def group_elements(gens,n):
    """all 2^m elements as (label, sign) with sign of the actual group element relative to Hermitian label (phases tracked)."""
    from paulis import mult
    m=len(gens); labs=[xz2lab(g,n) for g in gens]
    els=[]
    for bits in itertools.product((0,1),repeat=m):
        lab=tuple([0]*n); ph=1
        for b,g in zip(bits,labs):
            if b: lab,w=mult(lab,g); ph*=w
        els.append((lab,ph))
    return els
