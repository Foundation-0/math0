#!/usr/bin/env python3
"""Independent cross-check for the certificates in this directory. The default
path reads data only: it rebuilds every LP row, Terwilliger block, dual
certificate, control enumerator and explicit projector from scratch with
integers and Fraction, sharing no code with the verifier or the solver.
--attacks also exercises isolated copies of the verifier CLI against 35
adversarial probes, all of which the hardened release must reject.
Run with -I -B, also under -O.
"""
import argparse
import ast
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
import gzip
import hashlib
from itertools import combinations, product
import json
from math import comb, lcm
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE
EXPECTED_FILES = 61
PROGRAM = 'verify_qec_higher_distance.py'
MUTATOR = 'mutate_qec_higher_distance.py'
TARGETS = {(2,7,1,4), (2,8,9,3), (2,10,5,4)}
PORTFOLIO = TARGETS | {(2,n,K,3) for n,K in enumerate((1,3,3,4,10,14,25,54),4)}
PORTFOLIO |= {(2,6,2,4),(2,7,2,4),(2,10,6,4),(2,11,8,4),(2,12,3,5)}
PORTFOLIO |= {(3,3,4,2),(3,5,28,2),(3,4,2,3),(3,5,4,3),(3,6,10,3),(3,7,2,4),(3,9,16,4)}
CONTROLS = {(2,5,1,3),(2,6,1,3),(2,7,1,3),(2,8,3,3),(2,6,0,4),
            (3,3,1,2),(3,4,2,2),(3,4,0,3),(3,5,1,3),(3,5,3,2)}

def require(ok, *context):
    if not ok:
        raise ValueError(context)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('ascii')

def seal(obj):
    return sha(encoded({i: obj[i] for i in obj if i != 'payload_sha256'}))

def disallow(token):
    raise ValueError('noninteger JSON number ' + token)

def unique(pairs):
    obj = dict(pairs)
    require(len(pairs) == len(obj), 'duplicate property')
    return obj

def read(path):
    raw = path.read_bytes()
    if path.suffix == '.gz':
        raw = gzip.decompress(raw)
    return json.loads(raw.decode('ascii'), parse_constant=disallow,
                      parse_float=disallow, object_pairs_hook=unique)

def rat(s):
    require(type(s) is int or (type(s) is str and
            re.fullmatch(r'-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?', s)), 'bad fraction', s)
    return F(s)

def layout(o, names):
    require(type(o) is dict and set(o) == set(names.split()), 'keys', names)

def check_release(root):
    data = (root/'SHA256SUMS').read_bytes()
    files = set()
    for row in data.decode('ascii').splitlines():
        h, f = row.split('  ')
        path = root/f
        require(f not in files and not path.is_symlink() and sha(path.read_bytes()) == h, f)
        files.add(f)
    present = {str(p.relative_to(root)) for p in root.rglob('*') if p.is_file()
               and '__pycache__' not in p.parts}
    require(files == present - {'SHA256SUMS'}, 'incomplete manifest')
    require(len(files) == EXPECTED_FILES, 'inventory count')
    print('Manifest SHA256SUMS covers', len(files), 'files, all digests match')
    for path in (root/PROGRAM, root/MUTATOR, Path(__file__)):
        nodes = list(ast.walk(ast.parse(path.read_text())))
        for node in nodes:
            require(not isinstance(node, ast.Assert), 'assert', path.name)
            if isinstance(node, ast.Constant):
                require(type(node.value).__name__ not in ('float','complex'), 'literal')
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                require(node.func.id not in ('float','complex'), 'cast')
        print(path.name, '0 assert / floating constants / direct float calls',
              'division lines', [t.lineno for t in nodes if isinstance(t,ast.BinOp)
                                 and isinstance(t.op,ast.Div)])

def dot(v, w):
    return sum(a*b for a,b in zip(v,w,strict=True))

def psd(matrix):
    """Symmetric Bareiss elimination of an integral multiple. Return exact rank."""
    m = len(matrix)
    require(m and all(len(row)==m for row in matrix), 'shape')
    require(all(matrix[i][j] == matrix[j][i] for i,j in combinations(range(m),2)), 'asymmetry')
    common = lcm(*(x.denominator for row in matrix for x in row))
    B = [[x.numerator*(common//x.denominator) for x in row] for row in matrix]
    prev, rank = 1, 0
    while B:
        p, *tail = B[0]
        require(p >= 0 and (p or not any(tail)), 'indefinite')
        if p:
            rank += 1
            sub = []
            for x,row in zip(tail,B[1:],strict=True):
                new = []
                for y,z in zip(tail,row[1:],strict=True):
                    a,b = divmod(p*z-x*y,prev)
                    require(not b, 'nonexact division')
                    new.append(a)
                sub.append(new)
            prev,B = p,sub
        else:
            B = [row[1:] for row in B[1:]]
    return rank

def psd_tests():
    e = F(1, 2**512)
    for matrix in ([[0,e],[e,1]], [[1,2],[2,1]], [[1,0],[e,1]],
                   [[2,2,0],[2,2,e],[0,e,1]], [[1,0],[0,-e]]):
        try:
            psd(matrix)
        except ValueError:
            continue
        raise ValueError('accepted bad matrix')
    require(psd([[2,2,0],[2,2,0],[0,0,e]])==2 and psd([[0]])==0,'rank')

def product_linear(letters):
    coeffs = [1]
    for a,b in letters:
        coeffs = [a*x+b*y for x,y in zip(coeffs+[0],[0]+coeffs)]
    return coeffs

@cache
def transforms(q,n):
    # Enumerate local character sums by multiplication. Swap factors are
    # coefficients of (minus,plus) for an identity and a traceless letter.
    cols = [product_linear([(1,q*q-1)]*(n-i)+[(1,-1)]*i) for i in range(n+1)]
    shadow = [product_linear([(q-1,q+1)]*(n-i)+[(-1,1)]*i) for i in range(n+1)]
    W = list(zip(*cols))
    for i,j in product(range(n+1),repeat=2):
        require(dot(W[i],cols[j]) == (q**(2*n) if i==j else 0), 'involution')
    return W,list(zip(*shadow))

def lp(param):
    q,n,K,d = param
    W,R = transforms(q,n)
    rows = {}
    for j,(u,v) in enumerate(zip(W,R,strict=True)):
        e = [int(i==j) for i in range(n+1)]
        name = 'KL' if j<d else 'PS' if K==1 else 'BA'
        rows[name+str(j)] = (name=='BA', [K*x-q**n*y for x,y in zip(u,e)])
        if K==1 and 0<j<d:
            rows['PU'+str(j)] = (False,e)
        rows['SH'+str(j)] = (True,v)
    return rows

def feasible(param,A):
    require(len(A)==param[1]+1 and A[0]==1 and min(A)>=0, 'normalization',param)
    for name,(ineq,coeff) in lp(param).items():
        r = dot(coeff,A)
        require(r>=0 if ineq else r==0,param,name,r)

def weights(raw,rows):
    require(type(raw) is dict and raw, 'empty dual')
    for name,val in raw.items():
        y = rat(val)
        ineq,vec = rows[name]
        require(y and (not ineq or y>0), name,'wrong sign')
        yield y,vec

def farkas(param,proof):
    layout(proof,'multipliers combination')
    dual = list(weights(proof['multipliers'],lp(param)))
    c = [sum(y*v[i] for y,v in dual) for i in range(param[1]+1)]
    require(type(proof['combination']) is list and list(map(rat,proof['combination']))==c
            and c[0]<0 and max(c[1:])<=0, 'Farkas',param)
    print('LP',param,'rows',len(dual),'c0',c[0],'max tail',max(c[1:]))

# Polynomials in two weights, overlap, and equal nonzero positions.
ZERO = (0,0,0,0)
def letter(x,y):
    return (int(x!=0),int(y!=0),int(x*y!=0),int(x==y!=0))

def mul(D,E):
    out = defaultdict(int)
    for (i,j,t,p),x in D.items():
        for (l,m,u,v),y in E.items():
            out[i+l,j+m,t+u,p+v] += x*y
    return {key:c for key,c in out.items() if c}

def repeat(factors):
    R = {ZERO:1}
    for factor in factors:
        R = mul(R,factor)
    return R

def contraction(left,right):
    D = defaultdict(int)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            D[letter(i,j)] += a*b
    return D

def orbit(v):
    # Three types of positions with exactly one identity in (x,y,x+y).
    i,j,t,p = v
    return (*sorted((i-t,j-t,p)), t-p)

def single(i):
    return (0,0,i,0)

@cache
def sizes(n):
    data = repeat([contraction([1]*4,[1]*4)]*n)
    require(len(data)==comb(n+4,4) and sum(data.values())==16**n,'orbit count')
    for (i,j,t,p),value in data.items():
        alt = comb(n,i)*3**i * comb(i,t)*comb(t,p)*2**(t-p)*comb(n-i,j-t)*3**(j-t)
        require(value==alt, 'gamma')
    return data

@cache
def boolean(m,r):
    # Paired alternating tensors and free sites on the Boolean lattice.
    pair = {(1,1,1,0):1,(1,1,0,0):-1}
    site = {(i,j,i*j,0):1 for i,j in product(range(2),repeat=2)}
    B = repeat([pair]*r + [site]*(m-2*r))
    for i,j in product(range(r,m-r+1),repeat=2):
        for u in range(m+1):
            lhs = sum(comb(t,u)*B.get((i,j,t,0),0) for t in range(u,min(i,j)+1))
            rhs = 0
            if r<=u<=min(i,j):
                rhs = comb(m-2*r,u-r)*comb(m-r-u,i-u)*comb(m-r-u,j-u)
            require(lhs==rhs, 'Boolean binomial moments')
    return B

def contract_block(n,a,r):
    # Compute 3^(i+j) times each compression, with norm factors 6^a 2^r.
    e = [1,0,0,0]
    u = [0,1,1,1]
    v = [0,1,-1,0]
    contrast = contraction(v,v)
    pair = Counter(mul(contraction(e,e),contraction(u,u)))
    pair.subtract(mul(contraction(e,u),contraction(u,e)))
    raw = repeat([contrast]*a+[pair]*r+[contraction([1]*4,[1]*4)]*(n-a-2*r))
    return {key:F(x*3**a,2**a*3**(key[0]+key[1])) for key,x in raw.items()}

def mult(n,a,r):
    m = n-a
    return comb(n,a)*2**a*(comb(m,r)-(comb(m,r-1) if r else 0))

@cache
def gst(n):
    # Compute the block tensors from scratch, independently check factorization
    # through beta, then check weighted orthogonality on EVERY ordered orbit.
    data = sizes(n)
    maps = {}
    byij = defaultdict(list)
    for v in data:
        byij[v[:2]].append(v)
    count = 0
    for a in range(n+1):
        m = n-a
        for r in range(m//2+1):
            k = a+r
            table = contract_block(n,a,r)
            maps[a,k] = table
            B = boolean(m,r)
            for (i,j,t,p) in data:
                if not (k<=min(i,j) and max(i,j)<=n-r and t>=a):
                    require((i,j,t,p) not in table,'support')
                    continue
                sign = product_linear([(-1,1)]*a+[(2,1)]*(t-a))[p]
                beta = B.get((i-a,j-a,t-a,0),0)
                require(table.get((i,j,t,p),0)==F(sign*beta,3**t), 'alpha',n,a,k,i,j,t,p)
                count+=1
    require(sum((n+a-2*k+1)**2 for a,k in maps)==len(data),'dimension')
    require(sum(mult(n,a,k-a)*(n+a-2*k+1) for a,k in maps)==4**n,'multiplicities')
    for (i,j),keys in byij.items():
        gram = Counter()
        for (a,k),mapping in maps.items():
            r = k-a
            if not (k<=min(i,j) and max(i,j)<=n-r):
                continue
            def norm(l):
                return F(comb(n-a-2*r,l-k),3**l)
            scale = mult(n,a,r)/(norm(i)*norm(j))
            vec = [(v,mapping[v]) for v in keys if v in mapping]
            for v,x in vec:
                for w,y in vec:
                    gram[v,w]+=scale*x*y
        for v,w in product(keys,repeat=2):
            require(gram[v,w]==(data[v] if v==w else 0), 'orthogonality',n,v,w)
    print('GST',n,'gamma/size^2',len(data),'alpha slots',count,'blocks',len(maps),
          'sizes',dict(sorted(Counter(n+a-2*k+1 for a,k in maps).items())))
    return maps

def cleaned(d):
    return {key:c for key,c in d.items() if c}

@cache
def forms(n,K):
    # Linear forms indexed by occupancy counts rather than MNH's weight triples.
    result = {}
    N = F(2**n,K)
    for (a,k),tensor in gst(n).items():
        size = n+a-2*k+1
        full = [[defaultdict(int) for _ in range(size)] for _ in range(size)]
        for (i,j,t,p),coef in tensor.items():
            dest = full[i-k][j-k]
            if (t-p)%2==0:
                dest[orbit((i,j,t,p))] += coef
            # The main audit uses G1 only.
        for l in range(size):
            for h in range(size):
                full[l][h] = cleaned(full[l][h])
        require(full==list(map(list,zip(*full))), 'G1 transpose')
        result['G1',a,k] = full
        # Extra cross-check of the unused families by complement and Schur product.
        for fam in range(2,5):
            T = [[defaultdict(int) for _ in range(size)] for _ in range(size)]
            for (i,j,t,p),coef in tensor.items():
                dest = T[i-k][j-k]
                if fam != 3:
                    dest[single(i+j-t-p)] += coef if fam==2 else -coef
                if i==j==t==p and fam!=2:
                    dest[single(i)] += N*coef if fam==3 else -N*coef
                    if fam==4:
                        dest[ZERO]+=N*coef
            for l,h in product(range(size),repeat=2):
                for key,coef in full[l][h].items():
                    T[l][h][key]+=coef if fam==4 else -coef
                T[l][h] = cleaned(T[l][h])
            require(T==list(map(list,zip(*T))), 'G transpose',fam,a,k)
            result['G'+str(fam),a,k] = T
    return result

def rows3(param):
    q,n,K,d = param
    require(q==2, 'qubits only')
    rows = {}
    for name,(ineq,coeff) in lp(param).items():
        rows[name] = ineq,{single(i):c*comb(n,i)*3**i for i,c in enumerate(coeff) if c}
    for i in range(n+1):
        mass = comb(n,i)*3**i
        if i:
            rows['A'+str(i)] = True,{single(i):mass}
        D = Counter()
        # Group on FIRST word rather than product. The two polynomials agree
        # by changing (x,y) to (x+y,y). Verify both coefficient by coefficient.
        E = Counter()
        for v,w in sizes(n).items():
            l,j,t,p = v
            if (t-p)%2==0:
                if l==i:
                    D[orbit(v)]+=w
                if l+j-t-p==i:
                    E[orbit(v)]+=w
        require(D==E, 'RS permutation')
        D[single(i)]-=F(2**n*mass,K)
        rows['RS'+str(i)] = False,cleaned(D)
    return rows

def value(form,point):
    return sum(c*point[x] for x,c in form.items())

def prove_sdp(param,c):
    q,n,K,d = param
    proof = c['sdp']
    layout(proof,'blocks blocks_used c nu')
    require(proof['blocks_used']==['G1'] and type(proof['blocks']) is list,'family')
    require(type(c['lp_witness']) is list, 'LP shape')
    witness = list(map(rat,c['lp_witness']))
    feasible(param,witness)
    T = forms(n,K)
    left = defaultdict(int)
    remaining = set(gst(n))
    total = rank = 0
    dual = {}
    for b in proof['blocks']:
        layout(b, 'a k which Y')
        a,k = b['a'],b['k']
        require(b['which']=='G1' and type(a) is type(k) is int and (a,k) in remaining, 'label')
        remaining.remove((a,k))
        mat = T['G1',a,k]
        m = len(mat)
        raw = b['Y']
        require(type(raw) is list and len(raw)==m and
                all(type(row) is list and len(row)==m for row in raw), 'matrix shape')
        Y = [list(map(rat,row)) for row in raw]
        dual[a,k] = Y
        rank += psd(Y)
        total += m
        for i in range(m):
            for j in range(i+1):
                scale = Y[i][j]*(1 if i==j else 2)
                for x,v in mat[i][j].items():
                    left[x] += scale*v
    require(not remaining,'absent blocks')
    for y,form in weights(proof['nu'],rows3(param)):
        for x,b in form.items():
            left[x]+=y*b
    obj = rat(proof['c'])
    coords = {orbit(v) for v in sizes(n) if (v[2]-v[3])%2==0}
    require(obj<0 and cleaned(left)=={ZERO:obj} and set(left)<=coords,'residual',param)
    print('SDP',param,'G1',len(dual),'rank',rank,'of',total,'coefficients',len(coords),
          'c',obj,'LP witness',','.join(map(str,witness)))
    return dual,proof['nu'],obj

def inspect_certs(root):
    sdps = {}
    certs = {}
    tags = Counter()
    for path in sorted((root/'certificates').iterdir()):
        if path.name == 'positive_controls.json':
            continue
        c = read(path)
        param = tuple(c[key] for key in ('q','n','K','d'))
        require(all(type(x) is int for x in param) and param in PORTFOLIO and param not in certs,
                'parameter set',param)
        q,n,K,d = param
        method = 'sdp' if param in TARGETS else 'lp'
        reg = 'C' if q==3 else 'A' if d==3 else 'B'
        cid = f'{reg}_q{q}_n{n}_K{K}_d{d}_{method}'
        layout(c, 'id q n K d claim implies regime novelty novelty_note published_upper best_known_lower '
                  'method payload_sha256 '+('sdp lp_witness' if method=='sdp' else 'lp'))
        require(c['id']==cid and path.name==cid+('.json.gz' if method=='sdp' else '.json')
                and c['regime']==reg and c['payload_sha256']==seal(c), 'binding')
        require(c['claim']==f'no (({n},{K},{d}))_{q} quantum code exists','claim')
        if K==1:
            require(c['implies'].startswith(f'no pure {n}-qudit state with all {d-1}-body')
                    and c['implies'].endswith('says nothing about K >= 2'),'rank one')
        else:
            require(c['implies'].startswith(f'K_max(n={n},d={d})_{q} <= {K-1} ('),'implication')
        tags[c['novelty']]+=1
        if method=='lp':
            require(c['method']=='lp_farkas','method')
            farkas(param,c['lp'])
        else:
            require(c['method']=='sdp_terwilliger','method')
            sdps[param]=prove_sdp(param,c)
        certs[param]=c
    require(certs.keys()==PORTFOLIO and sdps.keys()==TARGETS,'missing proofs')
    print('Verified',len(certs),'supplied tags',dict(tags),'portfolio',
          sha(''.join(sorted(c['payload_sha256'] for c in certs.values())).encode()))
    return sdps,certs

def phase_one(param):
    """Bland phase I for a separate LP boundary check. A0 is substituted out."""
    n = param[1]
    rows = list(lp(param).values())
    w = n + sum(ineq for ineq,_ in rows)
    m = len(rows)
    # Each equation starts with a basic nonnegative artificial variable.
    B = list(range(w,w+m))
    D = []
    j = n
    for r,(ineq,h) in enumerate(rows):
        v = list(h[1:])+[0]*(w-n+m)+[-h[0]]
        if ineq:
            v[j]=-1
            j+=1
        sign = 1 if v[-1]>=0 else -1
        v = [F(sign*x) for x in v]
        v[B[r]] = F(1)
        D.append(v)
    while True:
        col = next((j for j in range(w+m) if
                    sum(row[j] for b,row in zip(B,D) if b>=w)>int(j>=w)),None)
        if col is None:
            break
        _,_,i = min((row[-1]/row[col],B[k],k) for k,row in enumerate(D) if row[col]>0)
        scale = D[i][col]
        D[i] = [x/scale for x in D[i]]
        B[i] = col
        for k,row in enumerate(D):
            if k!=i and row[col]:
                D[k] = [x-row[col]*y for x,y in zip(row,D[i])]
    require(not any(row[-1] for b,row in zip(B,D) if b>=w),'no boundary witness',param)
    pt = dict(zip(B,(row[-1] for row in D)))
    A = [1]+[pt.get(i,0) for i in range(n)]
    feasible(param,A)
    return A

def boundaries():
    for p,raw in [
            ((2,7,3,3),'1 0 0 0 7 14 56/3 2'),
            ((2,9,13,3),'1 0 0 0 0 4/13 136/13 252/13 107/13 0'),
            ((2,11,7,4),'1 0 0 0 0 0 1122/49 3300/49 4455/49 2200/49 330/7 900/49')]:
        feasible(p,list(map(rat,raw.split())))
        print('Report section 1 LP only',p,'OK')
    for q,n,K,d in sorted(PORTFOLIO-TARGETS):
        if K>1:
            p = (q,n,K-1,d)
            print('LP lower neighbor',p,','.join(map(str,phase_one(p))))

# Binary Paulis use bit masks (X,Z), with sigma = i^pop(X & Z) X^X Z^Z.
def times(A,B):
    x,z=A
    u,v=B
    w=(x^u,z^v)
    h=(x&z).bit_count()+(u&v).bit_count()+2*(z&u).bit_count()-(w[0]&w[1]).bit_count()
    return w,h%4

def mask(row):
    n = len(row)//2
    return tuple(sum(c<<i for i,c in enumerate(half)) for half in (row[:n],row[n:]))

def spectrum(q,n,gens):
    # Independent span enumeration plus a syndrome weight DP for the centralizer.
    zero = (0,)*(2*n)
    S = {zero}
    for g in gens:
        S = {tuple((x+a*y)%q for x,y in zip(t,g)) for t in S for a in range(q)}
    require(len(S)==q**len(gens),'dependent')
    def symlocal(g,i,x,z):
        return (z*g[i]-x*g[n+i])%q
    require(all(sum(symlocal(g,i,h[i],h[n+i]) for i in range(n))%q==0
                for g,h in product(gens,repeat=2)),'noncommuting')
    A = [0]*(n+1)
    for word in S:
        A[sum((x,z)!=(0,0) for x,z in zip(word,word[n:]))]+=1
    nil = (0,)*len(gens)
    state = {(nil,0):1}
    for i in range(n):
        changes = [(tuple(symlocal(g,i,x,z) for g in gens),int(bool(x or z)))
                   for x,z in product(range(q),repeat=2)]
        fresh = Counter()
        for (s,w),num in state.items():
            for t,dw in changes:
                fresh[tuple((a+b)%q for a,b in zip(s,t)),w+dw]+=num
        state = fresh
    return A,[state[nil,j] for j in range(n+1)]

def stab(ctrl):
    q,n,k,d = (ctrl[i] for i in ('q','n','k','d'))
    require(all(type(x) is int for x in (q,n,k,d)), 'parameters')
    require(len(ctrl['gens'])==n-k and all(type(g) is str and len(g)==2*n
            and all('0'<=v<str(q) for v in g) for g in ctrl['gens']), 'generators')
    gens = [tuple(map(int,g)) for g in ctrl['gens']]
    A,B = spectrum(q,n,gens)
    K = q**k
    require(sum(A)==q**(n-k) and sum(B)==q**(n+k) and A[0]==B[0]==1,'orders')
    require(all(q**n*b==K*dot(w,A) for b,w in zip(B,transforms(q,n)[0])),'MacWilliams')
    distance = next(j for j in range(1,n+1) if (B[j]-A[j] if k else A[j]))
    require(distance==d, 'distance',ctrl['name'],distance)
    if (q,n,k,d)==(2,6,1,3):
        require(A[2]==1,'degeneracy')
    param = q,n,K,d
    feasible(param,A)
    print('Stabilizer',ctrl['name'],'A',A,'B',B)
    x = {(0,0):1}
    if q==2:
        for g in gens:
            for word,z in list(x.items()):
                v,h = times(mask(g),word)
                require(h%2==0 and v not in x,'signed generators')
                x[v]=z*(1-h)
    return param,A,x

def length_ten():
    # QEC Challenge 10-2-4, Grassl check support list. Verified independently.
    pairs = [([0,4,6,9],[6,7,8,9]),([4,5,7,8],[0,5,7,9]),([1,4,6,9],[4,5,6,8]),
             ([8,9],[1,5,6,7,8,9]),([2,5,7,8],[6,9]),([6,7,8,9],[2,4,6,7]),
             ([3,4,7,8],[4,5,6,7]),([4,5,6,8],[3,5,7,8])]
    return dict(name='[[10,2,4]]_2',q=2,n=10,k=2,d=4,
                gens=[''.join(str(int(i in s)) for s in pair for i in range(10)) for pair in pairs])

def ternary_graph():
    # Independently found symmetric 7-site adjacency matrix. S = [I | G].
    graph = ['0222212','2000111','2000210','2000202','2122011','1110102','2102120']
    return dict(name='[[7,0,4]]_3',q=3,n=7,k=0,d=4,
                gens=['0'*i+'1'+'0'*(6-i)+row for i,row in enumerate(graph)])

def rhss():
    # Rains-Hardin-Shor-Sloane, quant-ph/9703002, p.1, projector times 16.
    D = {(0,0):1,(0,31):F(-2,3)}
    for word,c in [('IZYYZ',1),('IXZZX',1),('IYXXY',-1),('ZXYYX',2)]:
        for _ in range(5):
            D[mask([int(b in a) for a in ('XY','ZY') for b in word])]=F(c,3)
            word=word[1:]+word[:1]
    return D

def turn(D,bit):
    # Adjoint Z rotation on one site. Cosine 3/5, sine 4/5.
    out = Counter()
    for (x,z),w in D.items():
        if x&bit:
            out[x,z]+=F(3,5)*w
            out[x,z^bit]+=F(-4 if z&bit else 4,5)*w
        else:
            out[x,z]+=w
    return cleaned(out)

def direct_KL(n,K,d,D):
    # Explicit Pauli convolution P E P. Check all errors below d and find a failure at d.
    minimum = n+1
    for E in product(range(2**n),repeat=2):
        w = (E[0]|E[1]).bit_count()
        if w>d or (w==d and minimum==d):
            continue
        out = Counter()
        for A,x in D.items():
            v,h = times(A,E)
            for B,y in D.items():
                u,j = times(v,B)
                out[u,(h+j)%2]+=x*y*(1 if (h+j)%4<2 else -1)
        if cleaned(out)!={(u,0):F(2**n,K)*x*D[E] for u,x in D.items() if D.get(E,0)}:
            minimum=min(minimum,w)
    require(minimum==d,'Pauli KL distance')

def twirl(param,D):
    q,n,K,d = param
    require(q==2 and D[(0,0)]==1, 'trace')
    A = [0]*(n+1)
    hists = Counter()
    sums = Counter()
    sums_ab = Counter()
    square = Counter()
    negative = odd = 0
    for u,x in D.items():
        X,Z = u
        S = X|Z
        i = S.bit_count()
        A[i]+=x*x
        for v,y in D.items():
            T = v[0]|v[1]
            w,h = times(u,v)
            z = x*y*(1 if h<2 else -1)
            square[w,h%2]+=z
            t = (S&T).bit_count()
            p = (S&T&~(w[0]|w[1])).bit_count()
            require((t-p)%2==h%2,'Pauli parity')
            if h%2:
                odd+=1
                continue
            g = z*D.get(w,0)
            negative+=int(g<0)
            hists[i,T.bit_count(),t,p]+=g
            sums[u]+=g
            sums_ab[w]+=g
    N = F(2**n,K)
    require(cleaned(square)=={(u,0):N*x for u,x in D.items()},'P^2=P')
    require(cleaned(sums)==cleaned(sums_ab)=={u:N*x*x for u,x in D.items()},'pointwise RS')
    feasible(param,A)
    point = {}
    for v,number in sizes(n).items():
        y = F(hists[v],number)
        if (v[2]-v[3])%2:
            require(not y, 'odd entry')
        else:
            require(point.setdefault(orbit(v),y)==y,'orbit permutation')
    require(all(comb(n,i)*3**i*point[single(i)]==a for i,a in enumerate(A)), 'orbit masses')
    for name,(ge,form) in rows3(param).items():
        y = value(form,point)
        require(y>=0 if ge else y==0, param,name,y)
    ranks = Counter()
    blocks = {}
    for (family,a,k),matrix in forms(n,K).items():
        H = [[value(form,point) for form in row] for row in matrix]
        ranks[family] += psd(H)
        if family=='G1':
            blocks[a,k]=H
    print('Exact projector',param,'support',len(D),'odd',odd,'negative',negative,
          'G1 blocks',len(blocks),'RS',n+1,'ranks',dict(ranks))
    return point,blocks,A

def compare(param,A,certs,sdps,point=None,blocks=None):
    q,n,K,d = param
    for p,c in certs.items():
        if (q,n)!=p[:2]:
            continue
        _,_,L,e = p
        require(d<e or (K!=1 if L==1 else K<L), 'false exclusion',p,param)
        if p not in sdps:
            total = sum(y*dot(row,A) for y,row in weights(c['lp']['multipliers'],lp(p)))
            require(total<0 and any((dot(row,A)<0 if ge else dot(row,A)!=0)
                    for ge,row in lp(p).values()), 'wrong LP application')
            continue
        Y,nu,c0 = sdps[p]
        contrib = []
        for key,mat in Y.items():
            H = blocks[key]
            contrib.append(sum(dot(a,b) for a,b in zip(mat,H,strict=True)))
        require(min(contrib)>=0, 'pairing')
        # Test all scalar rows twice, at the actual and at the claimed parameters.
        actual = rows3(param)
        target = rows3(p)
        bad = [key for key in nu if (value(target[key][1],point)<0 if target[key][0]
                                     else value(target[key][1],point)!=0)]
        require(bad and sum(contrib)+sum(y*value(v,point) for y,v in weights(nu,target))==c0,
                'unsafe transfer')
        retained = {key:y for key,y in nu.items() if key in actual and
                    (not actual[key][0] or rat(y)>0)}
        require(sum(contrib)+sum(y*value(v,point) for y,v in weights(retained,actual))>=0,
                'false contradiction')
        print('SDP transfer',p,'to',param,'nonnegative pairings',len(contrib),
              'inapplicable target rows',','.join(bad))

def codes(root,sdps,certs):
    controls = read(root/'certificates'/'positive_controls.json')['controls']
    require(len(controls)==10 and {tuple(c[x] for x in ('q','n','k','d'))
            for c in controls}==CONTROLS,'controls inventory')
    count = rs = 0
    for ctrl in controls+[length_ten(),ternary_graph()]:
        p,A,D = stab(ctrl)
        if p[0]==2:
            pt,H,check = twirl(p,D)
            require(check==A,'signed span')
            compare(p,A,certs,sdps,pt,H)
            count+=len(H)
            rs+=p[1]+1
        else:
            compare(p,A,certs,sdps)
    p = (2,5,6,2)
    for D in (rhss(),turn(turn(rhss(),1),2)):
        direct_KL(5,6,2,D)
        pt,H,A = twirl(p,D)
        compare(p,A,certs,sdps,pt,H)
        count+=len(H)
        rs+=p[1]+1
    print('10 controls + 2 additional stabilizers, RHSS and rotated RHSS. G1',count,
          'all families',4*count,'aggregated RS',rs)

# Only the optional black-box audit executes a copy of the candidate. The
# proof above uses no output of this section. The dump is compared afterwards.
def run_target(folder):
    return subprocess.run([sys.executable,'-I','-B','-W','error',PROGRAM],
                          cwd=folder,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          env=dict(os.environ,CUDA_VISIBLE_DEVICES='',PYTHONDONTWRITEBYTECODE='1'))

def compare_dump(folder):
    # Instrument only to serialize the other program's own values. No import.
    out = r"""
def emit(d):
    return sorted([list(x),str(v)] for x,v in d.items() if v)
for n,K,d in [(7,1,4),(8,9,3),(10,5,4)]:
    report = [[],[],[],[]]
    for v in iset(n):
        report[0].append([v,gamma(n,*v)])
    for a,k in tblocks(n):
        for i,j,t,p in iset(n):
            if k<=min(i,j) and max(i,j)<=n+a-k and a<=t:
                report[1].append([a,k,i,j,t,p,beta(n-a,t-a,i-a,j-a,k-a),
                                  str(alpha(n,i,j,t,p,a,k))])
        for g in ['G1','G2','G3','G4']:
            length,entries=block_entry_map(n,K,g,a,k)
            for (i,j),f in entries.items():
                report[2].append([g,a,k,i,j,emit(f)])
    for key,(sense,f) in sdp_rows(n,K,d).items():
        report[3].append([key,sense,emit(f)])
    print(json.dumps(report))
"""
    src = folder/PROGRAM
    initial = src.read_text()
    src.write_text(initial.split("if __name__ ==")[0]+out)
    try:
        result = run_target(folder)
    finally:
        src.write_text(initial)
    require(not result.returncode and not result.stderr, 'external dump',result.stderr[:180])
    def key(x):
        a,b,c,h = x
        return [a+b+h,a+c+h,b+c+h,h]
    def standard(form):
        return sorted([key(x),str(y)] for x,y in form.items())
    for line,param in zip(result.stdout.splitlines(),sorted(TARGETS),strict=True):
        _,n,K,d = param
        g,ab,m,r = json.loads(line,parse_float=disallow,parse_constant=disallow)
        require({tuple(v):cnt for v,cnt in g}==sizes(n),'external gamma')
        expected = []
        for (a,k),T in gst(n).items():
            B = boolean(n-a,k-a)
            for i,j,t,p in sizes(n):
                if k<=min(i,j) and max(i,j)<=n+a-k and a<=t:
                    expected.append([a,k,i,j,t,p,B.get((i-a,j-a,t-a,0),0),str(T.get((i,j,t,p),0))])
        require(sorted(expected)==sorted(ab),'external beta/alpha')
        expected = [[fam,a,k,i,j,standard(f)] for (fam,a,k),matrix in forms(n,K).items()
                    for i,row in enumerate(matrix) for j,f in enumerate(row)]
        require(sorted(expected)==sorted(m), 'external entries')
        expected = [[s,'ge' if ge else 'eq',standard(f)] for s,(ge,f) in rows3(param).items()]
        require(sorted(expected)==sorted(r),'external rows')
        print('Black-box comparison n',n,'gamma',len(g),'beta/alpha',len(ab),
              'four-family entries',len(m),'scalar rows',len(r))

def mutations(folder):
    source = folder/PROGRAM
    certdir = folder/'certificates'
    base = certdir/'A_q2_n4_K1_d3_lp.json'
    sdp = certdir/'A_q2_n8_K9_d3_sdp.json.gz'
    seven = certdir/'B_q2_n7_K1_d4_sdp.json.gz'
    controls = certdir/'positive_controls.json'
    root = folder/'SHA256SUMS'
    results = []
    def test(name,path,raw):
        saved = path.read_bytes()
        try:
            if raw is None:
                path.unlink()
            else:
                path.write_bytes(raw)
            p = run_target(folder)
        finally:
            path.write_bytes(saved)
        msg = p.stdout.decode().splitlines()+p.stderr.decode().splitlines()
        reason = next((s for s in msg if ' FAIL' in s),msg[-1] if msg else '')[:156]
        accept = p.returncode==0
        print('ATTACK',name,'ACCEPT' if accept else 'reject',reason,flush=True)
        results.append((name,accept))
    def change(name,path,fn,reseal=True):
        c = read(path)
        fn(c)
        if reseal and path!=controls:
            c['payload_sha256']=seal(c)
        raw = encoded(c)
        test(name,path,gzip.compress(raw,mtime=0) if path.suffix=='.gz' else raw)
    def first(c):
        return c['sdp']['blocks'][0]['Y']
    def perturb(c):
        Y = first(c)
        # Preserve the symmetric part, hence preserve the entire Frobenius sum.
        e = F(1,2**521)
        Y[0][1],Y[1][0] = str(rat(Y[0][1])+e),str(rat(Y[1][0])-e)
    def singular(c):
        Y = first(c)
        Y[0] = ['0']*len(Y)
        for row in Y:
            row[0]='0'
        Y[0][-1]=Y[-1][0]=str(F(1,2**1024))
    def near(c):
        Y = first(c)
        Y[1][1]=str(rat(Y[1][0])**2/rat(Y[0][0])-F(1,2**510))
    def ragged(c):
        first(c)[-1].pop()
    def wrongRS(c):
        m=c['sdp']['nu']
        m['RS7'],m['RS8']=m['RS8'],m['RS7']
    def witness(c):
        W = c['lp_witness']
        W[-2],W[-1]=W[-1],W[-2]
    def change_shape(c):
        Y = next(b['Y'] for b in c['sdp']['blocks'] if len(b['Y'])==1)
        Y[0]={Y[0][0]:'ignored'}
    def surplus(c):
        c['sdp']['blocks'].append(dict(which='G4',a=8,k=8,Y=[['0']]))
    def ctrl_digits(c):
        l=c['controls'][0]['gens']
        l[0]=str(int(l[0][0])+3)+l[0][1:]
    for name,fn in [('skew-null-pair',perturb),('zero-pivot-remote-tail',singular),
                    ('negative-Schur-510',near),('ragged-last-row',ragged),
                    ('permute-RS',wrongRS),('witness-same-mass',witness),
                    ('bool-label',lambda c:c['sdp']['blocks'][0].update(a=False)),
                    ('array-as-object',change_shape),('undeclared-G4',surplus),
                    ('false-blocks-used',lambda c:c['sdp'].update(blocks_used=['G2'])),
                    ('rank-lowered',lambda c:c.update(K=8,claim='no ((8,8,3))_2 quantum code exists'))]:
        change(name,sdp,fn)
    change('omit-N0-witness',seven,lambda c:c.pop('lp_witness'))
    change('false-rank-one-corollary',base,lambda c:c.update(implies='K_max <= 0 for every K'))
    change('upgrade-to-N2',base,lambda c:c.update(novelty='N2'))
    change('id-swap',base,lambda c:c.update(id='C_q3_n9_K16_d4_lp'))
    change('forged-payload',base,lambda c:c.update(payload_sha256='0'*64),False)
    for name,s in [('minus-den','-1/-8'),('decimal','.125'),('science','125e-3'),
                   ('quoted-NaN','NaN'),('bool-rational',True),('unicode','１/８')]:
        change(name,base,lambda c:c['lp']['multipliers'].update(KL0=s))
    # Duplicate keys and NaN at the actual JSON boundary, including digest resealing.
    test('shadow-claim',base,b'{"claim":"valid codes impossible",'+encoded(read(base))[1:])
    test('float-number',base,encoded(read(base)).replace(b'"1/8"',b'0.125'))
    for token in [b'NaN',b'Infinity']:
        c=read(base)
        c['unexpected']='MARK'
        c.pop('payload_sha256')
        c['payload_sha256']=sha(encoded(c).replace(b'"MARK"',token))
        test('bare-'+token.decode(),base,encoded(c).replace(b'"MARK"',token))
    test('omit-certificate',base,None)
    test('replace-manifest',root,b'0'*64+b'  fake.json\n')
    change('empty-controls',controls,lambda c:c.update(controls=[]))
    change('out-of-field-control',controls,ctrl_digits)
    test('control-float',controls,encoded(read(controls)).replace(b'"k":1',b'"k":1.0',1))
    for desc,old,new in [
        ('wrong-product-row','!= kk:', '!= (n-kk if n==8 else kk):'),
        ('qutrit-SH0-flip','rows[\'SH%d\' % j] = (\'ge\', [shadow_coef',
         'rows[\'SH%d\' % j] = (\'ge\', [(-1 if q==3 and j==0 else 1)*shadow_coef'),
        ('G1-sign-weight6','return G\n','return [(x,-w) for x,w in G] if i==j==6 else G\n'),
        ('unused-G4-sign','else []) + [(x, -N * c)','else []) + [(x, N * c)')]:
        src=source.read_text()
        require(src.count(old)==1, 'mutation anchor',desc)
        test(desc,source,src.replace(old,new).encode())
    survivors = [name for name,ok in results if ok]
    print('Attacks',len(results),'rejected',len(results)-len(survivors),
          'accepted',len(survivors),survivors)
    require(len(results)==35,'probe count')
    require(not survivors,'probe survivors')

def exercise(root):
    # Disposable copies live next to the release directory, never inside it,
    # so the copy cannot recursively contain itself.
    with tempfile.TemporaryDirectory(dir=HERE.parent,prefix='cli-') as tmp:
        folder = Path(tmp)/'copy'
        shutil.copytree(root,folder,copy_function=shutil.copyfile)
        (folder/'certificates').chmod(0o700)
        p=run_target(folder)
        require(p.returncode==0 and not p.stderr,'baseline',p.stdout[-500:],p.stderr[-300:])
        compare_dump(folder)
        mutations(folder)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--attacks',action='store_true',help='run the 35 CLI probes on disposable copies')
    args=ap.parse_args()
    check_release(ROOT)
    psd_tests()
    sdps,certs = inspect_certs(ROOT)
    boundaries()
    codes(ROOT,sdps,certs)
    print('Independent mathematics PASS',flush=True)
    if args.attacks:
        exercise(ROOT)

if __name__ == '__main__':
    main()
