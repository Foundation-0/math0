"""A sparse cyclic hypergraph product. Reconstruct every binary row in product order."""
import argparse
from fractions import Fraction
import json
import runpy
from pathlib import Path

common = runpy.run_path(str(Path(__file__).with_name('replay.py')))
require, ROOT, rank, bits = [common[k] for k in ('require','ROOT','echelon','bitword')]


def generate(entry, write):
    w,p,a,sign,seed,d = (entry[s] for s in ('w','p','shifts','sign','seed','d'))
    L = len(a)
    m = p*L
    n = 2*m*m
    require(sign in (-1,1) and 0 < seed < 2**p and w in (6,8), 'parameters')
    H = []
    T = [[] for _ in range(m)]
    for ell, s in enumerate(a):
        for j in range(p):
            h = [ell*p+(j+v)%p for v in ([-s,s] if w==6 else [-s,0,s])]
            h.append(((ell+1)%L)*p+j)
            for q in h:
                T[q].append(len(H))
            H.append(h)
    r = m-len(rank(map(bits,H)))
    require(r == m-len(rank(map(bits,T))) == p-int(w==6), 'classical rank')
    require(all(len(set(row)) == len(row) == w//2 for row in H+T), 'regularity')
    k = 2*r*r
    # Forward starts with x_0, reverse with y_{L-1}.
    pos = {j for j in range(p) if seed>>j & 1}
    word = []
    for l in (range(L) if sign==1 else reversed(range(L))):
        word.extend(l*p+j for j in pos)
        new = set(pos) if w==8 else set()
        for j in pos:
            new ^= {(j+a[l])%p,(j-a[l])%p}
        pos = new
    require(bits(pos) == seed and len(word) == d, 'trajectory')
    require(common['orthogonal'](bits(word),map(bits,H if sign==1 else T)), 'classical kernel')

    # Block coordinates (sector, layer i, layer j, residue sum), offset = first residue.
    def idx(u,i,j):
        return u*m*m + ((i//p*L+j//p)*p+(i+j)%p)*p + i%p

    def swap(q):
        u,v = divmod(q,m*m)
        v,t = divmod(v,p)
        v,s = divmod(v,p)
        l,b = divmod(v,L)
        return u*m*m + ((b*L+l)*p+s)*p+(s-t)%p

    # Translation representatives and every difference class of every row pair.
    prototype = []
    for l in range(L):
        for b in range(L):
            for s in range(p):
                i,j = l*p,b*p+s
                prototype.append([idx(0,h,j) for h in H[i]]+[idx(1,i,t) for t in T[j]])
    zcols = {}
    for i,row in enumerate(prototype):
        require(len(set(q//p for q in row)) == w, 'non-monomial block')
        for q in row:
            z = swap(q)
            zcols.setdefault(z//p,[]).append((i,z%p))
    require(len(zcols) == n//p and all(len(v) == w//2 for v in zcols.values()), 'column weights')
    pairs = 0
    for row in prototype:
        odd = set()
        for q in row:
            for i,s in zcols[q//p]:
                odd ^= {(i,(s-q)%p)}
                pairs += 1
        require(not odd, 'CSS overlap')

    j = min(word)
    z = sorted(idx(0,i,j) if sign==1 else idx(1,j,i) for i in word)
    x = sorted(map(swap,z))
    require(len(set(z)&set(x)) == 1, 'logical intersection')
    mask = set(z)
    X, Z = [], []
    for row in prototype:
        for shift in range(p):
            supp = sorted(q//p*p+(q+shift)%p for q in row)
            dual = sorted(map(swap,supp))
            require(len(mask.intersection(supp))%2 == 0, 'detected logical')
            X.append(supp)
            Z.append(dual)
    require(len(X) == len(Z) == m*m and len(x) == len(z) == d, 'sizes')
    how = f'Square hypergraph product, cyclic layers with period {p}, offsets {a}. See product construction.'
    obj = common['code'](n,k,w,X,Z,dict(X=x,Z=z),how,'cyclic-layer-product','https://arxiv.org/abs/0903.0566')
    common['compare_file'](obj,write)
    return dict(w=w,p=p,rows=m*m//p,columns=n//p,n=n,k=k,rankX=m*m-r*r,rankZ=m*m-r*r,
                rowWeight=w,columnWeight=w//2,paired_terms=pairs//2,dX=d,dZ=d,
                score=str(Fraction(k*d*d,n)),anchor=j,word=sorted(word),Z=z,X=x)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    args = ap.parse_args()
    specs = json.loads((ROOT/'data/products.json').read_text())
    lines = (ROOT/'results/layers.txt').read_text().splitlines()
    require(len(specs) == len(lines), 'incomplete enumeration')
    for row, line in zip(specs, lines):
        p = row['p']
        require(list(map(int,line.split())) == [row['w'],p,len(row['shifts']),((1<<(p-1))-1)//p,
                                                row['sign'],row['seed'],row['d']], 'distance transcript')
        print(json.dumps(generate(row,args.write),separators=(',',':')),flush=True)


if __name__ == '__main__':
    main()
