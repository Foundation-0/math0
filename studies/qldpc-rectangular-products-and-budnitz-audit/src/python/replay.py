"""Rebuild cyclic checks, validate binary proofs and drive the exhaustive search."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import argparse
import json
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


SPECS = [
    (6,55,44,1,8,30),
    (6,84,47,1,69,56),
    (6,85,74,1,61,39),
    (6,86,38,1,74,64),
    (6,87,17,1,24,58),
    (6,88,64,1,38,78),
    (8,189,60,131,54,72,68,179),
    (8,193,112,22,140,55,142,168),
    (8,194,80,152,100,82,31,161),
    (8,196,178,171,52,128,116,157),
    (8,197,6,99,87,176,49,48),
    (8,198,21,166,22,126,38,23),
    (8,200,23,131,83,199,126,161),
]

def six(b,c,d,e):
    A = [
        [(0,0),(6,0),(7,0),(8,0),(10,0),(17,-2*d)],
        [(4,0),(8,0),(9,-2*d),(13,-b-d),(16,-d),(17,-d)],
        [(2,0),(5,0),(6,0),(10,e),(11,c-2*d),(14,-b+c-3*d)],
        [(2,0),(4,b),(5,b+d),(7,0),(9,b+e),(16,b+e)],
        [(3,0),(6,0),(8,2*d),(13,d),(14,0),(15,0)],
        [(0,0),(1,b),(2,b-c+2*d),(4,b-d),(11,b+e),(15,b)],
        [(3,0),(10,2*d),(11,c),(12,c),(15,c),(16,c)],
        [(1,0),(3,d),(7,d),(12,2*d),(14,e),(17,0)],
    ]
    return A, [(j+9)%18 for j in range(18)], [0]*18

def eight(F,G,H,J,K,L):
    u = [0,G-K,-F+G-K,G-H+J-L,J-L,
         G-H+J-K-L,-F+G+J-K-L,G]
    v = [0,-F+G+J-K,-F+G,-H+J,-H+J-L,
         -F+G-H+J-K,-F+G-H+J-L,J]
    x,y = F-G+K,H-J+L
    A = [[(j,-s) for j,s in enumerate(row)]
         for row in ([0]*8,u,v)]
    return A,[7,2,1,4,3,6,5,0],[0,x,x,y,y,x+y,x+y,0]

def matrices(w,p,*args):
    A,pi,h = (six if w==6 else eight)(*args)
    n = len(pi)*p
    D = [pi[j]*p+(h[j]-r)%p
         for j in range(len(pi)) for r in range(p)]
    X = [sorted(j*p+(r+s)%p for j,s in row)
         for row in A for r in range(p)]
    Z = [sorted(D[q] for q in row) for row in X]
    return X,Z,D

def cap(b,c,d,e):
    return [(0,-2*b-e),(0,-2*b+2*d),(0,-2*b+2*d-e),(0,-2*b+d-e),(1,-b-e),(1,-2*b+d-e),(1,-b+d-e),(4,-2*b-e),(4,-b+d-e),(7,-2*b-e),(7,-2*b+2*d-e),(7,-b+2*d-e),(9,-b),(9,-2*b),(9,-b+d),(9,2*d),(17,-2*b-d-e),(17,-b-e),(13,-b+3*d),(13,-2*b+d),(8,-2*b+2*d),(15,-b+2*d),(16,-b+2*d)]


def bitword(r):
    return sum(1 << q for q in r)


def rem(x, basis):
    while x and (k := x.bit_length()) in basis:
        x ^= basis[k]
    return x


def echelon(rows):
    b = {}
    for row in rows:
        x = rem(row, b)
        if x:
            b[x.bit_length()] = x
    return b


def orthogonal(word, matrix):
    return all((word & r).bit_count() % 2 == 0 for r in matrix)


def code(n, k, w, x, z, vectors, how, family, source):
    d = len(vectors['Z'])
    distance = {'d': d}
    for s in 'XZ':
        distance[s] = dict(value=d, confidence='exact', witness=vectors[s])
    return dict(schema_version='0.8', code_type='CSS', name=f'[[{n},{k},{d}]] cyclic lift of weight {w}',
                n=n, k=k, checks={'X': x, 'Z': z}, distance=distance, family=family,
                provenance=dict(authors=['Anonymous'], novelty='unknown', construction=how,
                                notes='Exact local computation. No server certification.', references=[source]))


def dump(obj):
    return json.dumps(obj, separators=(',', ':')).replace('],[', '],\n[')+'\n'


def compare_file(obj, write, expected=None):
    name = f"{obj['n']}-{obj['k']}-{obj['distance']['d']}.json"
    file = ROOT / "data" / "codes" / (expected or name)
    raw = dump(obj)
    if write:
        file.write_text(raw)
    require(file.read_text() == raw, f'noncanonical or modified file {name}')


def universal_wall():
    units = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    rows = [six(*v)[0] for v in units]
    terms = [cap(*v) for v in units]
    require(len(terms[0]) == 23, 'length')
    for i, row in enumerate(rows[0]):
        # Equal formal coefficient vectors pair before reducing modulo any period.
        counts = Counter(tuple(t[k][1]-m[i][l][1] for t, m in zip(terms, rows))
                         for k, (j, _) in enumerate(terms[0])
                         for l, (h, _) in enumerate(row) if j == h)
        require(all(c % 2 == 0 for c in counts.values()), 'formal syndrome')
        require(sum((j+9)%18 in (1,2,9) for j, _ in row) % 2 == 0, 'dual syndrome')
    require(sum(j in (1,2,9) for j, _ in terms[0]) % 2 == 1, 'odd pairing')


def check(spec, cert, cof=None):
    w, p, *args = spec
    require(list(spec) == cert['spec'], 'shift mismatch')
    X, Z, D = matrices(*spec)
    n = len(D)
    require(sorted(D) == list(range(n)) and all(D[D[i]] == i for i in range(n)), 'duality')
    A, pi, h = (six if w == 6 else eight)(*args)
    for r in A:
        for s in A:
            f = Counter((u+v-h[l]) % p for j,u in r for l,v in s if pi[l] == j)
            require(all(z % 2 == 0 for z in f.values()), 'unpaired difference')
    B, R, cols = {}, {}, {}
    for side,H in zip('XZ',(X,Z)):
        c = Counter(q for r in H for q in r)
        require(set(c) == set(range(n)), 'qubit coverage')
        cols[side] = sorted(Counter(c.values()).items())
        require(set(c.values()) == ({2,3} if w == 6 else {3}), 'column degree')
        for i,r in enumerate(H):
            require(len(set(r)) == len(r) == w, 'check weight')
            rotated = sorted(q//p*p+(q+1)%p for q in r)
            require(rotated == H[i//p*p+(i+(1 if side=='X' else -1))%p], 'translation')
        R[side] = [bitword(r) for r in H]
        B[side] = echelon(R[side])
    require(all(orthogonal(x, R['Z']) for x in R['X']), 'anticommuting checks')
    rx, rz = len(B['X']), len(B['Z'])
    require(rx == rz == (8*p if w == 6 else 3*p-2), 'rank')
    k = n-rx-rz
    require(k == (2*p if w == 6 else 2*p+4), 'dimension')
    d = len(cert['Z'])
    require(sorted(D[q] for q in cert['Z']) == cert['X'], 'exchange')
    for side, opposite in [('X','Z'),('Z','X')]:
        for obj, key in [(cert,side),(cert,'dual'+opposite)] + ([(cof,side)] if cof else []):
            row = obj[key]
            require(all(type(q) is int and 0 <= q < n for q in row) and row == sorted(set(row)),
                    'invalid support')
            v = bitword(row)
            require(orthogonal(v,R[opposite]) and rem(v,B[side]), 'trivial or detected operator')
        require(len(cert[side]) == d and len(set(cert[side]) & set(cert['dual'+side])) % 2, 'pairing')
    require(d == (22 if p == 55 else 23 if w == 6 else 24), 'claimed weight')
    seed = '972-108-23' if w == 6 else '912-234-22'
    url = 'https://qecchallenge.com/codes/'+seed+'.json'
    result = code(n, k, w, X, Z, cert, f'Pair-partition lift of {seed}. Period {p}, shifts {args}.',
                  'pair-partition-cpm', url)
    return result, dict(w=w, p=p, n=n, k=k, ranks=[rx,rz], columns=cols, dX=d, dZ=d, score=str(Fraction(k*d*d,n)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--write', action='store_true')
    ap.add_argument('--exact', type=Path)
    ap.add_argument('--period', type=int)
    opt = ap.parse_args()
    universal_wall()
    items = json.loads((ROOT/'data/witnesses.json').read_text())
    cof = {r['p']: r for r in map(json.loads,(ROOT/'results/search_cofactors.jsonl').read_text().splitlines())}
    require(set(items) == {f'w{w}p{p}' for w,p,*_ in SPECS}, 'case coverage')
    require(opt.period is None or opt.period in cof, 'unknown period')
    for spec in SPECS:
        w,p,*_ = spec
        if opt.period is not None and opt.period != p:
            continue
        cert = items[f'w{w}p{p}']
        obj, report = check(spec, cert, cof[p])
        compare_file(obj, opt.write)
        if opt.exact:
            d = obj['distance']['d']
            out = subprocess.run([str(opt.exact.resolve()),str(d),*map(str,spec)],check=True,
                                 input=' '.join(map(str,cert['Z'])),text=True,capture_output=True)
            line = out.stdout.split()
            require(line[:4] == list(map(str,[obj['n'],obj['k'],d,p])) and
                    line[6:] == [str(d-1 if w==6 else d-2),'-1','exact'], 'incomplete search')
            print(' '.join(line),flush=True)
        else:
            print(json.dumps(report,separators=(',', ':')))


if __name__ == '__main__':
    main()
