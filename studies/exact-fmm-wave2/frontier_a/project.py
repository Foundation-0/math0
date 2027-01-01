#!/usr/bin/env python3
"""Binary oblique clipping plus exact two-factor flattening reduction."""
import argparse
from collections import defaultdict
import csv
from functools import cache
import gzip
from hashlib import sha256
import io
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / 'data'
CONTROL = ROOT / 'pr457_f2.json.gz'


def bits(u):
    while u:
        low = u & -u
        yield low.bit_length()-1
        u ^= low


def import_control(path):
    """Convert the earlier signed integer algorithm to binary trace factors."""
    raw = path.read_bytes()
    with (DATA/'pr457_baseline.csv').open() as handle:
        pin, = [r['sha256'] for r in csv.DictReader(handle) if r['format']=='8x11x11']
    if sha256(raw).hexdigest()!=pin:
        raise ValueError('PR 457 checksum')
    obj = json.loads(gzip.decompress(raw))
    n, _, p = obj['shape']
    rows = [[sum(1<<(i if j<2 else (i%p)*n+i//p) for i,x in v if x&1)
             for j,v in enumerate(term)] for term in obj['terms']]
    return (json.dumps(rows,separators=(',',':'))+'\n').encode()


def verify(d, terms):
    """Compute packed parity rows and compare with the exact multiplication table."""
    a,b,c = d
    expected = [[0]*(b*c) for _ in range(a*b)]
    for i,j,k in product(range(a),range(b),range(c)):
        expected[i*b+j][j*c+k] = 1<<(k*a+i)
    for u,v,w in terms:
        if not (0<u<1<<(a*b) and 0<v<1<<(b*c) and 0<w<1<<(c*a)):
            raise ValueError('empty or oversized vector')
        for i in bits(u):
            for j in bits(v):
                expected[i][j] ^= w
    if any(any(row) for row in expected):
        raise ValueError('incorrect binary scheme')


def directions(terms,d,axis):
    """Score pairs by the union of directly annihilated terms."""
    a,b,c = [d[(axis+q)%3] for q in range(3)]
    left,right = defaultdict(int),defaultdict(int)
    for index,row in enumerate(terms):
        x,y = row[axis],row[axis-1]
        rows = [x>>(b*k)&((1<<b)-1) for k in range(a)]
        if len(set(rows)-{0})==1:
            beta = sum(1<<k for k in range(a) if rows[k])
            left[beta] |= 1<<index
        columns = {y>>(a*k)&((1<<a)-1) for k in range(c)}-{0}
        if len(columns)==1:
            right[columns.pop()] |= 1<<index
    for k in range(a):
        left[1<<k] |= 0
        right[1<<k] |= 0
    return sorted((((u|v).bit_count(),alpha,beta)
                   for alpha,u in right.items() for beta,v in left.items()
                   if (alpha&beta).bit_count()&1), reverse=True)


def cut(terms,d,axis,alpha,beta):
    # k in supp(beta), D removes coordinate k. L=D(I+beta e_k^T)
    # and R=(I+beta alpha^T)D^T satisfy LR=I over the binary field.
    a,b,c = [d[(axis+q)%3] for q in range(3)]
    k = next(bits(beta))
    shape = list(d)
    shape[axis] -= 1

    @cache
    def outgoing(x):
        row = (x>>(b*k)) & ((1<<b)-1)
        for i in bits(beta):
            x ^= row<<(i*b)
        return (x&((1<<(b*k))-1)) | ((x>>(b*(k+1)))<<(b*k))

    @cache
    def incoming(x):
        result = 0
        for i in range(c):
            w = x&((1<<a)-1)
            if (w&beta).bit_count()&1:
                w ^= alpha
            result |= ((w&((1<<k)-1)) | ((w>>(k+1))<<k)) << (i*(a-1))
            x >>= a
        return result

    projected = []
    for row in terms:
        v = list(row)
        v[axis] = outgoing(v[axis])
        v[axis-1] = incoming(v[axis-1])
        if all(v):
            projected.append(v)
    return shape,projected


def pivot(terms,d,x):
    """Resolve every dependent pair tensor into earlier independent rows."""
    y,z = (x+1)%3,(x+2)%3
    stride = d[y]*d[z]
    basis = {}
    new = [row[z] for row in terms]
    for i,row in enumerate(terms):
        matrix = sum(row[y]<<(k*stride) for k in bits(row[x]))
        mask = 1<<i
        while matrix:
            j = matrix.bit_length()
            if j not in basis:
                basis[j] = matrix,mask
                break
            q,p = basis[j]
            matrix ^= q
            mask ^= p
        if not matrix:
            delta = new[i]
            for k in bits(mask):
                new[k] ^= delta
    return [row[:z]+[v]+row[z+1:] for row,v in zip(terms,new) if v]


def reduce(terms,d):
    while True:
        candidate = min((pivot(terms,d,x) for x in range(3)),key=len)
        if len(candidate)==len(terms):
            return terms
        terms = candidate


def seeds():
    blocks = json.loads(gzip.decompress((DATA/'blocks.json.gz').read_bytes()))
    names = [f'{i}{j}{k}T' for i in range(3,7) for j in range(i,7) for k in range(j,10)]
    for name in sorted(names+['444F','445F','455F','456F']):
        d = list(map(int,name[:3]))
        t = [[sum((v&1)<<i for i,v in enumerate(vec)) for vec in row] for row in blocks[name]]
        yield name,d,t
    yield '8x11x11_T',[8,11,11],json.loads(gzip.decompress(CONTROL.read_bytes()))


def sweep():
    buf = io.StringIO()
    log = csv.writer(buf,lineterminator='\n')
    log.writerow('input,rank,axis,target,trials,coordinate_rank,best_rank,alpha,beta,raw_rank'.split(','))
    for name,d,t in seeds():
        verify(d,t)
        for axis in range(3):
            pairs = directions(t,d,axis)
            candidates = [p for p in pairs if p[1]==p[2] and p[1].bit_count()==1]
            candidates.extend(p for p in pairs[:16] if p not in candidates)
            best = None
            coordinate = len(t)
            for score,alpha,beta in candidates:
                shape,u = cut(t,d,axis,alpha,beta)
                if len(u)!=len(t)-score:
                    raise ValueError('projection score mismatch')
                out = reduce(u,shape)
                if alpha==beta and alpha.bit_count()==1:
                    coordinate = min(coordinate,len(out))
                if best is None or len(out)<best[0]:
                    verify(shape,out)
                    best = len(out),alpha,beta,len(u)
            log.writerow([name,len(t),axis,'x'.join(map(str,sorted(shape))),len(candidates),
                          coordinate,*best])
    return buf.getvalue().encode()


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pr457',type=Path,help='check the binary control against its signed original')
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    if args.pr457 and import_control(args.pr457)!=gzip.decompress(CONTROL.read_bytes()):
        raise ValueError('different binary input')
    path = ROOT/'projections.csv'
    result = sweep()
    if args.write:
        path.write_bytes(result)
    elif path.read_bytes()!=result:
        raise ValueError('different replay ledger')
    print('MATCH',path.name)
