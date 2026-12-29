#!/usr/bin/env python3
"""Re-run the small walks and the separate pure-gauge comparison offline."""
import argparse
import csv
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def decode(raw, shape, binary=False):
    widths = [a*b for a,b in zip(shape,shape[1:]+shape[:1])]
    rows = []
    for row in raw:
        if len(row)!=6:
            raise ValueError('expected two bit planes per vector')
        term = []
        for p,q,width in zip(row[::2],row[1::2],widths):
            if p&q or not (0 < (p|q) < 1<<width):
                raise ValueError('bad signed masks')
            term.append([((p>>i)&1) - ((q>>i)&1) * (-1 if binary else 1) for i in range(width)])
        rows.append(term)
    return rows


def emit(rows, dims, binary):
    n, _, p = dims
    terms = []
    for u,v,w in rows:
        out = [w[j*n+i] for i in range(n) for j in range(p)]
        terms.append([[[i,x] for i,x in enumerate(vector) if x] for vector in (u,v,out)])
    data = dict(shape=dims, field='F2' if binary else 'T', rank=len(rows), terms=terms)
    return (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()


def check(raw):
    data = json.loads(raw)
    a,b,c = data['shape']
    parity = data['field']=='F2'
    residual = {(i*b+j,j*c+k,i*c+k):-1 for i,j,k in product(range(a),range(b),range(c))}
    nnz = 0
    for us,vs,ws in data['terms']:
        nnz += len(us)+len(vs)+len(ws)
        for i,u in us:
            for j,v in vs:
                for k,w in ws:
                    key = i,j,k
                    residual[key] = residual.get(key,0) + u*v*w
    if any((x%2 if parity else x) for x in residual.values()):
        raise ValueError('invalid product')
    return nnz


def walk(exe, dims, raw, binary, seed, budget):
    request = [(*dims,int(binary),len(raw),budget,1024,seed),*raw]
    text = ''.join(' '.join(map(str,row))+'\n' for row in request)
    answer = subprocess.check_output([exe],input=text,text=True)
    stats,*rows = [list(map(int,row.split())) for row in answer.splitlines()]
    if len(rows)!=stats[0]:
        raise ValueError('walk rank mismatch')
    result = emit(decode(rows,dims,binary),dims,binary)
    if check(result)!=stats[1]:
        raise ValueError('walk cost mismatch')
    return stats+[sha256(result).hexdigest()],result


def load():
    return json.loads(gzip.decompress((ROOT/'seeds.json.gz').read_bytes()))


def choices():
    for index,(label,raw) in enumerate(load().items()):
        shape,field = label.split('_')
        dims = list(map(int,shape.split('x')))
        for binary in ([True] if field=='F2' else [False,True]):
            seed = 46000001 + 2*index + int(binary)
            yield label,dims,raw,binary,seed


def inverse(a):
    from fractions import Fraction
    n = len(a)
    aug = [[Fraction(x) for x in row]+[Fraction(int(i==j)) for j in range(n)]
           for i,row in enumerate(a)]
    for j in range(n):
        pivot = next(k for k in range(j,n) if aug[k][j])
        aug[j],aug[pivot] = aug[pivot],aug[j]
        aug[j] = [x/aug[j][j] for x in aug[j]]
        for k in range(n):
            if k!=j:
                aug[k] = [x-aug[k][j]*y for x,y in zip(aug[k],aug[j])]
    if any(x.denominator!=1 for row in aug for x in row):
        raise ValueError('basis has no integer inverse')
    return [[int(x) for x in row[n:]] for row in aug]


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col,strict=True)) for col in zip(*b)] for row in a]


def gauge(exe,dims,raw,seed):
    request = [(*dims,0,len(raw),500000,4096,seed),*raw]
    text = ''.join(' '.join(map(str,row))+'\n' for row in request)
    answer = subprocess.check_output([exe,'gauge'],input=text,text=True)
    stats,*rows = [list(map(int,row.split())) for row in answer.splitlines()]
    bases = []
    for d in dims:
        bases.append(rows[:d])
        del rows[:d]
    inverses = list(map(inverse,bases))
    terms = []
    for term in decode(raw,dims):
        t = []
        for f,vec in enumerate(term):
            g = (f+1)%3
            w = dims[g]
            v = [vec[i:i+w] for i in range(0,len(vec),w)]
            image = sum(matmul(matmul(bases[f],v),inverses[g]),[])
            if not set(image)<={-1,0,1}:
                raise ValueError('non-ternary transform')
            t.append(image)
        terms.append(t)
    after = emit(terms,dims,False)
    if check(after)!=stats[0]:
        raise ValueError('gauge cost mismatch')
    return stats,bases,after


def ledger(path, rows):
    with path.open('w',newline='') as f:
        csv.writer(f,lineterminator='\n').writerows(rows)


def explore(exe,where,include_walks):
    head = 'input,field,seed,proposals,input_rank,input_nnz,best_rank,stored_nnz,flips,splits,merges,shears,restarts,output_sha256'
    walks = [head.split(',')]
    gauges = ['input,rank,before_nnz,after_nnz,before_naive,after_naive,seed,path_length,tried_valid_shears,restarts'.split(',')]
    bases = {}
    for label,dims,raw,binary,seed in choices():
        before = emit(decode(raw,dims,binary),dims,binary)
        initial = check(before)
        if include_walks:
            budget = 4000000
            stats,result = walk(exe,dims,raw,binary,seed,budget)
            field = 'F2' if binary else 'T'
            walks.append([label,field,seed,budget,len(raw),initial,*stats])
            if stats[0]<len(raw):
                (where/f'{label}_to_{field}_{stats[0]}.json.gz').write_bytes(gzip.compress(result,mtime=0))
        if not binary:
            stats,bases[label],after = gauge(exe,dims,raw,seed)
            offset = 2*len(raw)+dims[0]*dims[2]
            gauges.append([label,len(raw),initial,stats[0],initial-offset,stats[0]-offset,seed,*stats[1:]])
            if label=='5x5x6_T':
                for name,buf in [('before',before),('after',after)]:
                    (where/(name+'.json.gz')).write_bytes(gzip.compress(buf,mtime=0))
    if include_walks:
        ledger(where/'walks.csv',walks)
    ledger(where/'gauges.csv',gauges)
    (where/'bases.json').write_text(json.dumps(bases,sort_keys=True)+'\n')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,help='write results here instead of checking the stored run')
    parser.add_argument('--scalar',action='store_true',help='compile without native vector flags')
    parser.add_argument('--gauge-only',action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'walk'
        flags = [] if args.scalar else ['-march=native']
        subprocess.run(['cc','-std=c11','-O3',*flags,'-Wall','-Wextra','-Werror',
                        str(ROOT/'flip.c'),'-o',str(exe)],check=True)
        where = args.out or Path(tmp)/'results'
        where.mkdir(parents=True,exist_ok=True)
        explore(exe,where,not args.gauge_only)
        if not args.out:
            for p in sorted(where.iterdir()):
                read = gzip.decompress if p.suffix=='.gz' else bytes
                if read(p.read_bytes())!=read((ROOT/p.name).read_bytes()):
                    raise ValueError('replay mismatch for '+p.name)
                print('MATCH',p.name)
