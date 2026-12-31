"""Unbounded capacity under the n, w and d constraints. All rows get full credit."""
from pathlib import Path
import csv
import json
from fractions import Fraction
from hashlib import sha256


def load(path, size):
    rows = []
    with open(path) as f:
        for v in csv.DictReader(f):
            a = tuple(int(v[t]) for t in ('n','k','d','w'))
            rows.append((*a, v.get('slug', f'prior-{a[0]}-{a[1]}-{a[2]}')))
    if len(rows) != size:
        raise ValueError(path)
    return rows


def optimum(pool, N, W, D):
    items = sorted((n,k,tag) for n,k,d,w,tag in pool if n<=N and d>=D and w<=W)
    best = [(0,())] * (N+1)
    for b in range(1,N+1):
        val,parts = best[b-1]
        for n,k,tag in items:
            if n>b:
                break
            prev,tail = best[b-n]
            if prev + k > val:
                val,parts = prev+k, (*tail,tag)
        best[b] = val,parts
    # Cross-check by processing one eligible type at a time.
    table = [0]*(N+1)
    for n,k,_ in set(items):
        for j in range(n, N+1):
            if table[j] < k+table[j-n]:
                table[j] = k+table[j-n]
    if table != [v for v,_ in best]:
        raise ValueError("dynamic programmes disagree")
    return best[N][0], '+'.join(best[N][1])


board = load('data/board.csv',8910)
old = load('data/prior.csv',121)
if len(set(old))!=121:
    raise ValueError('prior duplicates')
for name, digest in {'board': 'd3f9d6ecfebcae257fddf626f5abd1d0e1901ddf8e0cbdb401c42ee4cd63b4ed','prior': 'e5124eb4e53b6be427307dccdc4b8df94737e4b4fc402759b85b787fd5603956'}.items():
    if sha256(Path('data',name+'.csv').read_bytes()).hexdigest() != digest:
        raise ValueError(name)
points = json.loads(Path('data/points.json').read_bytes())
new = []
for name,info in points.items():
    a = json.loads(Path('data/codes',name+'.json').read_bytes())
    w = max(len(row) for rr in a['checks'].values() for row in rr)
    new.append((a['n'],a['k'],a['distance']['d'],w,'new-'+name))
    if name != '-'.join(map(str,new[-1][:3])) or w != info['w']:
        raise ValueError(name)
if (len({(n,k,d) for n,k,d,_,_ in new}) != len(new) or
        len({(n,w,d) for n,_,d,w,_ in new}) != len(new)):
    raise ValueError("repeated new triple")
print('n,k,d,w,score,board_sums,prior_sums,gain,prior_solution,other_sums,strict_gain,other_solution,best_previous_score')
for code in sorted(new,key=lambda c:(c[3],c[0],c[2])):
    n,k,d,w,tag = code
    if any((m,j,y)==(n,k,d) or (m,u,y)==(n,w,d) for m,j,y,u,_ in board+old):
        raise ValueError("existing length, weight and distance")
    b,_ = optimum(board,n,w,d)
    before,sol = optimum(board+old,n,w,d)
    strict,alt = optimum(board+old+[t for t in new if t!=code],n,w,d)
    prev = max(Fraction(j*y*y,m) for m,j,y,u,_ in board+old if u<=w and m<=n)
    if not k>strict>=before>=b:
        raise ValueError((tag,strict,alt))
    print(n,k,d,w,Fraction(k*d*d,n),b,before,k-before,sol,strict,k-strict,alt,prev,sep=',')
