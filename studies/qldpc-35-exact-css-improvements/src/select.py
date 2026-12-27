"""Select the first coupled construction per cell surviving all direct sums."""
import csv
import json
import sys
from pathlib import Path

def rows(name):
    with open('data/'+name+'.csv', newline='') as stream:
        return [tuple(map(int, r[:4])) for r in list(csv.reader(stream))[1:]]

def capacity(entries,n,d,w):
    cap = [0]*(n+1)
    for m,j,t,c in entries:
        if m<=n and t>=d and c<=w:
            for b in range(m,n+1):
                cap[b] = max(cap[b],cap[b-m]+j)
    return cap[n]

def choose():
    seeds={}
    for log in ['coupled','wide','zoom','lengths']:
        for row in Path('results',log+'.txt').read_text().splitlines():
            if row.startswith('hit '):
                header,*parts = row.split(' |')
                params = tuple(map(int,header.split()[1:]))
                seeds.setdefault(params,[list(map(int,q.split())) for q in parts])
    ref = rows('board') + rows('earlier')
    kept=[]
    for params in sorted(seeds):
        n,k,d,w=params
        if k>capacity(ref+[t for t in seeds if t!=params],n,d,w):
            kept.append([*params,seeds[params]])
    return '[\n'+',\n'.join('  '+json.dumps(x)for x in kept)+'\n]\n'

if __name__=='__main__':
    target=Path('data/qc.json')
    content=choose()
    if sys.argv[1:]==['--write']:
        target.write_text(content)
    elif target.read_text()!=content:
        raise ValueError('seeds do not match search logs')
