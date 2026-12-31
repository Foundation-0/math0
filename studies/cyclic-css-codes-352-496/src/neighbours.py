"""Test all single-coordinate substitutions. Each upper bound has a logical word."""
from pathlib import Path
import runpy
import json
import subprocess
import sys
import csv

lifts=runpy.run_path('src/lifts.py')
points=json.loads(Path('data/points.json').read_bytes())
templates=json.loads(Path('data/templates.json').read_bytes())


def reduce_word(x, basis):
    while x and x.bit_length() in basis:
        x ^= basis[x.bit_length()]
    return x


def bases(mats):
    output=[]
    for mat in mats:
        basis={}
        for row in mat:
            x=reduce_word(sum(1<<q for q in row),basis)
            if x:
                basis[x.bit_length()]=x
        output.append(basis)
    return output


def pattern(info):
    spec=templates[info['source']]
    p=info['period']
    c=int(info['source'].split('-')[0])//spec['period']
    forms,_,_=lifts['expressions'](spec,c)
    u=info['coords']
    for i,a in enumerate(u):
        for j in range(p):
            if j==a:
                continue
            changes=u[:i]+[j]+u[i+1:]
            shifts=lifts['evaluate'](forms,changes,p)
            mat=[[[c*p+(s+b)%p for c,s in r] for r in shifts[t] for b in range(p)]
                 for t in 'XZ']
            yield i,j,mat


def check(name,info,exe):
    n,k,d=map(int,name.split('-'))
    p=info['period']
    data=[]
    for _,_,mat in pattern(info):
        dim=n-sum(map(len,bases(mat)))
        data.append(f'{n} {dim} {info["w"]} {p} {d}')
        for h in mat:
            data.append(str(len(h)))
            data.extend(' '.join(map(str,[len(r),*r])) for r in h)
    count=len(info['coords'])*(p-1)
    out=subprocess.check_output([exe],input='\n'.join([str(count),*data])+'\n',text=True)
    for (i,j,mat),line in zip(pattern(info),out.splitlines(),strict=True):
        t,*v=map(int,line.split())
        if t not in (0,1):
            raise ValueError((name,i,j,'exceeds current distance'))
        if len(v)>d or v!=sorted(set(v)) or not all(0<=q<n for q in v):
            raise ValueError(name)
        if any(len(set(row).intersection(v))%2 for row in mat[1-t]):
            raise ValueError('syndrome')
        bs=bases(mat)
        if not reduce_word(sum(1<<q for q in v),bs[t]):
            raise ValueError('trivial')
        yield name,i,j,n-sum(map(len,bs)),len(v),'XZ'[t],' '.join(map(str,v))


writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow(['centre','coordinate','new_value','k','upper','side','support'])
for name in ('470-94-15','456-118-16','464-120-16'):
    writer.writerows(check(name,points[name],sys.argv[1]))
    sys.stdout.flush()
