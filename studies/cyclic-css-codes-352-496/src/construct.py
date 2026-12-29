"""Regenerate the public block patterns, draw coordinates and verify all expansions."""
from pathlib import Path
import hashlib
import json
import math
import random
import runpy
import sys

lifts=runpy.run_path('src/lifts.py')
points=json.loads(Path('data/points.json').read_bytes())
templates=json.loads(Path('data/templates.json').read_bytes())


def expand(pattern, p):
    return {t: [sorted(j*p+(i+s)%p for j,s in row)
                for row in rows for i in range(p)] for t,rows in pattern.items()}


def check_seed(key, template, directory):
    src=Path(directory,key+'.json').read_bytes()
    if hashlib.sha256(src).hexdigest()!=template['sha256']:
        raise ValueError('source digest')
    p=template['period']
    mat=expand(template['base'],p)
    if key=='472-122-16':
        mat={t:[sorted((q%p)*8+q//p for q in row) for row in rows] for t,rows in mat.items()}
    if mat!=json.loads(src)['checks']:
        raise ValueError('source matrix')


def engine(seed):
    # Match the single-word initialisation of the 32-bit MT19937 generator.
    state=[seed]
    for i in range(1,624):
        last=state[-1]
        state.append((1812433253*(last^(last>>30))+i)%(1<<32))
    g=random.Random(0)
    g.setstate((3,(*state,624),None))
    return g


def eligible(pattern,p,avoid_six):
    for mat in pattern.values():
        rows=list(map(dict,mat))
        for j,r in enumerate(rows):
            for s in rows[:j]:
                common=r.keys() & s.keys()
                if len({(r[k]-s[k])%p for k in common})<len(common):
                    return False
        if avoid_six:
            a,b,c=rows
            offsets={(c[i]-a[i])%p for i in a}
            if any((b[i]-a[i]+c[j]-b[j])%p in offsets for i in a for j in a if i!=j):
                return False
    return True


def replay(info,forms,m):
    p=info['period']
    engine32=engine(info['seed'])
    visited=set()
    passes=0
    for i in range(1,info['draw']+1):
        u=[engine32.getrandbits(32)%p for _ in range(m)]
        if m<=5:
            if tuple(u) in visited:
                continue
            visited.update(tuple(j*x%p for x in u) for j in range(1,p) if math.gcd(j,p)==1)
        pattern=lifts['evaluate'](forms,u,p)
        if eligible(pattern,p,info['screen']=='girth'):
            passes+=1
            if i==info['draw'] and passes==info['passed'] and u==info['coords']:
                return pattern
    raise ValueError('draw mismatch')


def connected(h,n):
    groups=list(range(n))
    def root(j):
        while groups[j]!=j:
            j=groups[j]
        return j
    for row in h['X']+h['Z']:
        for j in row[1:]:
            groups[root(j)]=root(row[0])
    return len({root(j) for j in range(n)})==1


if {f.stem for f in Path('data/codes').glob('*.json')}!=set(points):
    raise ValueError('catalogue')
if len(sys.argv)==2:
    for name,template in templates.items():
        check_seed(name,template,sys.argv[1])
print('code,source,columns,rows_per_side,fixed,free,draw,passed,cx,cz,combined,connected')
for label,info in sorted(points.items()):
    key=info['source']
    obj=json.loads(Path('data/codes',label+'.json').read_bytes())
    p=info['period']
    C=int(key.split('-')[0])//templates[key]['period']
    forms,fixed,m=lifts['expressions'](templates[key],C)
    pattern=replay(info,forms,m)
    checks=expand(pattern,p)
    if C*p!=obj['n'] or checks!=obj['checks'] or not connected(checks,obj['n']):
        raise ValueError(label)
    degree=[[sum(q in row for row in rows) for q in range(obj['n'])] for rows in checks.values()]
    print(label,key,C,len(forms['X']),fixed,m,info['draw'],info['passed'],*map(max,degree),
          max(map(sum,zip(*degree))),1,sep=',',flush=True)
