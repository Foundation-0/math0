"""Expand both interchange formats to unlabeled coefficient triples."""
from pathlib import Path
import sys
import json

def identity(n,scale=1):
    return [[scale*int(i==j) for j in range(n)] for i in range(n)]

def wires(path):
    lines = iter(path.read_text().splitlines())
    def row():
        return list(map(int,next(lines).split()))
    m,k,n,s,p,r,scale,den = row()
    factors=[]
    costs=[]
    for size,w in zip((6 if s==2 else 10 if s else m*k,6 if s==2 else 10 if s else k*n,r),(scale,scale,1)):
        v=identity(size,w)
        def get(x):
            if not 0<abs(x)<=len(v): raise ValueError('wire index out of range')
            return v[x-1] if x>0 else [-z for z in v[-x-1]]
        costs.append(row()[0])
        for _ in range(costs[-1]):
            x,y,d=row()
            z=[a+b for a,b in zip(get(x),get(y))]
            if not (d in (1,2) and all(t%d==0 for t in z)): raise ValueError('bad divisor or non-divisible sum')
            v.append([t%2 if p else t//d for t in z])
        factors.append([get(t) for t in row()])
    if next(lines,None) is not None: raise ValueError('trailing lines in wire file')
    factors[2]=list(zip(*factors[2]))
    return (m,k,n,s,p,r,den),factors,costs

def reduced(path):
    data=json.loads(path.read_text())
    m,k,n=data['n']
    r=data['m']
    if data['z2']: raise ValueError('z2 flag must be false')
    maps=[]
    costs=[]
    for letter,size in zip('uvw',(m*k,k*n,r)):
        v=identity(size)
        def calc(expr):
            if not all(0<=e['index']<len(v) and abs(e['value'])==1 for e in expr): raise ValueError('bad expression entry')
            return [sum(e['value']*v[e['index']][i] for e in expr) for i in range(size)]
        for expr in data[letter+'_fresh']:
            v.append(calc(expr))
        maps.append([calc(expr) for expr in data[letter]])
        costs.append(sum(len(t)-1 for t in data[letter+'_fresh']+data[letter]))
    if sum(costs)!=data['complexity']['reduced']: raise ValueError('cost mismatch')
    maps[2]=list(zip(*(maps[2][j*m+i] for i in range(m) for j in range(n))))
    return (m,k,n,0,0,r,1),maps,costs

def save(out,name,circuit):
    header,maps,costs=circuit
    if not all(len(side)==header[5] for side in maps): raise ValueError('map side length mismatch')
    with (out/(name+'.fac')).open('w') as f:
        print(*header,file=f)
        for a,b,c in zip(*maps):
            print(*a,*b,*c,file=f)
    print(name,*header,*(costs+[sum(costs)] if costs else ['.']*4))

if __name__=='__main__':
    dest=Path(sys.argv[1])
    local={p.stem:wires(p) for p in sorted(Path('seeds/gates').glob('*.slp'))}
    print('name m k n symmetry modulus products divisor left right output total')
    for path in sorted(Path('seeds/json').glob('*.json')):
        name='m'+path.name[:5].replace('x','')
        obj=reduced(path)
        if name in local:
            if local[name]!=obj: raise ValueError(name)
        local[name]=obj
    for name,row in sorted(local.items()):
        save(dest,name,row)
    # Replay the binary path directly in AB coordinates.
    state=[[1<<(4*i+k),1<<(4*k+j),1<<(4*i+j)] for i in range(4) for j in range(4) for k in range(4)]
    for op in json.loads(Path('seeds/path47.json').read_text())['path']:
        a,b=state[op['index1']],state[op['index2']]
        u,v,w=[op[i] for i in 'ijk']
        if a[u]!=b[u]: raise ValueError('path op index mismatch')
        if op['op']=='flip':
            a[v]^=b[v]
            b[w]^=a[w]
        else:
            if not (op['op']=='reduce' and a[v]==b[v]): raise ValueError('bad reduce op')
            a[w]^=b[w]
            state.pop(op['index2'])
    if not (len(state)==47 and all(all(t) for t in state)): raise ValueError('path47 final state invalid')
    factors=[[[x>>j&1 for j in range(16)] for x in col] for col in zip(*state)]
    save(dest,'path47',((4,4,4,0,2,47,1),factors,[]))
    import re
    from fractions import Fraction
    def form(t,N,c,mult):
        row=[0]*N
        for val,idx in re.findall(r'([+-]?[0-9/]*)'+c+r'(\d+)',t.replace(' ','')):
            if val in ('','+','-'):
                val+='1'
            value=Fraction(val)*mult
            if value.denominator!=1: raise ValueError('non-integer coefficient')
            row[int(idx)-1]=int(value)
        return row
    for path in sorted(Path('seeds').glob('kk-*.txt')):
        ops,outs=path.read_text().strip().split('\n\n')
        r=len(ops.splitlines())
        den=2 if r==20 else 1
        maps=[[],[],[]]
        for l in ops.splitlines():
            a,b=re.findall(r'\(([^)]+)\)',l)
            maps[0].append(form(a,6,'a',den))
            maps[1].append(form(b,6,'b',1))
        maps[2]=list(zip(*(form(l,r,'m',1) for l in outs.splitlines())))
        save(dest,'skew'+str(r),((4,4,4,2,0,r,den),maps,[]))
    terms=[]
    for l in Path('seeds/445.exp').read_text().splitlines():
        x=[]
        for block,dim in zip(l.split('*'),(16,20,20)):
            v=[0]*dim
            for item in block[1:-1].split('+'):
                i,j=int(item[1])-1,int(item[2])-1
                v[4*i+j if item[0]=='a' else 5*i+j if item[0]=='b' else 5*j+i]=1
            x.append(v)
        terms.append(x)
    save(dest,'f445',((4,4,5,0,2,60,1),list(zip(*terms)),[]))
    for name in ['f444','f445','fsym']:
        save(dest,'opt'+name,wires(Path('circuits',name+'.slp')))
