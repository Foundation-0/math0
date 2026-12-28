"""Exact symbolic interpreter. Independent of both the optimizer and proof generators."""
from fractions import Fraction
from pathlib import Path
import json
import sys

def check(ok):
    if not ok:
        raise ValueError("circuit or coefficient mismatch")

def coordinate(m,k,n,s,p):
    def variable(x,y,width):
        if not s:
            return x*width+y,1
        if s==2 and x==y:
            return None,0
        upper=[(a,b) for a in range(4) for b in range(a+int(s==2),4)]
        return upper.index(tuple(sorted((x,y)))), -1 if s==2 and x>y else 1
    target={}
    for i in range(m):
        for j in range(n):
            for h in range(k):
                u,cu=variable(i,h,k)
                v,cv=variable(h,j,n)
                if cu*cv:
                    key=(u,v,i*n+j)
                    target[key]=target.get(key,0)+cu*cv
    return {key:(x%2 if p else x) for key,x in target.items() if (x%2 if p else x)}

def sparse(row):
    return {i:v for i,v in enumerate(row) if v}

def unpack(head):
    m,k,n,s,p,r,d=head
    check(s in (0,1,2) and p in (0,2) and d>0 and r>0)
    check((p==0 or d==1) and (s==0 or m==k==n==4))
    return [(m*k,k*n,m*n),(10,10,16),(6,6,16)][s]

def read_factor(path):
    header,*data=path.read_text().splitlines()
    head=tuple(map(int,header.split()))
    a,b,c=unpack(head)
    rows=[]
    for line in data:
        z=list(map(int,line.split()))
        check(len(z)==a+b+c)
        rows.append((sparse(z[:a]),sparse(z[a:a+b]),sparse(z[-c:])))
    return head,rows

def contract(terms,p,d):
    coeff={}
    for a,b,c in terms:
        check(a and b and c)
        for x,u in a.items():
            for y,v in b.items():
                t=u*v
                for z,w in c.items():
                    h=(x,y,z)
                    coeff[h]=coeff.get(h,0)+t*w
    if p:
        return {i:1 for i,t in coeff.items() if t%2}
    return {i:Fraction(t,d) for i,t in coeff.items() if t}

def verify(head,rows):
    m,k,n,s,p,r,d=head
    check(r==len(rows) and contract(rows,p,d)==coordinate(m,k,n,s,p))

def circuit(path):
    lines=iter(path.read_text().splitlines())
    def line(n):
        vals=list(map(int,next(lines).split()))
        check(len(vals)==n)
        return vals
    m,k,n,s,p,r,scale,d=line(8)
    head=(m,k,n,s,p,r,d)
    check(scale==1)
    a,b,c=unpack(head)
    stages=[]
    for width,end in ((a,r),(b,r),(r,c)):
        g,=line(1)
        check(0<=g<=4096)
        gate=[]
        for _ in range(g):
            x,y,h=line(3)
            check(h==1)
            gate.append([x,y])
        stages.append((width,gate,line(end)))
    check(next(lines,None) is None)
    return head,stages

def linear(stage,p):
    width,gate,taps=stage
    w=[{i:1} for i in range(width)]
    def fetch(x):
        check(0<abs(x)<=len(w) and (not p or x>0))
        v=w[abs(x)-1]
        return v if x>0 else {j:-t for j,t in v.items()}
    for x,y in gate:
        v=fetch(x).copy()
        for j,c in fetch(y).items():
            v[j]=v.get(j,0)+c
            if p:
                v[j]%=2
            if v[j]==0:
                del v[j]
        w.append(v)
    return [fetch(x) for x in taps]

def form(maps):
    a,b,c=maps
    w=[{} for _ in a]
    for j,row in enumerate(c):
        for i,z in row.items():
            w[i][j]=z
    return list(zip(a,b,w,strict=True))

def json_maps(path,head):
    obj=json.loads(path.read_text())
    m,k,n,s,p,r,d=head
    check(obj['n']==[m,k,n] and obj['m']==r and not obj['z2'] and (s,p,d)==(0,0,1))
    maps=[]
    additions=0
    for side,width in zip('uvw',(m*k,k*n,r)):
        pool=[{i:1} for i in range(width)]
        def combine(expr):
            x={}
            for e in expr:
                j,v=e['index'],e['value']
                check(0<=j<len(pool) and abs(v)==1)
                for col,t in pool[j].items():
                    x[col]=x.get(col,0)+v*t
            return {i:t for i,t in x.items() if t}
        for e in obj[side+'_fresh']:
            pool.append(combine(e))
        maps.append([combine(e) for e in obj[side]])
        additions+=sum(len(e)-1 for e in obj[side+'_fresh']+obj[side])
    maps[2]=[maps[2][j*m+i] for i in range(m) for j in range(n)]
    direct=sum(len(x)-1 for side in maps for x in side)
    check(obj['complexity']==dict(naive=direct,reduced=additions))
    return maps,additions

def mutate_factors(head,terms):
    # For each edited coordinate choose one nonzero coordinate on each
    # complementary leg. Re-evaluate that coefficient of the whole tensor
    # via the exact difference, including edits at original zero positions.
    p,r,d=head[-3:]
    target=coordinate(*head[:5])
    count=signs=0
    for row in terms:
        pos=[next(iter(v)) for v in row]
        for a,dim in enumerate(unpack(head)):
            for j in range(dim):
                key=pos.copy()
                key[a]=j
                old=row[a].get(j,0)
                t=target.get(tuple(key),0)*d
                u=row[(a+1)%3][key[(a+1)%3]]*row[(a+2)%3][key[(a+2)%3]]
                altered=t+u
                check((altered-t)%2 if p else altered!=t)
                count+=1
                if old and not p:
                    check(t-2*old*u!=t)
                    signs+=1
    # Also rerun entire contractions for explicit corruptions on each leg.
    for v in terms[0]:
        j=next(iter(v))
        old=v[j]
        v[j]=old^1 if p else -old
        check(contract(terms,p,d)!=target)
        v[j]=old
    return count,signs

def mutate_wires(head,stages,maps):
    p,r,d=head[-3:]
    target=coordinate(*head[:5])
    count=syntax=0
    for leg,(width,gate,taps) in enumerate(stages):
        for expr in gate+[taps]:
            for j,old in enumerate(expr):
                if p:
                    # Signs over F2 cannot be distinguished algebraically.
                    # Require positive canonical indices and flip a wire too.
                    expr[j]=-old
                    try:
                        linear(stages[leg],p)
                    except ValueError:
                        syntax+=1
                    else:
                        raise ValueError('accepted a noncanonical sign')
                    expr[j]=1 if old!=1 else 2
                else:
                    expr[j]=-old
                changed=maps.copy()
                changed[leg]=linear(stages[leg],p)
                expr[j]=old
                check(changed[leg]!=maps[leg])
                try:
                    observed=contract(form(changed),p,d)
                except ValueError:
                    observed=None
                check(observed!=target)
                count+=1
    return count,syntax

def audit(path):
    head,stages=circuit(path)
    p,r,d=head[-3:]
    maps=[linear(st,p) for st in stages]
    rows=form(maps)
    verify(head,rows)
    costs=[len(g) for w,g,t in stages]
    if path.stem.startswith('rect'):
        key=path.stem[4:]+'_'
        orig,old=json_maps(next(Path('seeds/rectangles').glob(key+'*.json')),head)
        exported,new=json_maps(next(Path('peer_contributions/rectangles').rglob(key+'*.json')),head)
        check(orig==maps==exported and old>new==sum(costs))
    factors,signs=mutate_factors(head,rows)
    edited,syntax=mutate_wires(head,stages,maps)
    peak=max(abs(x) for term in rows for side in term for x in side.values())
    print(path.stem,r,*costs,sum(costs),peak,d,factors,signs,edited,syntax,flush=True)

def main():
    seeds=sorted(Path('seeds').glob('*.fac'))
    for path in seeds:
        verify(*read_factor(path))
    print(len(seeds),'input factorizations passed')
    print('name products left right output sums peak divisor factor_edits factor_signs wire_edits binary_signs')
    for path in sorted(Path('circuits').glob('*.slp')):
        audit(path)

def intermediates():
    check(len(sys.argv)==4)
    for folder,expected in zip(sys.argv[2:],(24,9)):
        paths=sorted(Path(folder).glob('*.slp'))
        check(len(paths)==expected)
        for path in paths:
            head,stages=circuit(path)
            verify(head,form([linear(stage,head[4]) for stage in stages]))
    print("33 intermediate schedules verified")

if __name__=='__main__':
    if sys.argv[1:2]==['--intermediates']:
        intermediates()
    else:
        check(len(sys.argv)==1)
        main()
