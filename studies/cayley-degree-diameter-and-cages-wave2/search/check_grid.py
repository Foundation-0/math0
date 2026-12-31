"""Check table alignment, the second pass and sampled exact deficits."""
from collections import Counter
import csv,json
from pathlib import Path
folder=Path(__file__).resolve().parent
data=json.loads((folder.parent/'sources/tables.json').read_text())
grid=list(csv.DictReader((folder/'allcells.csv').read_text().splitlines()))
review=(folder/'allcells.review').read_text().splitlines()
resolved=(folder/'resolved.csv').read_text().splitlines()

def check(ok):
    if not ok:raise ValueError('grid mismatch')

totals=Counter()
expected=Counter()
keys=set()
for t in grid:
    kind=t['class']
    directed=kind.startswith('D')
    d,D,floor,moore,groups,full,partial,deferred,best=map(int,list(t.values())[1:])
    table={'DG':'General_Digraphs','DV':'Vertex_Symmetric_Digraphs','UC':'Cayley_Graphs','UG':'General_Graphs'}[kind]
    T=data[table]['tables'][0]
    order=int(next(r for r in T if r[0]==str(d))[D-1].replace(' ',''))
    if kind=='DV':order=max(order,{(3,6):360,(3,4):72,(4,3):72}.get((d,D),0))
    check(order==floor and 2<=D<=10 and (2<=d<=10 if directed else 3<=d<=14))
    check(moore==1+sum(d*(d-1+directed)**i for i in range(D)))
    check((full+partial+deferred>0)==(floor<moore-directed))
    check((not full and best==-1) or (full and best>0))
    keys.add((kind,d,D))
    expected[kind,d,D]=deferred
    totals[kind]+=full+partial+deferred
check(len(keys)==len(grid)==378)
check(len(review)==len(resolved)==sum(expected.values()))
sample=0
for i,(line,receipt) in enumerate(zip(review,resolved),1):
    code,*fields=line.split()
    d,D,flag,a,b,c,r,s,*labels=map(int,fields)
    n=a*b*c
    expected[code,d,D]-=1
    *prefix,miss=receipt.split(',')
    check(prefix==[str(i),code,str(d),str(D),str(n)] and int(miss)>0)
    check(flag==-2 and len(labels)==len(set(labels))==d and all(0<x<n for x in labels))
    check(pow(r,b,a)==1 and pow(s,b,c)==1%c)
    # Compare against a separate scalar BFS where practical.
    gens=[(x//(b*c),x//b%c,x%b) for x in labels]
    if code[0]=='U':
        for u,v,j in gens:check(((-u*pow(r,-j,a))%a,(-v*pow(s,-j,c))%c,-j%b) in gens)
    if n<120000:
        seen={(0,0,0)}
        front=seen
        for _ in range(D):
            z={((x+pow(r,h,a)*u)%a,(y+pow(s,h,c)*v)%c,(h+j)%b)
               for x,y,h in front for u,v,j in gens}
            front=z-seen
            seen.update(front)
        check(n-len(seen)==int(miss))
        sample+=1
check(all(x==0 for x in expected.values()))
print('Grid',len(grid),'rows,',sum(totals.values()),'trials,',len(resolved),'second-pass deficits,',sample,'scalar cross-checks')
