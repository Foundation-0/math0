"""Emit proposed lower potentials. Paths.lean checks every edge in the kernel."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
data = json.loads((ROOT.parent/'certificate.json').read_text())
out = ['import Paths','namespace Peel','set_option maxRecDepth 6000','set_option maxHeartbeats 16000000']

def horner(p):
    return sum(v*269**j*250**(22-j) for j,v in enumerate(p))

def add(u,v):
    return [a+b for a,b in zip(u+[0]*max(len(v)-len(u),0),v+[0]*max(len(u)-len(v),0))]

def table_name(i,b):
    return 'T'+str(i)+('b'+str(b) if i>=10 else '')

for b in (9,10):
    old={(0,0):[]}
    for k in range(b+6):
        cur={}
        for (y,z),chain in old.items():
            for x in ([0,2] if k<b else range(4)):
                new=[0]+chain
                for f,v in zip([x,x-y,x-z,x-y-z,x-y+z,x+y-z],data['weights']):
                    if not f:
                        new=add(new,v)
                if (x,y) not in cur or horner(cur[x,y])>horner(new):
                    cur[x,y]=new
        if b==9 or k>=9:
            rows=[(x,y,p) for (x,y),p in cur.items()]
            out.append(f'def {table_name(k+1,b)} : Table := {rows}')
        old=cur
for b,j,p in data['phases']:
    suffix=str(b)+'_'+str(j)
    ts=','.join(table_name(i,b) for i in range(1,j+1))
    out.append(f'''def P{suffix} : Poly := {p}
theorem path{suffix} {{q s : ℝ}} (l : 1075 ≤ 1000*q) (u : 1000*q ≤ 1077)
    (tr : Trace q (phases {b} {j-b}) 0 0 0 s) : ev q P{suffix} ≤ s :=
  start [{ts}] (by decide +kernel) l u tr
''')
out.append('end Peel')
(ROOT/'Tables.lean').write_text('\n'.join(out)+'\n')
