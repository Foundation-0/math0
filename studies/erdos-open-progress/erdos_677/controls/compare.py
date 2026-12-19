"""Check values before comparing rejection decisions."""
from pathlib import Path
import subprocess
import sys
from hashlib import sha256

known = [(4,3,13,2,210),(3,4,19,2,420),(8,4,43,2,1980),
         (153,3,1363,2,1861860),(0,7,19,2,420),(1,6,19,2,420),(2,5,19,2,420),
         (4,5,5,5,2520),(3,6,4,6,2520)]
cases = [r[:4] for r in known]
cases += [(-1,1,0,1),(0,0,1,0),(1,-2,2,-2),(2,1,-1,1),(1,3,1,3),(2,1,0,1)]
cases += [(0,k,k,k) for k in range(1,26)]
cases += [(k*k,k,k*k+3*k,k) for k in range(8,24)]
if len(set(cases)) != 56:
    raise RuntimeError("bad control count")
def invoke(file,flags,records):
    inp = ''.join(' '.join(map(str,case))+'\n' for case in records).encode()
    program = Path(__file__).with_name(file)
    return subprocess.run([sys.executable,'-B',*flags,program],input=inp,
                          stdout=subprocess.PIPE,check=True).stdout

small = [(n,k,m,k) for k in range(1,21) for m in range(k,151) for n in range(m-k+1)]
ref = None
for flags in ([],['-O'],['-I','-OO']):
    a = invoke('direct.py',flags,cases)
    b = invoke('factors.py',flags,cases)
    if a!=b or (ref is not None and a!=ref):
        raise RuntimeError("control disagreement")
    ref = a
    rows = a.decode().splitlines()
    if len(rows)!=len(cases) or any(t.split()[-1] not in ('invalid','reject') for t in rows):
        raise RuntimeError("bad verdict")
    for i,r in enumerate(known):
        if rows[i] != f'{r[4]} {r[4]} reject':
            raise RuntimeError("missed numerical equality")
    if rows[9:13]!=['invalid']*4 or rows[13].split()[-1]!='reject':
        raise RuntimeError("domain error")
    print(' '.join(flags) or 'ordinary', 'rejected=56/56', 'numeric_equalities=9/9',sha256(a).hexdigest())
a = invoke('direct.py',[],small)
b = invoke('factors.py',[],small)
if a!=b or a.count(b' reject\n')!=len(small):
    raise RuntimeError("small range mismatch")
print("pairs",len(small),"exact value parity PASS",sha256(a).hexdigest())
