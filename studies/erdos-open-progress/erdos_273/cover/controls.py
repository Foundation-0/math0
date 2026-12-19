"""Negative controls for the extension-row checker, with required failure reasons."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from math import isqrt
here=Path(__file__).resolve().parent
exe=here/'audit'
with (here/'big.rows').open() as src:
    first=[tuple(map(int,next(src).split())) for _ in range(18)]
def records(lst):
    return ''.join(f'{p} {d} {a}\n' for p,d,a in lst)
cases=[]
for i,(p,d,a) in enumerate(first[:10]):
    cases.append(('duplicate',records(first[:i+1]+[(p,d,(a+1)%d)]),'divisor or duplicate'))
    cases.append(('residue',records(first[:i]+[(p,d,d+i)]),'divisor or duplicate'))
for v in range(5000,5020,2):
    cases.append(('factor',records([(v,2,0)]),'prime order'))
composites=[d for d in range(2,4681,2) if 4680%d==0 and
            any((5003*d+1)%k==0 for k in range(2,isqrt(5003*d+1)+1))]
for d in composites[:10]:
    cases.append(('successor',records([(5003,d,0)]),'row shape or successor'))
if len(cases)!=40:raise ValueError('case generation')
with TemporaryDirectory(dir=here.parent) as tmp:
    cwd=Path(tmp)
    (cwd/'project.dat').symlink_to(here/'project.dat')
    for i,(label,text,reason) in enumerate(cases,1):
        (cwd/'big.rows').write_text(text)
        result=run([exe],cwd=cwd,text=True,capture_output=True)
        if result.returncode!=1 or result.stderr!='REJECT '+reason+'\n':
            raise ValueError((i,label,result))
        print(i,label,'rejected')
print('PASS',len(cases))
