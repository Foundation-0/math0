"""Independently link Lean stack machine to U,V,W, including product order."""
import re
from pathlib import Path

source = Path("lean/Astra.lean").read_text()
gates = re.findall(r'\((add|sub|mul),(\d+),(\d+)\)',source)
assert len(gates)==27
outs = list(map(int,re.search(r'def outputs .*⟨(.*)⟩',source)[1].split(',')))
def unit(i):
    return [int(i==j) for j in range(8)]
stack = [unit(i) for i in reversed(range(8))]
p = 0
u,v = [],[]
for op,l,r in gates:
    a,b = stack[int(l)],stack[int(r)]
    if op == 'mul':
        assert a[4:]==b[:4]==[0]*4
        u.append(a[:4])
        v.append(b[4:])
        z = unit(p)
        p += 1
    else:
        z = [i+j if op=='add' else i-j for i,j in zip(a,b)]
    stack.insert(0,z)
w = [stack[i] for i in outs]
for name,mat in zip("UVW",[zip(*u),zip(*v),w]):
    rows = Path("certificates",name+".txt").read_text().splitlines()
    assert [list(map(int,x.split())) for x in rows] == [list(row) for row in mat]
print("Lean program to factor files: 96/96 matching coefficients")
for label,block in [('u',u),('v',v),('w',zip(*w))]:
    masks=[sum((x%2)<<i for i,x in enumerate(column)) for column in block]
    match=re.search(r'def '+label+r'Mask : List Nat := \[([0-9,]+)\]',source)
    if not match or masks != list(map(int,match[1].split(','))):
        raise ValueError(label+" masks do not match the certified program")
print("Lean lower-bound masks: 24/24 matching columns")
