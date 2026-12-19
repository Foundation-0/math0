"""Harness only. Each checker takes its own independent copy of each claim."""
import copy
import json
from pathlib import Path
import runpy

base = Path(__file__).parent
cert=json.loads((base/"certificate.json").read_text())
a=runpy.run_path(str(base/"quotient.py"))["verify"]
b=runpy.run_path(str(base/"walkcheck.py"))["run"]
good=a(copy.deepcopy(cert))
if good!=b(copy.deepcopy(cert)):
    raise RuntimeError("positive parity")
print(good)
def reject(name,case):
    for fn in (a,b):
        try:
            fn(copy.deepcopy(case))
        except ValueError:
            continue
        raise RuntimeError("accepted " + name)

n,jumps,cap=cert["blocks"][2]
extra=[x for x in range(1,46) if x not in jumps]
for x in extra:
    C=copy.deepcopy(cert)
    C['blocks'][2][1]=sorted(jumps+[x])
    reject('extra distance '+str(x), C)
for key in ('minors','polynomial'):
    for j in range(len(cert[key])):
        C=copy.deepcopy(cert)
        C[key][j]+=1
        reject(key+str(j),C)
C=copy.deepcopy(cert)
C['blocks'][1][2]=1
reject("false pentagon bound",C)
C=copy.deepcopy(cert)
C['blocks']=C['blocks'][:2]
reject("insufficient comparison blocks",C)
print("rejected by both",len(extra),"graph changes, 13 spectral changes, 2 invalid bounds")
