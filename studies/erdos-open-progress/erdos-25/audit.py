"""Check outputs for exact parity, independent field mutations and implementation hygiene."""
import ast
from pathlib import Path
import json

for fn in ('oracle_a.py','oracle_b.py','cases.py','audit.py'):
    for node in ast.walk(ast.parse(Path(fn).read_text())):
        if isinstance(node, (ast.Assert, ast.Div)):
            raise ValueError((fn,node))
        if isinstance(node,ast.Constant) and type(node.value).__name__ in ('float','complex'):
            raise ValueError((fn,node))
        if isinstance(node,ast.Name) and node.id in ('float','complex','eval','exec'):
            raise ValueError((fn,node))
        if isinstance(node,ast.ImportFrom) and node.module not in ('math','fractions','pathlib','itertools','random'):
            raise ValueError((fn,node))
        if isinstance(node,ast.Import) and any(x.name not in ('sys','json','ast') for x in node.names):
            raise ValueError((fn,node))


def certify(ref, observed):
    if json.dumps(ref)!=json.dumps(observed):
        raise ValueError('wrong exact result')


a,b=(json.loads(Path('run/'+name+'.json').read_text()) for name in ('a','b'))
cases=json.loads(Path('run/input.json').read_text())
if len(a)!=len(cases) or len(b)!=len(a):
    raise ValueError('length')
for x,y in zip(a,b,strict=True):
    certify(x,y)
# Four different coherent examples per column. Corrupt one answer at a time.
count=0
for j in range(8):
    used=set()
    for row,pred,other in zip(cases,a,b,strict=True):
        if not pred[6] or (j!=6 and (pred[j][0]==0 or tuple(pred[j]) in used)):
            continue
        key=tuple(pred[j]) if j!=6 else str(row)
        used.add(key)
        mutant=list(other)
        mutant[j]=False if j==6 else [other[j][0]+1,other[j][1]]
        try:
            certify(pred,mutant)
        except ValueError:
            count+=1
        else:
            raise ValueError('missed mutation')
        if len(used)==4:
            break
if count!=32:
    raise ValueError('missing controls')
print('validated',len(cases),'rows,',sum(z[6] for z in a),'coherent; result mutations rejected',count)


def mathematics(outputs):
    # Each deliberately wrong value implements a different mathematical error.
    from fractions import Fraction
    def value(row, col):
        return Fraction(*row[col])
    nbad=0
    for i,p in enumerate([2,3,5,7,11,13]):
        r=outputs[len(outputs)-36+6*i:len(outputs)-30+6*i]
        if len(r)!=6:
            raise ValueError('missing adversarial examples')
        tests=[
          (value(r[0],2),0,Fraction(1,p)), # late activation
          (value(r[1],2),Fraction(1,p-1),0), # early activation
          (value(r[2],0),1-(1-Fraction(1,p))*(1-Fraction(1,2*p)),Fraction(1,p)),
          (r[3][6],True,False), # disjoint nested moduli, incompatible phases
          (value(r[4],7),value(r[4],0)-value(r[4],1),Fraction(1,2*p+1)),
          (value(r[5],4),value(r[5],2),Fraction(1,p)) # t=2 beyond cap
        ]
        for actual,wrong,right in tests:
            if actual==wrong or actual!=right:
                raise ValueError(('failed negative control',p,actual,wrong,right))
            nbad+=1
    return nbad


if mathematics(a)!=36 or mathematics(b)!=36:
    raise ValueError('missing mathematical negatives')
print('36/36 mathematical negatives rejected separately by each output')
