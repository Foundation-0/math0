"""Print each addition and each product in the kernel expression."""
from pathlib import Path
import sys

def emit(path):
    rows=iter(path.read_text().splitlines())
    def read():
        return list(map(int,next(rows).split()))
    m,k,n,s,p,r,scale,d=read()
    if not (scale==1 and (p==0 or d==1)): raise ValueError('bad scale/modulus header')
    a,b=[(m*k,k*n),(10,10),(6,6)][s]
    f=path.stem
    yield f'def {f} (i j : Nat) : List Int :='
    for i,(prefix,base,num) in enumerate(zip('abz',(a,b,r),(r,r,m*n))):
        def wire(t):
            if not (t and (not p or t>0)): raise ValueError('bad wire tap')
            return ('-' if t<0 else '')+prefix+str(abs(t))
        if i!=2:
            for q in range(base):
                yield f'  let {prefix}{q+1} : Int := if {"ij"[i]} == {q} then 1 else 0'
        else:
            for q,(x,y) in enumerate(zip(left,right)):
                yield f'  let z{q+1} : Int := ({x}) * ({y})'
        count,=read()
        for j in range(count):
            x,y,div=read()
            if not (div==1 and max(abs(x),abs(y))<=base+j): raise ValueError('bad product gate')
            op=f'({wire(x)} + ({wire(y)}))'
            yield f'  let {prefix}{base+j+1} : Int := '+op+(' % 2' if p else '')
        taps=[wire(z) for z in read()]
        if len(taps)!=num: raise ValueError('tap count mismatch')
        if i==0:
            left=taps
        elif i==1:
            right=taps
    if next(rows,None) is not None: raise ValueError('trailing lines in identities file')
    yield '  ['+', '.join(taps)+']'
    yield f'theorem {f}_exact : ∀ i j : Nat, i < {a} → j < {b} →'
    yield f'    {f} i j = target {m} {k} {n} {s} {d} i j := by'
    yield '  apply checked'
    yield '  decide +kernel'
    yield f'#print axioms {f}_exact'

output=Path('src/identities.in').read_text()
for src in sorted(Path('circuits').glob('*.slp')):
    if not src.name.startswith('rect'):
        output+='\n'+'\n'.join(emit(src))+'\n'
Path(sys.argv[1]).write_text(output+'\nend Identities\n')
