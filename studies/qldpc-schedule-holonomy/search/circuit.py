"""Independent check of the Lean witnesses: build each lifted code, run the CNOT circuit on GF(2) Pauli frames,
compare with the parity rule, and compute [[n,k,d]]."""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from params import codepar_rows
def run(name,edges,sched,D):
    """edges: list of (kind,check,qubit); circuit: X-ancilla->data and data->Z-ancilla CNOTs by round."""
    xs=sorted({c for k,c,q in edges if k=='X'}); zs=sorted({c for k,c,q in edges if k=='Z'}); qs=sorted({q for _,_,q in edges})
    for r in range(D):
        busy=[v for (k,c,q),t in zip(edges,sched) if t==r for v in ((k,c),('Q',q))]
        if len(busy)!=len(set(busy)): raise AssertionError('collision')
    if not max(sched)<D: raise AssertionError('schedule round out of range')
    bad=0
    for x in xs:                    # X on ancilla x at the start; propagate through the circuit
        fr={('X',x)}
        for r in range(D):
            new=[]
            for (k,c,q),t in zip(edges,sched):
                if t==r:
                    ctl,tgt=((k,c),('Q',q)) if k=='X' else (('Q',q),(k,c))
                    if ctl in fr: new.append(tgt)
            for v in new: fr^={v}
        for z in zs:
            pred=sum(1 for (e,te) in zip(edges,sched) for (f,tf) in zip(edges,sched) if e[0]=='X' and f[0]=='Z' and e[1]==x and f[1]==z and e[2]==f[2] and te<tf)%2
            if pred!=((('Z',z) in fr)*1): raise AssertionError('parity mismatch')
            bad+=pred
    hx=[sum(1<<qs.index(q) for q in {q for k,c,q in edges if k=='X' and c==x}) for x in xs]
    hz=[sum(1<<qs.index(q) for q in {q for k,c,q in edges if k=='Z' and c==z}) for z in zs]
    orth=all(bin(a&b).count('1')%2==0 for a in hx for b in hz)
    print(f'{name}: [[n,k,d]]={codepar_rows(len(qs),hx,hz)} CSS={orth} depth={D} contaminated X/Z pairs={bad}/{len(xs)*len(zs)}')
def lift(base,volt,add,G): return [(k,(c,g),(q,add(g,v))) for (k,c,q),v in zip(base,volt) for g in G]
def pull(s,G): return [t for t in s for g in G]
z=lambda n:(lambda a,b:(a+b)%n)
B4=[('X',0,i) for i in range(4)]+[('Z',0,i) for i in range(4)]
for nm,s in(('B four-qubit bad',[0,1,2,3,1,0,3,2]),('B four-qubit good',[0,1,2,3,2,3,0,1])):
    run(nm+' base',B4,s,4); run(nm+' lift',lift(B4,[0]*6+[1]*2,z(2),range(2)),pull(s,range(2)),4)
B1=[('X',0,0),('X',0,0),('Z',0,0),('Z',0,0)]; run('B one-qubit lift',lift(B1,[0,1,0,1],z(2),range(2)),pull([0,3,1,2],range(2)),4)
B2=[('X',0,q) for q in(0,1,1)]+[('Z',0,q) for q in (0,0,1)]; run('B two-qubit lift',lift(B2,[0,0,1,0,1,0],z(2),range(2)),pull([0,1,2,1,2,0],range(2)),3)
w=2; T=[('X' if k else 'Z',0,r) for k in(1,0) for r in(1,0) for s in range(w)]; L=[(k,r,s) for k in(1,0) for r in(1,0) for s in range(w)]
zipS=[2*s+(0 if k else 1)+(0 if r else 1) for k,r,s in L]; blk=[s if k==r else w+s for k,r,s in L]
for N in (4,5):
    v=[s%N if k else (-w*s)%N for k,r,s in L]
    run(f'D twin w=2 Z{N} depth-4 base schedule',lift(T,v,z(N),range(N)),pull(blk,range(N)),4)
    run(f'D twin w=2 Z{N} depth-5 zip',lift(T,v,z(N),range(N)),pull(zipS,range(N)),5)
V=list(itertools.product(range(2),repeat=2)); va=lambda a,b:((a[0]+b[0])%2,(a[1]+b[1])%2)
vv=[(s,0) if k else (0,s) for k,r,s in L]; E=lift(T,vv,va,V)
c=lambda g:g[0]==g[1]
S=[(0 if c(va(g,v))==bool(k) else 2)+(0 if bool(r)==(s==0) else 1) for (k,r,s),v in zip(L,vv) for g in V]
run('D twin w=2 Z2xZ2 colouring schedule',E,S,4)
