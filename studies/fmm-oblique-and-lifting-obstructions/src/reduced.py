"""Read or write a reduced integer entry with transposed output order."""
import json
from pathlib import Path
import sys

def decode(path,dest):
    obj=json.loads(path.read_text())
    m,k,n=obj['n']
    r=obj['m']
    with dest.open('w') as f:
        print(m,k,n,0,0,r,1,1,file=f)
        for side,w in zip('uvw',(m*k,k*n,r)):
            gates=[]
            wires=list(range(1,w+1))
            def add(e):
                terms=[wires[l['index']]*l['value'] for l in e]
                a=terms[0]
                for b in terms[1:]:
                    gates.append((a,b,1))
                    a=w+len(gates)
                return a
            for expr in obj[side+'_fresh']:
                wires.append(add(expr))
            taps=[add(e) for e in obj[side]]
            if side=='w':
                taps=[taps[j*m+i] for i in range(m) for j in range(n)]
            print(len(gates),file=f)
            for g in gates:
                print(*g,file=f)
            print(*taps,file=f)

def encode(path,folder):
    lines=iter(path.read_text().splitlines())
    def line():
        return list(map(int,next(lines).split()))
    m,k,n,s,p,r,scale,d=line()
    if not (not s and not p and scale==d==1): raise ValueError('expected reduced integer format')
    obj={'n':[m,k,n],'m':r,'z2':False,'complexity':{}}
    def entry(t):
        return {'index':abs(t)-1,'value':1 if t>0 else -1}
    total=0
    naive=0
    for letter,N in zip('uvw',(m*k,k*n,r)):
        values=[{j:1} for j in range(N)]
        count,=line()
        total+=count
        fresh=[]
        for _ in range(count):
            a,b,den=line()
            if den!=1: raise ValueError('non-unit divisor')
            e=[entry(a),entry(b)]
            fresh.append(e)
            col={}
            for node in e:
                for j,x in values[node['index']].items():
                    col[j]=col.get(j,0)+x*node['value']
            values.append({j:x for j,x in col.items() if x})
        taps=line()
        if letter=='w':
            taps=[taps[i*n+j] for j in range(n) for i in range(m)]
        obj[letter+'_fresh']=fresh
        obj[letter]=[[entry(t)] for t in taps]
        naive+=sum(len(values[abs(t)-1])-1 for t in taps)
    obj['complexity']={'naive':naive,'reduced':total}
    name=f'{m}x{k}x{n}_m{r}_cr{total}_cn{naive}_ZT_reduced.json'
    out=folder/name
    with out.open('w') as f:
        print('{',file=f)
        for j,(key,v) in enumerate(obj.items()):
            if key[0] in 'uvw':
                text='[\n'+',\n'.join('        '+json.dumps(row) for row in v)+'\n    ]'
            else:
                text=json.dumps(v)
            print('    '+json.dumps(key)+': '+text+(',' if j<len(obj)-1 else ''),file=f)
        print('}',file=f)
    return out

if __name__=='__main__':
    mode=sys.argv[1]
    folder=Path(sys.argv[2])
    for path in sorted(Path(p) for p in sys.argv[3:]):
        if mode=='decode':
            decode(path,folder/(path.stem.split('_')[0]+'.slp'))
        elif mode=='encode':
            encode(path,folder)
        else:
            raise ValueError('expected decode or encode')
