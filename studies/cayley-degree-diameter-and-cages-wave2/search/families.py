import runpy,sys,json,math
from pathlib import Path
g=runpy.run_path('cosets/groups.py')
Field=g['Field']
def amalgam():
    for name,n,h in g['groups']():
        if n<51000: yield name,n,h
    for name,n,h in g['extras']():
        if n<=10200:yield name,n,h
    for q in (3,4,5,7,8,9,11,13):
        yield f'GL2_{q}',q*(q*q-1)*(q-1),Field(q).sl2(False,True)
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101):
        a=next(r for r in range(1,q) if len({pow(r,x,q) for x in range(q-1)})==q-1)
        yield f'AGL1_{q}',q*(q-1),[[(i+1)%q for i in range(q)],[(i*a)%q for i in range(q)]]
    for p in (2,3,5,7,11,13,17,19):
        yield 'Heis'+str(p),p**3,[[((x+1)%p)*p+y for x in range(p) for y in range(p)],[x*p+(x+y)%p for x in range(p) for y in range(p)]]
    for i in (2,3,4):
        for p in (2,3,5,7):
            def point(x,delta):
                v=[x//p**j%p for j in range(i)]
                if delta==0:v[0]=(v[0]+1)%p
                elif delta==1:v[0]=(v[0]+v[1])%p
                else:v=v[1:]+v[:1]
                return sum(a*p**b for b,a in enumerate(v))
            n=p**i*math.prod(p**i-p**j for j in range(i))//(p-1)*(1 if i%2 else math.gcd(2,p-1))
            if n<=48000:yield f'Transvection{i}_{p}',n,[[point(x,r) for x in range(p**i)] for r in range(3)]
def extra():
    for name,n,h in amalgam():
        if 'x' in name or 'wr' in name:continue
        for m in range(2,26):
            if any(a<n*m<=b for a,b in [(1152,1260),(1378,1480),(2184,2300),(6072,6450),(12180,13460),(14400,14999),(42309,46100)]):
                yield name+'xC'+str(m),n*m,g['direct'](h,g['cyclic'](m))
def emit(name,n,h):
    print(name,n,len(h),len(h[0]))
    for p in h:
        if sorted(p)!=list(range(len(p))):raise ValueError(name)
        print(*p)
if __name__=='__main__':
    data=json.loads(Path('sources/tables.json').read_text())
    for title in ('Vertex_Symmetric_Digraphs','Cayley_Graphs'):
        rows=data[title]['tables'][0][1:]
        for r in rows[:9 if title.startswith('Vertex') else 12]:
            print(*[int(x.replace(' ','')) for x in r[1:10]])
    for name,n,h in (extra() if sys.argv[1]=='extra' else amalgam()):
        if len(sys.argv)<3 or name in sys.argv[2:]:emit(name,n,h)
