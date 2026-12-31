"""Circuit columns, projected search input, and lifting of small logicals."""
import json,sys,collections,subprocess,hashlib
from pathlib import Path
def mask(row):
    return sum(1<<j for j in row)
def bits(x):
    while x:
        yield (x&-x).bit_length()-1
        x&=x-1
def reduced(x,table):
    for b,v in table.items():
        if x>>b&1:x^=v
    return x
def basis(rows):
    B={}
    for x in rows:
        y=reduced(x,B)
        if y:B[y.bit_length()-1]=y
    return B
def shifts(n,p,q,g):
    if n==160 and p==16:return q//p*p+((q//2+g//2)%8)*2+((q^g)&1)
    if p==72:return q//72*72+6*((q//6+g//6)%12)+(q+g)%6
    return q//p*p+(q+g)%p
def read(slug,file=None):
    c=json.loads(Path('results/codes/'+slug+'.json').read_text())
    t=json.loads(Path(file or 'results/schedules/'+slug+'.json').read_text())
    return c,t['ticks'],t.get('lift',72)
def sector(c,ticks,p,side,static=False):
    n=c['n'];x=c['hx'];z=c['hz'];xerr=side=='X'
    H,S=(z,x) if xerr else (x,z)
    offset=n if xerr else n+len(x)
    opp=n+len(x) if xerr else n
    B=basis(map(mask,S))
    # Linear labels from an extended basis of the ambient space.
    quotient={}
    for i in range(n):
        v=reduced(1<<i,B)
        if v:
            b=v.bit_length()-1
            B[b]=v
            quotient[b]=1<<len(quotient)
    # Factor out syndrome coordinates from the quotient.
    piv={};num=0;Q=[]
    sy=[sum((1<<j) for j,h in enumerate(H) if q in h) for q in range(n)]
    def proj(a):
        l=0
        for i,b in B.items():
            if a>>i&1:
                a^=b
                l^=quotient.get(i,0)
        return l
    def elim(a,l):
        for b,(v,w) in piv.items():
            if a>>b&1:a^=v;l^=w
        return a,l
    for j,s in enumerate(sy):
        a,l=elim(s,proj(1<<j))
        if a:piv[a.bit_length()-1]=a,l
    lb=basis(elim(s,proj(1<<j))[1] for j,s in enumerate(sy))
    if len(lb)!=c['k']:raise ValueError('bad k')
    for j,s in enumerate(sy):
        l=elim(s,proj(1<<j))[1]
        Q.append(sum(((l>>b)&1)<<i for i,b in enumerate(lb)))
    def pair(a):
        l=s=0
        for q in bits(a):l^=Q[q];s^=sy[q]
        return s,l
    groups=[]
    for q in range(0,n,p):groups.append([1<<j for j in range(q,q+p)])
    T=[{} for _ in (x+z)]
    for t,g in enumerate(ticks,1):
        for a,b in g:T[max(a,b)-n][min(a,b)]=t
    if not static:
        for i in range(0,len(S),p):
            order=sorted(S[i],key=T[offset-n+i].get)
            for k in range(2,len(order)-1):
                a=order[:k] if 2*k<=len(order) else order[k:]
                groups.append([mask(shifts(n,p,q,g) for q in a) for g in range(p)])
    cols=[];seen=set()
    for i,g in enumerate(groups):
        for a in g:
            s,l=pair(a)
            if s and s not in seen:
                cols.append((i,s,l,a));seen.add(s)
            elif (s,l)!=(0,0) and not any(ss==s and ll==l for _,ss,ll,_ in cols):
                raise ValueError('unexpected short logical')
    return cols,pair,T
def run(cols,cap,stop=1):
    s=f'{len(cols)} 128 {cap} {stop}\n'+''.join(f'{i} {a%2**64} {a>>64} {l}\n' for i,a,l,_ in cols)
    r=subprocess.run(['work/search'],input=s,capture_output=True,text=True,check=True)
    return [list(map(int,line.split()))[1:] for line in r.stdout.splitlines()],r.stderr.strip()
if __name__=='__main__':
    slug,fn,lo,hi=sys.argv[1:5]
    c,t,p=read(slug,None if fn=='-' else fn)
    for side in 'XZ':
        cols,pair,T=sector(c,t,p,side,'static' in sys.argv)
        for cap in range(int(lo),int(hi)+1):
            v,s=run(cols,cap)
            print(slug,fn,side,len(cols),cap,s or 'hit',v[:1],flush=True)
            if v:
                if 'static' in sys.argv:print([cols[j][3].bit_length()-1 for j in v[0]])
                break
