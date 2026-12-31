"""Standalone checker with exact scalars and no generator or search imports."""
import json
import sys
from pathlib import Path
from fractions import Fraction
from math import lcm

BASE=Path(__file__).resolve().parent
QUADRATIC={'sym2','gram','square'}
FIELDS={'ZT':0,'Z':0,'Q':0,'F2':2,'F3':3}
class Invalid(ValueError):
    pass

def check(ok,reason):
    if not ok:raise Invalid(reason)

def unique(pairs):
    result={}
    for k,v in pairs:
        check(k not in result,'duplicate key')
        result[k]=v
    return result

def forbid(x):
    raise Invalid('nonintegral JSON number')

def read(path):
    return json.loads(path.read_bytes(),object_pairs_hook=unique,parse_float=forbid,parse_constant=forbid)

def number(x):
    if type(x) is int:return x
    check(type(x) is str and '/' in x,'expected exact scalar')
    a=Fraction(x)
    check(str(a)==x and a.denominator>1,'noncanonical fraction')
    return a

def nat(x):
    return type(x) is int and x>=0

def target(kind,shape):
    """Build the target by enumerating paths of scalar matrix units."""
    check(type(shape) is list and all(nat(x) and x>0 for x in shape),'dimensions')
    if kind=='sum':
        check(len(shape)==6,'direct sum dimensions')
        left,a=target('mm',shape[:3])
        right,b=target('mm',shape[3:])
        x,y,z=left
        for (i,j,k),c in b.items():a[x+i,y+j,z+k]=c
        return tuple(v+w for v,w in zip(left,right)),a
    check(len(shape)==(3 if kind=='mm' else 1),'shape length')
    ans={}
    def emit(i,j,k,v=1):
        if kind in QUADRATIC and j<i:i,j=j,i
        key=i,j,k
        ans[key]=ans.get(key,0)+v
    if kind=='mm':
        a,b,c=shape
        for i in range(a):
            for j in range(b):
                for k in range(c):emit(i*b+j,j*c+k,i*c+k)
        return (a*b,b*c,a*c),ans
    n=shape[0]
    cells=[(i,j) for i in range(n) for j in range(n)]
    up={a:i for i,a in enumerate(x for x in cells if x[0]<=x[1])}
    low={a:i for i,a in enumerate(x for x in cells if x[0]>=x[1])}
    strict={a:i for i,a in enumerate(x for x in cells if x[0]<x[1])}
    if kind in ('complex','quaternion'):
        d=2 if kind=='complex' else 4
        table=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
        for i,k in cells:
            for j in range(n):
                for a in range(d):
                    for b in range(d):
                        c=table[a][b]
                        emit((i*n+j)*d+a,(j*n+k)*d+b,(i*n+k)*d+abs(c)-1,1 if c>0 else -1)
        return (n*n*d,)*3,ans
    for i,k in cells:
        for j in range(n):
            if kind=='tri':
                if i<=j<=k:emit(up[i,j],up[j,k],up[i,k])
            elif kind=='block':
                if i//2<=j//2<=k//2:emit(i*n+j,j*n+k,i*n+k)
            elif kind=='skew':
                if i!=j and j!=k:
                    emit(strict[min(i,j),max(i,j)],strict[min(j,k),max(j,k)],i*n+k,
                         (1 if i<j else -1)*(1 if j<k else -1))
            elif kind=='causal':
                if k<=i:emit(i*n+j,k*n+j,low[i,k])
            elif kind in ('gram','gram_ab'):
                if i<=k:emit(i*n+j,k*n+j,up[i,k])
            elif kind in ('square','upper_ab'):
                if i<=k:emit(i*n+j,j*n+k,up[i,k])
            elif kind in ('sym2','sym_ab'):
                if i<=k:emit(up[min(i,j),max(i,j)],up[min(j,k),max(j,k)],up[i,k])
            else:raise Invalid('unknown target')
    m=len(strict) if kind=='skew' else len(up) if kind in ('sym2','tri','sym_ab') else n*n
    return (m,m,n*n if kind in ('skew','block') else len(up)),ans

def tensor(t,dims,expected,mod,quad):
    # A single common integer denominator per mode. Absent entries start at zero.
    a,b,c=dims
    den=[lcm(*(x.denominator for row in t for x in row[h])) for h in range(3)]
    scale=den[0]*den[1]*den[2]
    data=[0]*(a*b*c)
    for (i,j,k),x in expected.items():data[(i*b+j)*c+k]-=scale*x
    for row in t:
        u,v,w=([(i,x.numerator*(factor//x.denominator)) for i,x in enumerate(vec) if x]
               for vec,factor in zip(row,den))
        for i,x in u:
            for j,y in v:
                off=(j*b+i if quad and j<i else i*b+j)*c
                z=x*y
                for k,q in w:data[off+k]+=z*q
    for p,x in enumerate(data):
        if (x%mod if mod else x):
            raise Invalid(f'coefficient mismatch at {(p//(b*c),p//c%b,p%c)}')
    return (a*(a+1)//2 if quad else a*b)*c

def reference(index,limit):
    check(nat(index) and index<limit,'circuit reference')

def linear(stage,n,rows,mod,field,cache=None):
    """Evaluate at all formal input variables simultaneously, including fanout."""
    check(type(stage) is dict and set(stage)=={'g','o'},'circuit fields')
    gates,outputs=stage['g'],stage['o']
    check(type(gates) is list and type(outputs) is list and len(outputs)==len(rows),'circuit length')
    pool=[{i:1} for i in range(n)]
    scales=0
    def edge(v,index,allow_zero=False):
        nonlocal scales
        z=number(v)
        reference(index,len(pool))
        check(allow_zero or z!=0,'empty summand')
        if field in ('ZT','F2','F3'):check(z in (0,-1,1),'illegal scaling')
        if field=='Z':check(type(z) is int,'noninteger edge')
        if abs(z) not in (0,1):scales+=1
        return z,pool[index]
    for g in gates:
        check(type(g) is list and len(g)==4,'gate arity')
        a,x=edge(*g[:2])
        b,y=edge(*g[2:])
        accum={k:a*v for k,v in x.items()}
        for k,v in y.items():accum[k]=accum.get(k,0)+b*v
        if mod:accum={k:v%mod for k,v in accum.items()}
        pool.append({k:v for k,v in accum.items() if v})
    for out,goal in zip(outputs,rows):
        check(type(out) is list and len(out)==2,'wire arity')
        a,x=edge(*out,allow_zero=True)
        actual={k:(a*v%mod if mod else a*v) for k,v in x.items()} if a else {}
        want={k:(v%mod if mod else v) for k,v in enumerate(goal) if v}
        check(actual==want,'circuit computes different linear form')
        if cache is not None:cache.append(actual)
    return len(gates),scales

def verify(s,cache=None):
    check(type(s) is dict and set(s)=={'kind','shape','field','rank','nnz','naive','adds','scales',
                                        'height','source','terms','circuits'},'schema')
    check(type(s['source']) is str and type(s['kind']) is str and type(s['field']) is str,'metadata')
    field=s['field']
    check(field in FIELDS,'unknown field')
    mod=FIELDS[field]
    for key in ('rank','nnz','naive','scales','height'):check(nat(s[key]),key)
    check(type(s['terms']) is list and len(s['terms'])==s['rank']>0,'rank')
    dims,expected=target(s['kind'],s['shape'])
    t=[]
    vals=set()
    nz=0
    for row in s['terms']:
        check(type(row) is list and len(row)==3,'factor arity')
        factors=[]
        for vec,length in zip(row,dims):
            check(type(vec) is list and len(vec)==length,'vector length')
            v=list(map(number,vec))
            check(any(v),'zero factor')
            vals.update(v)
            nz+=sum(1 for x in v if x)
            factors.append(v)
        t.append(factors)
    if field=='F2':check(vals<={0,1},'binary alphabet')
    elif field in ('ZT','F3'):check(vals<={0,-1,1},'signed alphabet')
    elif field=='Z':check(all(type(x) is int for x in vals),'integrality')
    check(max(max(abs(x.numerator),x.denominator) for x in vals)==s['height'],'height')
    check(nz==s['nnz'],'nonzero count')
    cols=list(zip(*[row[2] for row in t]))
    check(nz-2*len(t)-sum(any(v) for v in cols)==s['naive'],'naive count')
    check(type(s['circuits']) is list and len(s['circuits'])==3,'stages')
    check(type(s['adds']) is list and len(s['adds'])==3 and all(map(nat,s['adds'])),'counts')
    sizes=dims[0],dims[1],len(t)
    goals=([v[0] for v in t],[v[1] for v in t],cols)
    results=[linear(c,n,r,mod,field,cache[i] if cache is not None else None)
             for i,(c,n,r) in enumerate(zip(s['circuits'],sizes,goals))]
    check([a for a,b in results]==s['adds'] and sum(b for a,b in results)==s['scales'],'cost')
    return tensor(t,dims,expected,mod,s['kind'] in QUADRATIC)

if __name__=='__main__':
    paths=list(map(Path,sys.argv[1:])) or sorted((BASE/'results/schemes').glob('*.json'))
    check(paths,'missing schemes')
    for p in paths:
        try:print(p.name,verify(read(p)),'OK')
        except Exception as e:raise Invalid(p.name) from e
