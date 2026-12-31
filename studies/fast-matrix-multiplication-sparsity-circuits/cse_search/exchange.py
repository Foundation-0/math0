"""Recover shorter signed addition graphs for fixed linear maps.

From project root, pass the pinned public checkout as argument or put it at
.work/fmm. The hashes below identify the two improved inputs. Each original
circuit is converted to binary gates with signed edges and free fanout.

The search removes one form or exchanges two intermediate forms for one.
Reachability uses addition and subtraction among candidate forms, up to
global sign. Recovering the resulting gate sequence discards dead forms.

For n inputs, m outputs and g binary gates with no unused wires, reversing
the edges yields 2g+m summands distributed over n+g accumulators. It thus
costs g+m-n additions. This allows exactly the same search in the opposite
orientation. The emitted programs are checked against the original linear
maps using integer vectors before they are written.
"""
from pathlib import Path
import json, itertools, hashlib, sys

def read_stages(fmt, src):
    a,b,c=map(int,fmt.split('x'))
    data=json.loads(src)
    sizes=[a*b,b*c,data['m']]
    stages=[]
    for d,n in zip('uvw',sizes):
        g=[]
        def add(row):
            arg=[(x['value'],x['index']) for x in row]
            f,i=arg[0]
            for h,j in arg[1:]:
                g.append([f,i,h,j])
                f,i=1,n+len(g)-1
            return [f,i]
        fresh=[]
        for r in data[d+'_fresh']+data[d]:
            tmp=[]
            for q in r:
                i,f=q['index'],q['value']
                if i>=n:
                    h,i=fresh[i-n]
                    f*=h
                if f not in (-1,1):raise ValueError(f)
                tmp.append({'value':f,'index':i})
            fresh.append(add(tmp))
        o=fresh[len(data[d+'_fresh']):]
        if d=='w':o=[o[j*a+i] for i in range(a) for j in range(c)]
        stages.append(dict(g=g,o=o))
    return sizes,stages

def transpose(n,s):
    """Propagate signed adjoints backwards, accumulating fanout with binary gates."""
    m=len(s['o'])
    g=[]
    wires=[[] for _ in range(n+len(s['g']))]
    for j,(h,i) in enumerate(s['o']):wires[i].append((h,j))
    def merge(w):
        if not w:raise ValueError('unused wire')
        f,i=w[0]
        for h,j in w[1:]:
            g.append([f,i,h,j])
            f,i=1,m+len(g)-1
        return [f,i]
    for k in reversed(range(len(s['g']))):
        u,x,v,y=s['g'][k]
        f,i=merge(wires[k+n])
        wires[x].append((u*f,i))
        wires[y].append((v*f,i))
    return dict(g=g,o=[merge(w) for w in wires[:n]])

def vectors(n,s):
    # A radix code for candidate lookup only. The final comparison uses full vectors.
    a=[1<<(12*i) for i in range(n)]
    for f,i,h,j in s['g']:
        a.append(f*a[i]+h*a[j])
    outputs=[f*a[i] for f,i in s['o']]
    return a,outputs

def sign(x):
    return -1 if x<0 else 1

class Closure:
    """Reachability in the graph x+y=z of signed forms."""
    def __init__(self,n,values,outputs):
        self.n=n
        self.outputs=outputs
        self.a=list(dict.fromkeys(abs(x) for x in values if x))
        self.idx={x:i for i,x in enumerate(self.a)}
        self.req={self.idx[abs(x)] for x in outputs}
        self.k=len(self.a)
        self.aux=set(range(n,self.k))-self.req
        self.edges=[[] for _ in self.a]
        for i,x in enumerate(self.a):
            for j in range(i):
                y=self.a[j]
                for f in (-1,1):
                    t=x+f*y
                    k=self.idx.get(abs(t))
                    if k is not None:
                        self.edges[i].append((j,k,sign(t),sign(t)*f))
                        self.edges[j].append((i,k,sign(t)*f,sign(t)))
    def grow(self,omit=()):
        g=[]
        live=[None]*self.k
        for i in omit:live[i]=-1
        for i in range(self.n):live[i]=i
        q=list(range(self.n))
        for i in q:
            for j,k,f,h in self.edges[i]:
                if live[k] is not None or live[j] is None or live[j]<0:continue
                g.append((k,i,j,f,h))
                live[k]=self.n+len(g)-1
                q.append(k)
        return live,g

    def recover(self,g):
        need=self.req.copy()
        keep=[]
        for k,i,j,f,h in reversed(g):
            if k not in need: continue
            keep.append((k,i,j,f,h))
            need.update((i,j))
        idx={i:i for i in range(self.n)}
        graph=[]
        for k,i,j,f,h in reversed(keep):
            graph.append([f,idx[i],h,idx[j]])
            idx[k]=self.n+len(graph)-1
        return dict(g=graph,o=[[sign(x),idx[self.idx[abs(x)]]] for x in self.outputs])
    def simpler(self,limit):
        for omit in itertools.chain([()],((i,) for i in sorted(self.aux))):
            live,g=self.grow(omit)
            if all(live[j] is not None for j in self.req):
                t=self.recover(g)
                if len(t['g'])<limit:return t
        return None

def simplify(n,s):
    while True:
        a,o=vectors(n,s)
        e=Closure(n,a,o)
        t=e.simpler(len(s['g']))
        if t is None:return s
        if vectors(n,t)[1]!=o:raise ValueError('format')
        s=t


class Swap(Closure):
    def setup(self):
        # One bit per pair of removed auxiliaries. A form is reachable in
        # that scenario if both parents can be reached and it is allowed.
        omits=list(itertools.combinations(sorted(self.aux),2))
        if not omits:return
        self.omits=omits
        full=(1<<len(omits))-1
        allowed=[full]*self.k
        for i,(x,y) in enumerate(omits):
            allowed[x]^=1<<i
            allowed[y]^=1<<i
        self.allowed=allowed
        masks=[full]*self.n+[0]*(self.k-self.n)
        queue=list(range(self.n))
        self.rel=[[(j,k) for j,k,f,g in e] for e in self.edges]
        for i in queue:
            for j,k in self.rel[i]:
                v=masks[i]&masks[j]&allowed[k]
                if v&~masks[k]:
                    masks[k]|=v
                    queue.append(k)
        self.masks=masks
    def solve(self):
        self.setup()
        if not hasattr(self,'masks'):return
        # Missing absolute values in the graph with at least two decompositions.
        missing={}
        for i,x in enumerate(self.a):
            for j,y in enumerate(self.a[:i]):
                for z in (x+y,abs(x-y)):
                    if z not in self.idx:missing.setdefault(z,[]).append((i,j))
        req=sorted(self.req,key=lambda k:self.masks[k].bit_count())
        # Try adding one alternative auxiliary. The old forms newly reached
        # via it re-enter the propagation queue until no further change.
        for z,pairs in missing.items():
            if len(pairs)<2: continue
            masks=self.masks.copy()
            reach=0
            for i,j in pairs:reach|=masks[i]&masks[j]
            if not reach:continue
            queue=[]
            for i,j in pairs:
                for u,v in [(i,j),(j,i)]:
                    val=reach&masks[u]&self.allowed[v]
                    if val&~masks[v]:
                        masks[v]|=val
                        queue.append(v)
            if not queue: continue
            for i in queue:
                for j,k in self.rel[i]:
                    val=masks[i]&masks[j]&self.allowed[k]
                    if val&~masks[k]:
                        masks[k]|=val
                        queue.append(k)
                for u,v in pairs:
                    if i!=u and i!=v: continue
                    j=u^v^i
                    val=masks[i]&reach&self.allowed[j]
                    if val&~masks[j]:
                        masks[j]|=val
                        queue.append(j)
            ok=reach
            for q in req:
                ok&=masks[q]
                if not ok:break
            if ok:
                a,b=self.omits[(ok&-ok).bit_length()-1]
                e=Closure(self.n,self.a+[z],self.outputs)
                _,g=e.grow((a,b))
                return e.recover(g)

def exchange(n,s):
    while True:
        s=simplify(n,s)
        a,o=vectors(n,s)
        e=Swap(n,a,o)
        t=e.solve()
        if t is None:return s
        if len(t['g'])>=len(s['g']) or vectors(n,t)[1]!=o:raise ValueError('no gain')
        s=t

def expand(n,s):
    rows=[[int(i==j) for i in range(n)] for j in range(n)]
    for f,i,h,j in s['g']:
        rows.append([f*u+h*v for u,v in zip(rows[i],rows[j])])
    return [[f*x for x in rows[i]] for f,i in s['o']]

# Public checkout 28f5876c6f31eef50c03b5f72991104df2bd1dbb
inputs={
    '2x6x8':('2x6x8_m75_cr307_cn914_ZT_reduced.json',
             '8a7f85f7820817b85892e4983f186702adea3215b56fc4be46752fe456d1da03',
             [57,127,123],[57,125,123]),
    '3x8x8':('3x8x8_m146_cr487_cn1862_ZT_reduced.json',
             'a3950d9db6f32d1865ee0fe567d2d4b991c7c1fd6caeb07d618e9ce658214dee',
             [83,172,232],[82,172,232])
}

def reproduce(source,target):
    for fmt,(filename,digest,initial,final) in inputs.items():
        raw=(source/filename).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=digest:raise ValueError('source changed')
        sizes,stages=read_stages(fmt,raw)
        if [len(s['g']) for s in stages]!=initial:raise ValueError('source cost')
        outputs=[]
        for i,(n,s) in enumerate(zip(sizes,stages)):
            outputs.append(expand(n,s))
            if initial[i]==final[i]:continue
            t=exchange(n,s)
            m=len(s['o'])
            dual=exchange(m,transpose(n,t))
            if len(dual['g'])+n-m<len(t['g']):
                t=transpose(m,dual)
            if expand(n,t)!=outputs[i]:raise ValueError('linear map changed')
            stages[i]=t
        if [len(s['g']) for s in stages]!=final:raise ValueError('unexpected cost')
        u,v,w=outputs
        terms=list(zip(u,v,zip(*w)))
        for name,obj in [(fmt,stages),(fmt+'_terms',terms)]:
            (target/(name+'.json')).write_text(json.dumps(obj,separators=(',',':'))+'\n')
        print(fmt,sum(initial),sum(final))

if __name__=='__main__':
    checkout=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.work/fmm')
    reproduce(checkout/'schemes/known/smrt-fmm-schemes',Path(__file__).resolve().parent)
