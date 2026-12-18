"""Generate and check branching certificates with affine exponent lattices."""
from math import gcd,isqrt,lcm
from functools import lru_cache
from sys import argv
from collections import Counter

M = BASE = 2**6 * 3**3 * 5 * 7 * 11 * 13 * 17
@lru_cache(30000)
def factors(n):
    f = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f.append(n)
    return tuple(f)

AUX = tuple(q for q in range(3,1001,2) if M%(q-1)==0 and factors(q)==(q,))

@lru_cache(None)
def steps(m):
    seq = []
    for p in factors(m):
        while m%p == 0:
            seq.append(p)
            m //= p
    return tuple(seq)

@lru_cache(None)
def primitive(q):
    for g in range(2,q):
        if all(pow(g,(q-1)//p,q) != 1 for p in factors(q-1)):
            return g
    raise ArithmeticError(q)

@lru_cache(200)
def table(q):
    a = [0]*q
    t,g = 1,primitive(q)
    for i in range(q-1):
        a[t] = i
        t = t*g%q
    if t != 1: raise ValueError(q)
    return a

@lru_cache(500)
def project(q,m):
    stride = (q-1)//m
    g = pow(primitive(q),stride,q)
    t = 1
    span = min(m,1+isqrt(m)*8)
    d = {}
    for i in range(span):
        d[t] = i
        t = t*g%q
    if len(d) != span: raise ArithmeticError(q)
    return d,stride,pow(t,-1,q),m

def index(d,stride,mult,m,q,p):
    t = pow(p,stride,q)
    for off in range(0,m,len(d)):
        if t in d: return off + d[t]
        t = mult*t%q
    raise ArithmeticError((p,q))

class Affine:
    def __init__(self,n):
        self.n = n
        self.s = factors(n)
        r = range(len(self.s))
        self.rows = [[int(i==j) for i in r] for j in r]
        self.shift = [0]*len(self.s)

    def fork(self):
        z = object.__new__(Affine)
        z.n,z.s,z.shift,z.rows = self.n,self.s,self.shift,self.rows[:]
        return z

    def data(self,q):
        if q < 1001:
            d = table(q)
            a = [d[p%q] for p in self.s]
        else:
            data = project(q,gcd(M,q-1))
            a = [index(*data,q,p) for p in self.s]
        return [sum(i*j for i,j in zip(v,a)) for v in self.rows],sum(i*j for i,j in zip(self.shift,a))

    def restrict(self,q,delta,binary=False):
        if self.n%q == 0:
            return delta == 0
        a,base = self.data(q)
        b = -base
        if delta:
            b += table(q)[(1+delta*pow(self.n,-1,q))%q]
        for p in steps(gcd(64 if binary else M,q-1)):
            u = next((i for i,x in enumerate(a) if x%p),None)
            if u is not None:
                inv = pow(a[u],-1,p)
                v = self.rows[u]
                for i in range(len(a)):
                    if i==u: continue
                    t = a[i]*inv%p
                    if t:
                        a[i] -= a[u]*t
                        self.rows[i] = [(w-t*z)%M for w,z in zip(self.rows[i],v)]
                self.rows[u] = [(p*z)%M for z in v]
                t = b*inv%p
                if t:
                    b -= t*a[u]
                    self.shift = [(w+t*z)%M for w,z in zip(self.shift,v)]
                a[u] *= p
            elif b%p:
                return False
            a = [x//p for x in a]
            b //= p
        return True

    def image(self,q):
        a,b = self.data(q)
        k = gcd(q-1,*a)
        g = primitive(q)
        return {(self.n*(pow(g,j,q)-1))%q for j in range(b%k,q-1,k)}

    def forced_square(self):
        return all(v%2==0 for v in self.shift) and all(w%2==0 for row in self.rows for w in row)

def tree(cols,remaining,depth=0):
    out = []
    while sum(c.forced_square() for c in cols)<2:
        best = None
        for q in remaining:
            opt = set.intersection(*(c.image(q) for c in cols))
            if best is None or len(opt)<len(best[1]):
                best = q,opt
                if len(opt)<=1: break
        if best is None: raise ValueError('incomplete sieve')
        q,opt = best
        if len(opt)>8 or depth>12: raise ValueError('expensive sieve')
        remaining = [p for p in remaining if p!=q]
        out.append(q)
        if len(opt)==1:
            delta = next(iter(opt))
            if not all(c.restrict(q,delta) for c in cols):raise ArithmeticError(q)
        else:
            for delta in sorted(opt):
                sub = [c.fork() for c in cols]
                if not all(c.restrict(q,delta) for c in sub):raise ArithmeticError(q)
                out.extend(tree(sub,remaining,depth+1))
            return out
    return out+[0]

def prove(x):
    if x==1:return [-1]
    cols = [Affine(x+i) for i in range(3)]
    if min(len(c.s) for c in cols)==1:return [-1]
    primes = set().union(*(c.s for c in cols))
    for q in sorted(primes-{2}):
        if not all(c.restrict(q,0) for c in cols):raise ArithmeticError(q)
    return tree(cols,[q for q in AUX if q not in primes])

def verify(x,proof):
    global M
    if not proof or x<=0 or any(type(q) is not int or q>100000 for q in proof):
        raise ValueError('input')
    if x==1 or any(len(factors(x+i))<2 for i in range(3)):
        if proof!=[-1]:raise ValueError('support marker')
        return 0
    M=BASE
    for q in proof:
        if q>1:
            M=lcm(M,q-1)
    seq=iter(proof)
    cols=[Affine(x+i) for i in range(3)]
    support=set().union(*(c.s for c in cols))
    for q in support-{2}:
        for c in cols:
            if not c.restrict(q,0,proof==[0]):raise ValueError('origin')
    def walk(state,used):
        q=next(seq,None)
        if q==0:
            if sum(c.forced_square() for c in state)<2:
                raise ValueError('bad leaf')
            return
        if q is None or q<=2 or q in used or factors(q)!=(q,):
            raise ValueError('bad split')
        options=set.intersection(*(c.image(q) for c in state))
        for d in sorted(options):
            child=[v.fork() for v in state]
            for w in child:
                if not w.restrict(q,d):raise ValueError('bad lift')
            walk(child,used|{q})
    walk(cols,support)
    if next(seq,None) is not None:raise ValueError('long proof')
    return 1 if proof==[0] else 2

def controls():
    rejected=0
    for k in range(2,31):
        x=2**k-2
        y=x*(x+2)
        # The predecessor family agrees at the first two positions.
        if y+1!=(x+1)**2 or gcd(x+2,y+2)!=2 or (y+2)//2%2!=1:
            raise RuntimeError('family control')
        try:verify(x,[0])
        except ValueError:rejected+=1
        else:raise RuntimeError('missed support mutation')
    for x,y in [(2,8),(75,1215)]:
        if tuple(factors(x+t)==factors(y+t) for t in range(3))!=(True,True,False):
            raise ArithmeticError('partial match')
    for u,v in [(6,27),(48,27),(24,9),(80,5),(242,11)]:
        if tuple(factors(2*u+t)==factors(2*v+t) for t in range(3))!=(True,False,True):
            raise ArithmeticError('outer pair')
    if verify(414,[7,0,19,31,11,17,37,29,41,43,61,67,71,73,79,89])!=2:
        raise ArithmeticError('branch control')
    for fault in [[0],[],[7,0],[7,0,0],[-1],[7,0,7],[7,0,21],[7,0,19,31]]:
        try:verify(414,fault)
        except ValueError:rejected+=1
        else:raise RuntimeError('missed branch mutation')
    return rejected

if __name__=='__main__':
    if argv[1]=='build':
        # First try the base set. Auxiliary primes of larger order can
        # supply an additional character if a branch survives.
        for x in range(int(argv[2]),int(argv[3])+1):
            M=BASE
            try:
                certificate=prove(x)
            except ValueError:
                pool=sorted({t for i in range(3) for p in factors(x+i)
                             for t in factors(p-1) if BASE%t})
                original=AUX
                for t in pool:
                    M=BASE*t
                    AUX=original+tuple(j*t+1 for j in range(4,250,2)
                                       if BASE%j==0 and j*t<100000 and factors(j*t+1)==(j*t+1,))
                    try:
                        certificate=prove(x)
                        break
                    except ValueError:
                        continue
                else:raise RuntimeError(('open branch',x))
                AUX=original
            verify(x,certificate)
            print(*certificate)
    else:
        tally=Counter()
        tests=controls()
        left,right=int(argv[2]),int(argv[3])
        if not 1<=left<=right: raise ValueError('empty range')
        with open(argv[1]) as src:
            for x in range(left,right+1):
                try:
                    tally[verify(x,list(map(int,src.readline().split())))]+=1
                except Exception as exc: raise ValueError(x) from exc
            if src.read():raise ValueError('unused records')
        print('range',left,right,'small_support direct_square branched',tally[0],tally[1],tally[2],'rejected',tests)
