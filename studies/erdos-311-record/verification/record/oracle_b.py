"""Independent verification in q. Suffix optimization, integer interpolation and Horner bounds."""
import sys
import json
from fractions import Fraction as R
from itertools import product
from functools import lru_cache

LOW = R(43,40)
HIGH = R(1077,1000)

def require(condition, text):
    if not condition:
        raise ValueError(text)

def unique(pairs):
    d = {}
    for k,v in pairs:
        require(k not in d, 'duplicate field')
        d[k] = v
    return d

def no_real(token):
    raise ValueError('expected integer token')

def load(file):
    with open(file, encoding='utf-8') as f:
        a = json.load(f, object_pairs_hook=unique, parse_constant=no_real, parse_float=no_real)
    def tree(t):
        if type(t) is list:
            return all(map(tree,t))
        return type(t) is int
    require(type(a) is dict and sorted(a)==sorted('H G F weights phases num den bound bracket'.split()),
            'schema')
    require(all(type(v) is list and tree(v) for v in a.values()), 'wrong type')
    return a

def evalq(f,t):
    result = 0
    for v in reversed(f):
        result = result*t+v
    return result

def lower(seq,lo=LOW,hi=HIGH):
    """Horner lower enclosure. Arguments are positive."""
    v = R(0)
    for a in reversed(seq):
        v = a + v*(hi if v<0 else lo)
    return v

def bootstrap():
    base = R(8127,10000)
    require(base*4>3 and R(5,2)/base-2 < HIGH, 'triple nonvanishing and cap')
    def slack(r):
        return base*(2*r*r+4*r+9)-R(34,3)*r-R(1,2)
    require(slack(LOW)>0 and slack(HIGH+1)<slack(HIGH), 'decreasing convex quadratic')
    for j,k in ((R(2),9),(R(3,2),5)):
        require(HIGH**k < j < LOW**(k+1), 'crossing index')
    for X,Y,goal in [(2,2,6),(4,4,1),(4,2,2)]:
        alpha = lambda n: [0,2] if n==2 else list(range(4))
        for x,y,z in product(alpha(X),alpha(Y),alpha(Y)):
            s = [0,x,y,z]
            cost = sum(s.count(i)-1 for i in s)
            cost += sum(2*i==x+y+z for i in (x,y,z))
            require(cost>=goal,'15-factor saving')

def flags(x,y,z):
    return (not x,x==y,x==z,x==y+z,y==x+z,z==x+y)

def recompute(b,j,W):
    """At step k value of optimal suffix from k onward, given labels at k−1 and k−2."""
    alphabet = lambda k: (0,) if k<0 else ((0,2) if k<b else range(4))
    later = {}
    for k in reversed(range(j)):
        now = {}
        for y,z in product(alphabet(k-1),alphabet(k-2)):
            possible = []
            for x in alphabet(k):
                p = list(later.get((x,y),(0,)*21))
                for use,w in zip(flags(x,y,z),W):
                    if use:
                        for h,c in enumerate(w):
                            p[j-1-k+h]+=c
                possible.append(p)
            best = min(possible, key=lambda p: evalq(p,LOW))
            for p in possible:
                diff = [a-v for a,v in zip(p,best)]
                require(lower(diff)>=0,'ambiguous suffix minimum')
            now[y,z] = best
        later = now
    ans = later[0,0]
    while ans and not ans[-1]:
        ans.pop()
    return ans

def verify(cert):
    bootstrap()
    W = cert['weights']
    require(len(W)==6 and all(1<=len(w)<=6 and all(type(a) is int and abs(a)<50 for a in w) and w[-1] and lower(w)>0 for w in W),
            'weights must be positive and canonical')
    # A fixed witness in the order X, X-Y, X-Z, X-Y-Z, X-Y+Z, X+Y-Z.
    require([evalq(w,100) for w in W]==[30606060304,30703030400,20398040000,20200020000,198020000,20200020000],
            'different weights')
    P = [[b,b+d,recompute(b,b+d,W)] for b in [9,10] for d in [5,6]]
    require(cert['phases']==P,'phase minima')
    for field,size in zip(('H','G','F','num','den'),(6,8,7,8,9)):
        v = cert[field]
        require(len(v)==size and all(type(i) is int for i in v) and v[-1]!=0, 'polynomial degree')
    N,D = cert['num'],cert['den']
    # Polynomial identities. Degrees at most 21, so 22 exact evaluations suffice.
    for v in range(1,23):
        h,g,f = (evalq(cert[key],v) for key in ('H','G','F'))
        for b,j,cost in P:
            require((v-1)*v*evalq(cost,v)==h*v**j+g*v**(j-1-b)+f,'phase identity')
        a,k,*tail = [evalq(w,v) for w in W]
        require(evalq(N,v)==6*v*v*(a+k+sum(tail))-6*v*h-3*g-2*v*f,'numerator')
        require(evalq(D,v)==6*v*(a*v*v+k*v+sum(tail)),'denominator')
    require(cert['bound']==[81272134509199892,10**17],'wrong target')
    a = R(*cert['bound'])
    require(R(8127,10000)<a<R(81272439812448,10**14),'baseline')
    require(cert['bracket']==[10760850752812496849,10760850752812496850,10**19],'bracket')
    x,y,unit = cert['bracket']
    r,s = R(x,unit),R(y,unit)
    def cross(v):
        return 2*(v+2)*evalq(N,v)-5*evalq(D,v)
    require(LOW<r<s<HIGH and cross(r)<0<cross(s),'root isolation')
    # If q ≥ r use pair. On q ≤ r the derivative of N-aD is positive.
    require(2*(r+2)*a>5 and lower(D)>0,'pair comparison')
    for gap in (R(0),R(2,10**20)):
        poly = [n-(a-gap)*d for n,d in zip(N+[0],D)]
        require(lower([j*x for j,x in enumerate(poly)][1:])>0 and evalq(poly,r)<0,
                'strict ratio test')

@lru_cache(None)
def finite_min(b,block):
    def alphabet(k):
        if k<0:
            return (0,)
        return (0,2) if k<b else range(4)
    v = {}
    for k in reversed(range(len(block))):
        u = {}
        a,h,c,d,e,f = block[k]
        for z,y in product(alphabet(k-2),alphabet(k-1)):
            u[z,y] = min(v.get((y,x),0) + a*(x==0)+h*(x==y)+c*(x==z)+
                         d*(x==y+z)+e*(y==x+z)+f*(z==x+y) for x in alphabet(k))
        v=u
    return v[0,0]

def finite(cert):
    for K,L,degree,margin,rate in [(64,32,134330,R(4,10**6),R(8127235,10**7)),
          (650,2**64,757976713988725475901370,R(2,10**20),R(*cert['bound']))]:
        def ramp(i):
            return min(2**i,L) if 0<=i<K else 0
        def coeff(p,n,index):
            return sum(x*ramp(index-n+i) for i,x in enumerate(p))
        rows = [tuple(coeff(p,5,h) for p in cert['weights']) for h in range(K+5)]
        require(all(min(row)>=0 for row in rows) and sum(map(sum,rows))==degree,
                'integer degree')
        require(not any(rows[-1][1:]) and not any(rows[-2][2:]),'support')
        for b,j,P in cert['phases']:
            for s in range(K+j+4):
                costs = tuple(rows[k] if 0<=k<len(rows) else (0,)*6 for k in range(s,s-j,-1))
                actual = finite_min(b,costs)
                loss = coeff(P,j+4,s)-actual
                expected = int(s==b)
                if j==b+6 and s-K-b-1 in (0,2,3,5):
                    expected += 2*L
                require(loss==expected,'finite boundary loss')
        lo,hi = 1/HIGH,1/LOW
        normal = sum(lo**h*(a*LOW+k+lo*sum(r)) for h,(a,k,*r) in enumerate(rows))
        excess = (1-lo)/2 + L*hi**(K-4)*(hi**5-R(2,3))*(1+hi**2)*(1+hi**3)
        require(0<excess<margin*normal,'penalty bound')
        cut = R(5,2)/rate-2
        polynomial = [a-(rate-margin)*k for a,k in zip(cert['num']+[0],cert['den'])]
        require(LOW<cut<HIGH and evalq(polynomial,cut)<0 and
                lower([i*v for i,v in enumerate(polynomial)][1:])>0,'finite endpoint')
        print('FINITE',K+5,degree,'PASS')

if __name__=='__main__':
    try:
        parsed = load(sys.argv[1])
        verify(parsed)
        if sys.argv[2:]==['--finite']:
            finite(parsed)
    except (OSError,ValueError,IndexError,TypeError,ArithmeticError,RecursionError) as exc:
        print('REJECT',exc,file=sys.stderr)
        sys.exit(1)
    print('PASS')
