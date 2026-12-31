"""Independent replay of registered sample traces, including BP and OSD.

All detector and reduced data bits occupy one integer. Generate the channel
table by reverse transfer of observables and use exact marginal probabilities.
"""
from collections import Counter
from fractions import Fraction
from math import log, prod


def require(ok, label):
    if not ok:
        raise ValueError('decoder audit '+label)


def sample_stream(seed):
    """Reference 64-bit MT recurrence, returning an unbounded integer stream."""
    mask = (1<<64)-1
    state = [seed]
    for i in range(1,312):
        v = state[-1]
        state.append((6364136223846793005*(v^(v>>62))+i)&mask)
    i = 0
    low = (1<<31)-1
    while True:
        w = (state[i]&~low)|(state[(i+1)%312]&low)
        v = state[(i+156)%312]^(w>>1)^((w&1)*0xb5026f5aa96619e9)
        state[i] = v
        i = (i+1)%312
        v ^= (v>>29)&0x5555555555555555
        v ^= (v<<17)&0x71d67fffeda60000
        v ^= (v<<37)&0xfff7eee000000000
        yield v^(v>>43)


def locations(code,ticks):
    n = code['n']
    m = n+len(code['hx'])+len(code['hz'])
    boundary = [(i,None,1) for i in range(n,m)] + [(i,None,3) for i in range(n)]
    yield from boundary
    for layer in ticks:
        occupied = {v for gate in layer for v in gate}
        for a,b in sorted(layer):
            yield a,b,15
        for v in range(m):
            if v not in occupied:
                yield v,None,3
    yield from boundary


def reduced_singles(n, rows):
    # Column representatives of the quotient projection by full row reduction.
    A = [sum(1<<j for j in row) for row in rows]
    V = [1<<i for i in range(n)]
    for i in reversed(range(n)):
        pos = next((j for j,v in enumerate(A) if v>>i&1), None)
        if pos is not None:
            w = A.pop(pos)
            V = [v^w if v>>i&1 else v for v in V]
            A = [v^w if v>>i&1 else v for v in A]
    return V


def prior(signature, u):
    product = prod((1-2*Fraction(u*h,1000*m))**r for (h,m),r in signature)
    return int(0.5 + 64*log((1+product)/(1-product)))


def parts(v):
    return [(v>>(64*i))&((1<<64)-1) for i in range(3)]


class Replay:
    def __init__(self,code,sites,z):
        n = code['n']
        X,Z = code['hx'],code['hz']
        rows, checks = (Z,X) if z else (X,Z)
        h = len(checks)
        self.width = 2*h
        self.mask = (1<<(2*h))-1
        start = n if z else n+len(X)
        v = [0]*(n+len(X)+len(Z))
        for j,q in enumerate(reduced_singles(n,rows)):
            v[j] = q<<(2*h)
        for i,row in enumerate(checks):
            v[start+i] = (1<<i)|(1<<(i+h))
            for j in row:
                v[j] ^= 1<<(i+h)
        self.noise = []
        for a,b,m in reversed(sites):
            if m==15:
                block = [0,v[a],v[b],v[a]^v[b]]
                events = [block[(e>>z&1)+2*(e>>(z+2)&1)] for e in range(16)]
                if z:
                    v[b] ^= v[a]
                else:
                    v[a] ^= v[b]
            elif m==3:
                events = [v[a] if e>>z&1 else 0 for e in range(4)]
            else:
                events = [0,v[a] if start<=a<start+h else 0]
            self.noise.append(events)
        self.noise.reverse()
        groups = {}
        signatures = {}
        for events in self.noise:
            for event,count in Counter(events[1:]).items():
                det = event&self.mask
                if not det:
                    require(not event, 'invisible trajectory')
                    continue
                require(groups.setdefault(det,event)==event, 'ambiguous trajectory')
                signatures.setdefault(det,Counter())[count,len(events)-1] += 1
        self.cols = list(groups.values())
        self.signatures = [tuple(sorted(v.items())) for v in signatures.values()]
        self.graph = [[i for i,v in enumerate(self.cols) if v>>j&1]
                      for j in range(self.width)]

    def predict(self,observed,u):
        if not observed:
            return 0,0
        weights = {s:prior(s,u) for s in set(self.signatures)}
        llr = [weights[s] for s in self.signatures]
        sent = [[0]*len(js) for js in self.graph]
        for _ in range(12):
            for j,js in enumerate(self.graph):
                vals = [llr[i]-msg for i,msg in zip(js,sent[j])]
                parity = (observed>>j ^ sum(v<0 for v in vals))&1
                low,next_low = sorted(map(abs,vals))[:2]
                out = []
                for i,x in zip(js,vals):
                    m = min(2047,3*(next_low if abs(x)==low else low)//4)
                    y = -m if parity^(x<0) else m
                    out.append(y)
                    llr[i] = x+y
                sent[j] = out
            residual = observed
            for v,x in zip(self.cols,llr):
                if x<0:
                    residual ^= v
            if not residual&self.mask:
                return residual>>self.width,0
        # Opposite pivot direction from the measured implementation.
        pivots = {}
        for i in sorted(range(len(llr)),key=lambda i:abs(llr[i])):
            v = self.cols[i]
            while v&self.mask:
                p = v&-v
                if p not in pivots:
                    pivots[p] = v
                    break
                v ^= pivots[p]
        while residual&self.mask:
            residual ^= pivots[residual&-residual]
        return residual>>self.width,1

    def check(self,faults,u,result):
        word = 0
        for j,b in faults:
            word ^= self.noise[j][b]
        d,a = word&self.mask,word>>self.width
        corr,osd = self.predict(d,u)
        require(result==dict(det=parts(d),data=parts(a),osd=osd,
                             correction=parts(corr),failure=int(a!=corr)), 'decision')


def audit_code(code,ticks,records):
    sites = list(locations(code,ticks))
    pair = [Replay(code,sites,z) for z in (0,1)]
    count = 0
    for r in records:
        u = r['u']
        stream = sample_stream(r['seed'])
        def draw(m):
            floor = (1<<64)%m
            x = next(stream)
            while x<floor:
                x = next(stream)
            return x%m
        require(r['columns']==[len(dec.cols) for dec in pair], 'column count')
        examples = r['audit']
        indices = [e['shot'] for e in examples]
        require(indices[:4]==list(range(4)) and len(indices)<=8
                and indices==sorted(set(indices)) and indices[-1]<r['shots'], 'indices')
        for e in examples:
            ff = e['faults']
            if e['shot']<4:
                expected = [[j,1 if m==1 else 1+draw(m)]
                            for j,(_,_,m) in enumerate(sites) if draw(1000)<u]
                require(ff==expected, 'random stream')
            require(len(e['sectors'])==2 and [j for j,b in ff]==sorted({j for j,b in ff})
                    and all(0<=j<len(sites) and 1<=b<=sites[j][2] for j,b in ff),
                    'support')
            for dec,out in zip(pair,e['sectors']):
                dec.check(ff,u,out)
            count += 1
        for z in (0,1):
            for name,total in (('osd',r['osd'][z]),('failure',r['xz'[z]])):
                present = sum(e['sectors'][z][name] for e in examples)
                require((present>0)==(total>0) and present<=total, 'audit coverage')
    return count
