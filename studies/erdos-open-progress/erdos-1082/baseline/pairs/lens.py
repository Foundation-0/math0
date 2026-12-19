"""Oracle 1. Assemble the lens in shared radical coordinates."""
from functools import cmp_to_key, lru_cache
from math import isqrt
import json


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def times(i, x):
    return (i * x[0], i * x[1])


@lru_cache(None)
def kernel(n):
    if n == 0:
        raise ValueError("unexpected zero norm")
    k, n = (1 if n > 0 else -1), abs(n)
    i = 2
    while i * i <= n:
        while n % (i*i) == 0:
            n //= i*i
        if n % i == 0:
            k *= i
            n //= i
        i += 1 if i == 2 else 2
    return n*k


class Plane:
    def __init__(self, d, h, r):
        if d not in {2, 3, 5, 6, 7, 10, 11, 13} or h < 1 or r < 0:
            raise ValueError("bad box")
        self.d = d
        self.r = r
        self.palette = [(a,b) for a in range(-h, h+1) for b in range(-r, r+1)
                        if self.sign((a,b)) > 0]
        self.palette.sort(key=cmp_to_key(lambda x,y: self.sign(sub(x,y))))

    def mul(self, x, y):
        return (x[0]*y[0] + self.d*x[1]*y[1], x[0]*y[1] + x[1]*y[0])

    def norm(self, x):
        return x[0]*x[0] - self.d*x[1]*x[1]

    def sign(self, x):
        a, b = x
        t = a if self.norm(x) > 0 else b
        return (t > 0) - (t < 0)

    def root(self, x):
        """Twice the positive square root if in the field."""
        a,b = x
        n = self.norm(x)
        if n < 0 or isqrt(n)**2 != n:
            return None
        t = isqrt(n)
        for z in (t,-t):
            if a < abs(z):
                continue
            u = isqrt(2*(a+z))
            v = isqrt(2*(a-z)//self.d)
            if b < 0:
                u = -u
            if self.mul((u,v),(u,v)) == times(4,x):
                return times(self.sign((u,v)),(u,v))
        return None

    def cohorts(self, palette, minsize, mirror):
        L = palette[-1]
        buckets = {}
        mirror_ok = {self.mul(L,c) for c in palette}
        for i,u in enumerate(palette):
            for v in palette[:i+1]:
                t = sub(u,v)
                X = sub(L, times(-1,t))
                H = sub(self.mul(times(4,L),u), self.mul(X,X))
                if self.sign(H) <= 0 or (mirror and H not in mirror_ok):
                    continue
                key = kernel(H[0]) if not self.r else kernel(self.norm(H))
                buckets.setdefault(key, []).append((t,H))
        for group in buckets.values():
            def mass():
                return sum(1 + (item[0] != (0,0)) for item in group)
            while mass() >= minsize:
                anchor = group[-1][1]
                rest, sites = [], []
                for t,H in group:
                    Y = self.root(self.mul(anchor,H))
                    if Y is None:
                        rest.append((t,H))
                    else:
                        sites.append((times(2,t),Y))
                        if t != (0,0):
                            sites.append((times(-2,t),Y))
                if len(sites) >= minsize:
                    yield anchor, sites
                group = rest

    def graph(self, palette, anchor, sites, mirror):
        L = palette[-1]
        factor = times(16,self.mul(L,anchor))
        valid = {self.mul(factor,c):1<<i for i,c in enumerate(palette)}
        points = sites if mirror else sites+[(x,times(-1,y)) for x,y in sites]
        adj = [0]*len(points)
        edge = [{} for _ in points]
        start = []
        def length(x,y):
            return valid.get(sub(self.mul(anchor,self.mul(x,x)),times(-1,self.mul(y,y))),0)
        def degenerate(x,y,u,v):
            return self.mul(x,v) == self.mul(u,y)
        span = times(2,L)
        for i,(x,y) in enumerate(points):
            colors = length(sub(span,x),y) | length(sub(x,times(-1,span)),y)
            if mirror:
                colors |= length((0,0),times(2,y))
            start.append(colors)
            for j,(u,v) in enumerate(points[:i]):
                dx = sub(x,u)
                val = length(dx,sub(y,v))
                if not val:
                    continue
                if mirror:
                    if x == u:
                        continue
                    more = length(dx,sub(y,times(-1,v)))
                    if not more:
                        continue
                    val |= more
                if any(degenerate(sub(x,t),y,sub(u,t),v)
                       for t in (span,times(-1,span))):
                    continue
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                edge[i][j] = val
        return adj,start,edge

    def evaluate(self, mirror, count=20):
        size = (count-2)//(1+mirror)
        table = []
        for stop in range(1,len(self.palette)+1):
            coeffs = self.palette[:stop]
            groups, edges, largest, survivors = 0,0,0,0
            for key,sites in self.cohorts(coeffs,size if mirror else (size+1)//2,mirror):
                graph,start,edge = self.graph(coeffs,key,sites,mirror)
                groups += 1
                edges += sum(w.bit_count() for w in graph)//2
                largest = max(largest,len(graph))
                pool = (1<<len(graph))-1
                prev = None
                while prev != pool:
                    prev = pool
                    pool = sum(1<<i for i,g in enumerate(graph)
                               if (g&prev).bit_count() >= size-1 and (prev>>i)&1)
                if pool and has_clique(graph,pool,size,start,edge,1<<(stop-1)):
                    survivors += 1
            table.append([*coeffs[-1],groups,edges,largest,survivors])
        return table


def has_clique(graph,pool,need,start,edge,colors,chosen=()):
    if not need:
        return True
    while pool.bit_count() >= need:
        pivot = pool & -pool
        pool ^= pivot
        i = pivot.bit_length()-1
        active = pool & graph[i]
        if active.bit_count() < need-1:
            continue
        new = colors | start[i]
        for j in chosen:
            new |= edge[i][j]
        if new.bit_count() <= 11 and has_clique(graph,active,need-1,start,edge,new,chosen+(i,)):
            return True
    return False


def run(d,h,r,mirror):
    tab = Plane(d,h,r).evaluate(mirror)
    if any(z[-1] for z in tab):
        raise RuntimeError(("possible clique",d,h,r,mirror,[z for z in tab if z[-1]]))
    print(json.dumps([d,h,r,mirror,tab],separators=(',',':')),flush=True)

def controls():
    bad,good=0,0
    fixtures = [
        (2,4,[(1,0),(2,0)]),
        (3,6,[(1,0),(3,0),(4,0)]),
        (2,8,[(2,-1),(2,0),(2,1),(4,0)]),
        (5,10,[(3,-1),(5,-1),(3,1),(5,1),(8,0)]),
    ]
    for d,count,pal in fixtures:
        trial=Plane(d,1,1)
        for mirror in (0,1):
            trial.palette=pal
            if not trial.evaluate(mirror,count)[-1][-1]:
                raise RuntimeError("lost regular polygon")
            good+=1
            for i in range(len(pal)-1):
                trial.palette=pal[:i]+pal[i+1:]
                if trial.evaluate(mirror,count)[-1][-1]:
                    raise RuntimeError("spurious polygon after length deletion")
                bad+=1
            trial.palette=pal
            if trial.evaluate(mirror,count+2)[-1][-1]:
                raise RuntimeError("spurious oversized polygon")
            bad+=1
    pool=(1<<9)-1
    adj=[pool^(1<<i) for i in range(9)]
    labels=[{j:1 for j in range(i)} for i in range(9)]
    if not has_clique(adj,pool,9,[1]*9,labels,(1<<11)-1):
        raise RuntimeError("lost clique at exact cutoff")
    good+=1
    for i in range(9):
        for j in range(i):
            labels[i][j]=1<<11
            if has_clique(adj,pool,9,[1]*9,labels,(1<<11)-1):
                raise RuntimeError("missed excess edge color")
            bad+=1
            labels[i][j]=1
    if (bad,good)!=(64,9):
        raise RuntimeError("wrong control count")


if __name__ == '__main__':
    controls()
    for case in [(2,48,0,0),(2,6,6,0),(3,6,6,0),(5,6,6,0),(2,10,10,1),(3,10,10,1),(5,10,10,1)]:
        run(*case)
