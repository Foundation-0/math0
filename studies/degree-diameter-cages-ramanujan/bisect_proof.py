"""Rigorous branch-and-bound for selected exact minimum bisections."""
from math import isqrt
from fractions import Fraction as F
from subprocess import check_output
from functools import lru_cache
from graph_core import need

SCALE = 65536


@lru_cache(maxsize=12)
def decomposition(n, edges, alpha, shift):
    # Reverse LDL of alpha*I - (A + A^T for digraphs, A otherwise) + shift*J.
    # Only the suffix eliminated through positive pivots contributes squares.
    M = [[F(i==j)*alpha+shift for j in range(n)] for i in range(n)]
    for i,j in edges:
        M[i][j] -= 1
        M[j][i] -= 1
    rows = [None]*n
    for i in reversed(range(n)):
        b = M[i]
        d = b[i]
        if d <= 0:
            break
        # floor(SCALE * abs(b[j])/sqrt(d)) with a certified <1 unit error.
        row = []
        for x in b[:i+1]:
            z = (SCALE*x)**2/d
            row.append(isqrt(z.numerator//z.denominator)*(-1 if x<0 else 1))
        rows[i] = row
        for j in range(i):
            if b[j]:
                r = b[j]/d
                for k in range(j+1):
                    M[j][k] -= r*b[k]
    return M,rows


def model(doc, threshold, alpha, size=None):
    """Emit rigorous incremental lower bounds against cut <= threshold."""
    n, twice = doc["n"], 2*len(doc["edges"])
    need(n<=128, "balanced binary problem")
    size = n//2 if size is None else size
    imbalance = n-2*size
    shift = F(1) if not imbalance else max(F(0),(F(twice,n)-alpha)/n)
    M,template = decomposition(n,tuple(map(tuple,doc["edges"])),alpha,shift)
    rows = template[:]
    prefix = rows.index(next(x for x in rows if x is not None))
    need(prefix <= 28, "too many nonpositive pivots")
    T = (n*alpha-twice+4*threshold+shift*imbalance**2)*SCALE*SCALE
    budget = T.numerator//T.denominator
    # Lower-rounded prefix quadratic form, coefficients times SCALE^2.
    # For off-diagonal terms, subtract one extra unit for either sign.
    for i in range(prefix):
        rows[i] = []
        for j in range(i+1):
            x = M[i][j]*SCALE*SCALE*(1 if j==i else 2)
            rows[i].append(x.numerator//x.denominator)
            budget += int(j!=i)
    need(abs(budget)+sum(sum(map(abs,r)) for r in rows[:prefix])+
         sum(sum(map(abs,r))**2 for r in rows[prefix:]) < 1<<61, "int64 bound")
    return [n,prefix,budget,imbalance]+sum(rows,[])


def solve(doc, exe, threshold, alpha, size=None,locks=1):
    data = " ".join(map(str,model(doc,threshold,alpha,size)))
    ans = list(map(int,check_output([exe,str(locks)],input=data,text=True).split()))
    allowed = size or doc["n"]//2
    need(len(ans) in (1,1+allowed,1+doc["n"]-allowed), "branch certificate")
    return ans[0],ans[1:]


def quadrangle(doc,exe,size=40,threshold=34):
    """Any cut <=34 misses all incident edges at >=6 points.
    Three of those points share a sign. Use verified triple orbits."""
    from graph_core import ROOT,load,adjacency
    from itertools import combinations
    need(0<size<=40 and threshold<=34,"anchor conditions")
    a = adjacency(doc)
    points = sorted({w for v in a[0] for w in a[v]} |
                    {w for v in a[0] for u in a[v] for t in a[u] for w in a[t]})
    need(len(a)==80 and len(points)==40 and all(len(row)==4 for row in a) and
         all((u in points)!=(v in points) for u,v in doc["edges"]), "GQ classes")
    ps = load(ROOT/"cages_src"/"gq_perms.json")
    for p in ps:
        need(sorted(p)==list(range(80)) and all(type(x) is int for x in p)
             and all(p[v] in a[p[u]] for u,v in doc["edges"]), "GQ permutation")
    unseen = set(combinations(points,3))
    proofs = []
    while unseen:
        triple = min(unseen)
        orbit = [triple]
        unseen.remove(triple)
        for t in orbit:
            for p in ps:
                image = tuple(sorted(p[x] for x in t))
                if image in unseen:
                    orbit.append(image)
                    unseen.remove(image)
        fixed = set(triple).union(*(a[v] for v in triple))
        order = sorted(range(80),key=lambda u:u not in fixed)
        ids = {u:i for i,u in enumerate(order)}
        translated = dict(n=80,edges=[[ids[u],ids[v]] for u,v in doc["edges"]])
        count,maybe = solve(translated,exe,threshold,F(245,100),size,locks=len(fixed))
        need(not maybe,f"GQ bound failed {[order[i] for i in maybe]}")
        proofs.append([list(triple),len(orbit),len(fixed),count])
    return proofs
