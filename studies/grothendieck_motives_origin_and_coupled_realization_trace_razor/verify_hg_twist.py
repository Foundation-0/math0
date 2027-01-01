"""Exact balanced exterior invariants by averaging traces over monomial groups."""
from itertools import permutations, product
from collections import Counter
from math import comb

checks = 0


def check(ok):
    global checks
    if not ok:
        raise ArithmeticError(checks)
    checks += 1


def cycles(pi):
    groups = []
    for j in range(4):
        if any(j in c for c in groups):
            continue
        c = [j]
        while pi[c[-1]] != j:
            c.append(pi[c[-1]])
        groups.append(c)
    return groups


def powers(signature, n):
    # det(1+t*g)^n over Gaussian integers, then norm-square each coefficient
    v = [(1,0)] + [(0,0)]*(4*n)
    for d, a in signature*n:
        for j in range(4*n, d-1, -1):
            x,y = v[j-d]
            u,w = ((x,y),(-y,x),(-x,-y),(y,-x))[a]
            s,t = v[j]
            v[j] = (s-(-1)**d*u,t-(-1)**d*w)
    return [x*x+y*y for x,y in v]


full, special = Counter(), Counter()
for pi in permutations(range(4)):
    c = cycles(pi)
    inversions = sum(x > y for j,x in enumerate(pi) for y in pi[j+1:])
    for angles in product(range(4), repeat=4):
        sig = tuple(sorted((len(z),sum(angles[i] for i in z)%4) for z in c))
        det = (sum(angles)+2*inversions)%4
        check(powers(sig,1)[1] == sum((1,0,-1,0)[angles[i]] for i in range(4) if pi[i]==i)**2
              + sum((0,1,0,-1)[angles[i]] for i in range(4) if pi[i]==i)**2)
        full[sig] += 1
        if not det:
            special[sig] += 1
check((full.total(),special.total()) == (6144,1536))
for n in range(1,9):
    norms = {s:powers(s,n) for s in full}
    rows = []
    for g in (full,special):
        values = []
        for r in range(4*n+1):
            q,rem = divmod(sum(g[s]*norms[s][r] for s in g),g.total())
            check(rem==0)
            values.append(q)
        check(values==values[::-1])
        rows.append(values)
    diff = [b-a for a,b in zip(*rows)]
    check(min(diff)==0 and diff[:3]==[0,0,0])
    check(diff[3]==2*comb(n,3)*comb(n+2,3))
    if n == 1:
        check(rows==[[1,1,1,1,1]]*2)
    if n == 2:
        check(diff==[0,0,0,0,1,0,0,0,0])
    print(n, "codim 0..4 (full, determinant kernel)", rows[0][:5], rows[1][:5])
# Verify the image on ordered pairs for the split-place norm correction.
for k in (1,2,3):
    check(Counter((g[0],g[k]) for g in permutations(range(4))) ==
          Counter({ij:2 for ij in permutations(range(4),2)}))
# Balanced tensors have a choice of r plus positions and r minus positions.
for r in (1,2,3):
    totals = []
    for g in (full,special):
        value = comb(2*r,r)*sum(g[s]*powers(s,1)[1]**r for s in g)
        q,rem = divmod(value, g.total())
        check(rem == 0)
        totals.append(q)
    check(totals[1]-totals[0] == (40 if r==3 else 0))
    print("tensor power, endomorphisms", r, totals)
print("PASS",checks)
