from fractions import Fraction as F

def check(ok, why):
    if not ok:
        raise RuntimeError(why)

def words(n, b):
    if n == 0:
        yield ()
    else:
        for w in words(n-1, b):
            for i in range(b):
                yield w + (i,)

def arrow(dt, D):
    return ((dt > 0) - (dt < 0)) if dt*dt >= D else 0

def raw(s, i, j, m):
    dt = (2*s[i]-1)*h[i] - (2*s[j]-1)*h[j]
    D = sum((x-y)**2 for x,y in zip(P[i], P[j]))
    return dt*dt-D if m else arrow(dt, D)

def normal(i, j, m):
    if m:
        return (i,j,1)
    D = sum((x-y)**2 for x,y in zip(P[i], P[j]))
    if D > (h[i]+h[j])**2:
        return (0,0,0)
    if h[i] != h[j] and D <= (h[i]-h[j])**2:
        return (0,i if h[i] > h[j] else j,0)
    return (i,j,0)

def binary(G,x):
    return sum(x[i] != x[j] for i,j,m in G)

def triple(G,c):
    return sum((bool(c[i]) != bool(c[j])) if m else (c[i] != c[j])
               for i,j,m in G)

def twice(G,s,x):
    return sum(2*(x[i] != x[j]) if m or s[i] == s[j]
               else (x[i] != x[j]) + x[i] + x[j] for i,j,m in G)

E = [(i,j) for i in range(4) for j in range(i+1,4)]
S = [(1,)+z for z in words(3,2)]
X = [(0,)+z for z in words(3,2) if z[0] != z[1]]
C = [(0,1,2,z) for z in range(3)]
line = ((2,2,2,2), ((0,),(1,),(2,),(3,)))
plane = ((3,2,1,1), ((0,0),(1,0),(1,3),(6,0)))
space = ((1,2,2,4), ((0,0,0),(1,0,0),(1,0,0),(1,2,0)))
count = 0
for H,points in (plane,space,line):
    h = [F(z,3) for z in H]
    P = [[F(z,3) for z in row] for row in points]
    Q = {s:raw(s,1,2,0) for s in S}
    check(set(Q.values()) == {-1,0,1}, "target")
    obs = {(s,i,j,m):raw(s,i,j,m) for s in S for i,j in E for m in (0,1)}
    for mask in words(6,3):
        L = [(i,j,z-1) for (i,j),z in zip(E,mask) if z]
        G = [normal(*e) for e in L]
        A = min(binary(G,x) for x in X)
        B = min(triple(G,c) for c in C)
        pairs = []
        for s in S:
            for t in S:
                n = sum(obs[(s,)+e] != obs[(t,)+e] for e in L)
                c = [i-j for i,j in zip(s,t)]
                x = list(map(abs,c))
                check(n == triple(G,c) and 2*n == twice(G,s,x), "cost")
                change = x[1] != x[2] if not Q[s] else bool(x[1] or x[2])
                check((Q[s] != Q[t]) == change, "pointwise")
                if change:
                    bit = obs[s,1,2,1] != obs[t,1,2,1]
                    pairs.append((n,bit))
                count += 1
        check(min(n for n,b in pairs if not b) == B, "promise")
        for k in range(5):
            delta = min(n+k*b for n,b in pairs)
            check(delta == min(A+k,B), "uniform")
            for T in range(8):
                check((delta > T) == (B > T and k >= max(0,T+1-A)), "copies")
print("graphs",count//64,"ordered pairs",count,"k-tests",5*(count//64))

# Enumerate disagreements only. An equal coordinate can be left intact.
tests = 0
for n in range(7):
    costs = [(w.count(1)+w.count(2), w.count(0)+w.count(2), w.count(3))
             for w in words(n,4)]
    for a,b,d in words(3,4):
        possible = any(i <= a and j <= b and k <= d for i,j,k in costs)
        check(possible == (n <= a+b+d), "channel")
        tests += 1
print("channel tests",tests)

G = [(0,1,0)]*2 + [(0,2,0)]*3 + [(1,2,0)]
A = min(binary(G,x) for x in X)
B = min(triple(G,c) for c in C)
law = [min(A+k,B) for k in range(6)]
check(law == [3,4,5,6,6,6], "plateau")
direct = [(sum(raw(s,i,j,m) != raw(t,i,j,m) for i,j,m in G),
           raw(s,1,2,1) != raw(t,1,2,1)) for s in S for t in S if Q[s] != Q[t]]
check(law == [min(n+k*b for n,b in direct) for k in range(6)], "direct")
print("A",A,"B",B,"distances",*law)

def reject(name, claim):
    check(not claim, "accepted "+name)
    print("rejected",name)

reject("outer-null-lost", arrow(2+1,9) == 0)
reject("inner-null-switches", arrow(2-1,1) == 0)
reject("coincidence-directed", arrow(0,0) != 0)
reject("zero-height-parity", (0-2)**2 != (0+2)**2)
reject("unknown-calibration", arrow(-2-4,25) == arrow(6-4,25)
       or (-2-2)**2 != (6-2)**2)
reject("unknown-projection", arrow(0,1) != arrow(2,9)
       or arrow(2,1) == arrow(0,1))
s = (1,1,0,0)
t = tuple(1-i for i in s)
reject("unanchored-unique", Q[s] == raw(t,1,2,0) or
       any(raw(s,i,j,1) != raw(t,i,j,1) for i,j in E))
reject("grouped-faults", min(binary([(0,1,0),(0,2,0),(1,2,0)],x)
       for x in X) == A)
reject("binary-only", A == B)
reject("no-saturation", law[-1] == A+5)
reject("interval-as-arrow", triple([(1,2,1)],C[0]) == 1)
reject("weak-threshold", not any(w.count(1) <= 1 and w.count(0) <= 1
       and w.count(3) <= 1 for w in words(A,4) if 2 not in w))
