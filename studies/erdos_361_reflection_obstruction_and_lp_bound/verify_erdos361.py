"""Run directly. Output includes exact counts and representatives, in increasing order."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd


def check(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def reach(A, n, repeat=False):
    s = 1
    for a in A:
        for _ in range(n // a if repeat else 1):
            s |= s << a
        s &= (2 << n) - 1
    return s


def profiles(n, m, repeat=False):
    # A node represents the set of entries selected so far, classified by maximum.
    rows = [[-1, 0, ()] for _ in range(m + 1)]
    def visit(A, last, s):
        row = rows[last]
        if len(A) > row[0]:
            row[:] = [len(A), 0, A]
        if len(A) == row[0]:
            row[1] += 1
        for a in range(last + 1, m + 1):
            v = s | (s << a)
            if repeat:
                for _ in range(1, n // a):
                    v |= v << a
            if not (v >> n) & 1:
                visit(A + (a,), a, v & ((1 << n) - 1))
    visit((), 0, 1)
    for j in range(1, m + 1):
        if rows[j][0] < rows[j-1][0]:
            rows[j] = rows[j-1].copy()
        elif rows[j][0] == rows[j-1][0]:
            rows[j][1] += rows[j-1][1]
    for j, (k, count, A) in enumerate(rows):
        check(k == len(A) and count and not reach(A, n, repeat) >> n, (n, j, A))
    return rows


def distinct_dual(n):
    # Independent optimization over lower halves, bins indexed by upper cutoff.
    h = n // 2
    best = [-1] * n
    for j in range(h + 1):
        for A in combinations(range(1, h + 1), j):
            s = reach(A, n)
            if s >> n:
                continue
            score = j
            for m in range(h, n):
                if m > h and not (s >> (n - m)) & 1:
                    score += 1
                best[m] = max(best[m], score)
    return best


def inclusion(n, m):
    coeff = {0: 1}
    for k in range(1, m+1):
        for E in combinations(range(1,m+1), k):
            if sum(E) == n:
                mask = sum(1 << i for i in E)
                for u, v in list(coeff.items()):
                    coeff[u|mask] = coeff.get(u|mask, 0) - v
    for k in range(m,-1,-1):
        total = sum(v*comb(m-u.bit_count(),m-k) for u,v in coeff.items())
        if total:
            return [k,total]
    raise RuntimeError("missing empty set")


def integers():
    grid = [Q(1, 3), Q(1, 2), Q(2, 3), Q(3, 4), Q(1), Q(3, 2), Q(2), Q(5, 2)]
    print("integer n c m F count witness")
    fail, endpoint = [], []
    for n in range(1, 19):
        h = n // 2
        F, R = (profiles(n, n-1, mode) for mode in (False, True))
        for N, m0, k0, count0, W in [(6,3,2,3,(1,2)),(8,5,3,5,(1,4,5)),
                                      (9,5,3,5,(1,2,5)),(14,8,4,24,(1,2,3,4))]:
            if n == N:
                check(F[m0][:2]==[k0,count0] and not reach(W,n)>>n, (n,m0,W))
        if n <= 12:
            for m, row in enumerate(F):
                check(inclusion(n,m) == row[:2], (n,m,row))
        dual = distinct_dual(n)
        check(F[-1][0] == h, n)
        for m in range(h, n):
            x = n - m - 1
            check(dual[m] == F[m][0], (n, m, "dual"))
            cap = m - h + int(n % 2 == 0) + F[x][0]
            check(F[m][0] <= cap, (n, m))
            if F[m][0] < cap:
                fail.append((n, m, F[m][0], cap))
            check(R[m][0] == m - h + R[x][0], (n, m, "repeat"))
            A = R[x][2]
            s = reach(A, n, True)
            B = A + tuple(y if (s >> y) & 1 else n-y for y in range(x+1, (n+1)//2))
            check(len(set(B)) == R[m][0] and not reach(B, n, True) >> n, B)
            if m and m < n and R[x+1][0] != R[x][0]:
                endpoint.append((n, m))
        for c in grid:
            m = (c*n) // 1
            k, count, A = F[min(m, n-1)]
            A += tuple(range(n+1, m+1))
            check(not reach(A, n) >> n and (m < n or len(A) == m-(n+1)//2), A)
            print(n, c, m, len(A), count, A)
    first = [fail[0], next(z for z in fail if 2*z[1] > z[0]), next(z for z in fail if z[0]%2)]
    check(first == [(6,3,2,3),(8,5,3,4),(9,5,3,4)], first)
    check(endpoint[0] == (3,1) and next(z for z in endpoint if 2*z[1]>z[0]) == (5,3), endpoint)
    print("first deficits", first)
    for n, m, k, count in [(41,20,10,1),(42,21,8,85),(60,20,10,12)]:
        row = profiles(n, m)[m]
        check(row[:2] == [k, count], row)
        W = [A for A in combinations(range(1,m+1), k) if not reach(A,n) >> n]
        check(len(W) == count and row[2] in W, row)
        if n == 41:
            check(W == [tuple(range(2,21,2))], W)
        if n == 42:
            check(tuple(range(14,22)) in W, W)
        print(n, m, k, count, W)


def labelled(M, v, n):
    # State is the set of all generated points through time n.
    states = {frozenset([(0,0)]): 0}
    values = [0]
    for i in range(1, n):
        for g in range(M):
            for S, k in list(states.items()):
                T = S.union((u+i*j, (b+j*g)%M) for u,b in S for j in range(1,(n-u)//i+1))
                if (n,v) not in T:
                    states[T] = max(states.get(T, 0), k+1)
        values.append(max(states.values()))
    fixed = sum((2*g-v)%M == 0 for g in range(M))
    for m in range(n//2, n):
        size = M*(2*m-n+1)
        correction = fixed if n%2 == 0 else 0
        check(2*(values[m]-values[n-m-1]) == size-correction, (M,v,n,m))
    return len(values)-n//2


def cyclic():
    tests = sum(labelled(M,v,n) for M in range(1,5) for v in range(M) for n in range(1,7))
    print("labelled identities", tests)
    print("M v distinct count witness repeat V(3/4) via low theorem")
    for M in range(2,17):
        best = [[-1,0,()] for _ in range(M)]
        rep = [0]*M
        mask = (1 << M)-1
        for k in range(M+1):
            for A in combinations(range(M), k):
                s, g = 1, M
                for a in A:
                    s |= ((s << a) & mask) | (s >> (M-a))
                    g = gcd(g,a)
                for v in range(1,M):
                    if v % g:
                        rep[v] = k
                    if not (s >> v) & 1:
                        if best[v][0] < k:
                            best[v] = [k,0,A]
                        best[v][1] += 1
        for v in range(1,M):
            a = min(i for i in range(2,M+1) if M%i == 0 and v%i)
            k, count, A = best[v]
            fixed = sum((2*x-v)%M == 0 for x in range(M))
            check(fixed == (gcd(2,M) if v%gcd(2,M) == 0 else 0), (M,v))
            check(M//a == rep[v] <= k <= (M+fixed)//2, (M,v))
            check(best[gcd(M,v)][:2] == [k,count], (M,v))
            V = Q(1,4) + max(Q(1,20),Q(1,4*a))
            print(M,v,k,count,A,rep[v],V)
        if M == 8:
            check([row[:2] for row in best[1:5]] == [[4,6],[4,9],[4,6],[5,2]], best)
        if M == 3:
            check(rep[1]==1 and best[1][0]==2, best)
        if M == 13:
            check(best[1][:2] == [6,13], best)


def lp():
    edges = []
    for k in range(1,9):
        for A in combinations(range(1,9), k):
            if reach(A,14,True) >> 14 and not any(set(E) <= set(A) for E in edges):
                edges.append(A)
    check(edges == [(1,), (2,), (7,), (3,4), (3,5), (3,8), (4,5), (4,6), (6,8)], edges)
    x = [Q(int(i in (3,4,5,6,8)),2) for i in range(9)]
    check(sum(x)==Q(5,2) and all(sum(x[i] for i in E)<=len(E)-1 for E in edges), x)
    check(profiles(14,8,True)[8][0] == 2 and not reach((5,8),14,True)>>14, edges)
    check(profiles(14,5,True)[5][0]==1 and profiles(14,8)[8][0]==4, edges)
    for k in range(2,17):
        for m in range(2,100):
            P = sum(max(0,Q(1,k)-Q(j,m-1)) for j in range(m))*Q(1,m)
            check(P <= max(Q(1,k*m), Q(1,k*(k+1))), (k,m))
            area = sum(max(0,min(Q(1,k),Q(j,m))-Q(j,m+1)) for j in range(1,m+1))
            check(area <= Q(1,k*(k+1)) and (m!=k or area==Q(1,k*(k+1))), (k,m))
    check(Q(1,4)+Q(1,20)==Q(3,10)<Q(1,3)<Q(3,8), "continuum")
    dual = {(3,4):Q(1,2),(3,5):Q(1,2),(4,5):Q(1,2),(6,8):Q(1)}
    check(all(E in edges for E in dual) and sum(dual.values())==sum(x), dual)
    for i in (3,4,5,6,8):
        check(sum(v for E,v in dual.items() if i in E)==1, i)
    print("support edges",edges,"LP",sum(x),"integer",2)


def intervals():
    # Compact generators inside the three bands at cutoff 3/4.
    for denominator in (101, 1009, 10007):
        eps = Q(1,denominator)
        bands = [(Q(1,5)+eps,Q(1,4)-eps), (Q(2,5)+eps,Q(1,2)-eps), (Q(3,5),Q(3,4))]
        check(sum(b-a for a,b in bands)==Q(3,10)-4*eps, bands)
        check(5*min(a for a,b in bands)>1, denominator)
        for j in range(1,5):
            for terms in product(bands,repeat=j):
                check(sum(b for a,b in terms)<1 or sum(a for a,b in terms)>1, terms)
    check(Q(3,4)**2 > Q(1,4)+Q(1,4), "unequal label weights")
    check(2*Q(1,2)==1 and Q(2,3)>Q(1,2), "pair hypotheses")
    print("compact interval certificates passed")


def corr(v):
    return tuple(sum(a*b for a,b in zip(v,v[i:]+v[:i])) for i in range(len(v)))


def distribution(A, M):
    w = [0]*M
    for bits in product((0,1), repeat=len(A)):
        w[sum(x*b for x,b in zip(A,bits))%M] += 1
    z = [1]+[0]*(M-1)
    for x in A:
        x %= M
        z = [a+b for a,b in zip(z,z[-x:]+z[:-x])]
    check(w == z, A)
    return w


def spectral():
    for M,t,A,B in [(8,4,(0,1,5,6),(0,1,2,5)), (12,3,(3,4,11),(1,8,9))]:
        u,v = distribution(A,M),distribution(B,M)
        check(corr([int(i in A) for i in range(M)]) == corr([int(i in B) for i in range(M)]), M)
        check(corr(u)==corr(v) and (u[t],v[t])==(2,0), (u,v))
        check(M != 12 or sum(A)==sum(B)==18, M)
        print("spectral", M,t,A,B,u,v,corr(u))


def walsh():
    for M,t in [(8,4),(12,3)]:
        for A in ([(0,1,5,6),(0,1,2,5)] if M==8 else [(3,4,11),(1,8,9)]):
            N = 1 << len(A)
            G = [int(sum(a for i,a in enumerate(A) if b>>i&1)%M==t) for b in range(N)]
            W = [sum(y*(-1)**((b&s).bit_count()) for b,y in enumerate(G)) for s in range(N)]
            check(sum(x*x for x in W) == N*W[0] == N*distribution(A,M)[t], A)
    check(distribution([1],2)[0] and (2*0-1)%2 == (2*1-1)%2, "doubling")
    check(reach((1,3,5),9)>>9 and not reach((2,4,6,8),9)>>9, "nonmultiples")
    check(reach((2,4),6)>>6 and reach((1,2),3)>>3, "divisibility")
    check(reach((2,),2,True) == 5 and not reach((1,),2)>>2, "endpoints")
    for n in range(4,65,2):
        A = tuple(range(n//3,n//2+1))
        check(not reach(A,n)>>n and len(A)==(n+5)//6+1, (n,A))
    print("Walsh and boundary checks passed")


def ranges():
    for q in range(2,17):
        K = 72*q*q
        C, h, x = 7*K*K, 2*K*(K+1), 64*K**4
        check(4*x-8*K**4 > 2*x and 16*K*K > 2*(K+2*h)+1, q)
        check(2*h+K+q <= C and 5*q*(x//(2*q)-K-1) >= 2*x, q)
        check((2*C+4*q)*x <= x*x//(16*q*q), q)
        for b in range(1,q):
            A = tuple(1+j*q for j in range(b-1))+tuple(q-1+j*q for j in range(q-b-1))
            check(len(set(A))==q-2 and distribution(A,q)[b]==0, (q,b))
            for e in range(1,q):
                if b%gcd(q,e) == 0:
                    j = next(i for i in range(1,q) if (i*e-b)%q==0)
                    check(len({k*q+i*e for k in range(q) for i in range(j+1)})==q*(j+1),e)
    for n in range(7,150,6):
        check(n%2 and not (n+1)%2 and (n+1)%3, n)
    for n in [2**90-1,2**90,6*(2**90+1),12*(5*2**90+1)]:
        q = next(i for i in range(2,n+2) if n%i)
        K = 72*q*q
        C = 7*K*K
        x = n//(2*C+4*q)
        check(x >= 64*K**4 and (2*C+4*q)*x <= n <= x*x//(16*q*q), n)
        print("large n q core low high",n,q,x,x//q+q-2,n-x-1-n//2+int(n%2==0)+x//q)


if __name__ == "__main__":
    integers()
    cyclic()
    lp()
    intervals()
    spectral()
    walsh()
    ranges()
    print("PASS")
