#!/usr/bin/env python3
"""Standalone exact checks for stability, overlap, routing and related bounds.
No imported project code, saved LP solutions, numerical solvers or floats.
"""
from fractions import Fraction as Q
from itertools import product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def verify_capacity():
    from itertools import permutations, zip_longest
    from math import factorial

    # Coefficients in increasing powers. A proof on a whole ray, not a sample.
    class Poly(tuple):
        def __new__(cls, *xs):
            return super().__new__(cls, xs)

        def __add__(self, other):
            if not isinstance(other, Poly):
                other = Poly(other)
            return Poly(*(x+y for x, y in zip_longest(self, other, fillvalue=0)))

        __radd__ = __add__

        def __mul__(self, other):
            if not isinstance(other, Poly):
                return Poly(*(x*other for x in self))
            return sum((Poly(*([0]*i), *(x*t for x in self))
                        for i, t in enumerate(other)), Poly())

        __rmul__ = __mul__

        def __sub__(self, other):
            return self + (-1)*other

        def __pow__(self, n):
            return self*self**(n-1) if n else Poly(1)

    def positive(p):
        check(p[0] > 0 and min(p) >= 0, "positive coefficients on nonnegative ray")

    n = Poly(7, 1)
    u, v = 20*n-2, 20*n-31
    den = (v-20)*u*n*n
    b = (u-20)*v*n*n - (v-20)*u*(n-1)**2
    d = b - (u-20)*v*n*2
    for p in (den, b, d, 38*v*d*den-4*u*b*b,
              3*v*n*n-u*(3*n-2)*(n-1), v*n*n-u*(n-1)**2):
        positive(p)
    check(b[:4] == (188086, 91704, 14860, 800) and d[:3] == (8018, 2420, 180),
          "elimination numerator expansion")

    # Homogenize each log comparison on a closed interval z in [lo,hi]
    # via z=(lo+hi*x)/(1+x), including the leading term for infinity.
    def barrier(P, K, L, lo, hi):
        t = Poly(1, 1)
        z = Poly(lo, hi)
        h = t + z
        cost = P*h*h + K*h*t + L*t*t
        positive(h*h-2*cost if hi == 0 else 3*h*h*t-cost*(6*t+4*z))

    cs = [Q(0), Q(0), Q(1,8), Q(537,10000), Q(419,10000), Q(374,10000), Q(118,3382)]
    for n in range(2,7):
        c = cs[n]
        check(c >= Q(1,38), "base budgets")
        L = c*Q((n-1)**2,n*n)
        K = L*Q(3*n-2,n-1)
        P = Q(0)
        if n > 2:
            b, d = cs[n-1]-L, cs[n-1]*Q(n-2,n)-L
            check(b > 0 and d > 0, "small elimination")
            P = b*b/d/(2 if n == 3 else 1)
        barrier(P, K, L, -Q(1,n), 0)
        barrier(P, K, L, 0, Q(n-1,n))
    barrier(Q(1,4), Q(3,38), Q(1,38), -Q(1,6), 0)
    barrier(Q(1,4), Q(3,38), Q(1,38), 0, 1)
    print("A budgets n=2..6 and polynomial ray n>=7: c>=1/38; PSD 1/40, permanent 1/39")

    # A rational upper bound on exp(x), valid here for 0 <= x < 1.
    # exp(x) <= 1/(1-x). Check uniform, permutation, cyclic and dense kernels.
    for n in range(2, 7):
        for weights in ([1]*n, [1]+[0]*(n-1), [2,1]+[0]*(n-2), list(range(1,n+1))):
            A = [[Q(weights[(i+j)%n], sum(weights)) for j in range(n)] for i in range(n)]
            check(all(sum(row)==1 for row in [*A,*zip(*A)]), "two marginals")
            V = sum((a-Q(1,n))**2 for row in A for a in row)
            perm = Q(0)
            for pi in permutations(range(n)):
                term = Q(1)
                for i,j in enumerate(pi):
                    term *= A[i][j]
                perm += term
            check(0 <= V < 39 and perm*(1-V/39) >= Q(factorial(n),n**n), "permanent")
    print("A permanent 20 stochastic fixtures; row-only ((1,0),(1,0)) has permanent 0")
    # A change of signs cannot strengthen the norm of the full Walsh transform.
    for n in (8,16,64):
        H = [[(-1)**((i&j).bit_count()) for i in range(n)] for j in range(n)]
        check(all(sum(a*b for a,b in zip(x,y)) == n*(i==j)
                  for i,x in enumerate(H) for j,y in enumerate(H)), "Walsh orthogonality")
    check(1*0 + 0*1 == 0 < Q(1,2), "row-only obstruction")


def verify_quotient():
    # The asymmetric 32-state instance, expressed by legal coordinate deltas.
    nodes = list(product(range(4), range(4), range(2)))
    zero = (0,0,0)
    E = {}
    for s in nodes:
        x,y,m = s
        E[s,(x,y,1-m)] = Q(1)
        moves = [(0,-1,1),(0,1,1),(-1,0,2)] if m else [
            (-1,0,1),(1,0,1),(-1,-1,Q(3,2))]
        for a,b,c in moves:
            v = x+a,y+b,m
            if v in nodes:
                E[s,v] = Q(c)

    def verify_flow(edges, H, root):
        check(H[root]==0 and min(H.values())>=0, "primal sign")
        check(all(H[s]-H[t] <= c for (s,t),c in edges.items()), "primal cost")
        parents = {root:None}
        queue = [root]
        for t in queue:
            for (u,v),c in edges.items():
                if v==t and u not in parents and H[u]-H[v]==c:
                    queue.append(u)
                    parents[u]=t
        check(len(parents)==len(H), "tight paths")
        mass = {s:Q(int(s!=root)) for s in H}
        dual = {}
        for s in reversed(queue[1:]):
            t = parents[s]
            dual[s,t] = mass[s]
            mass[t] += mass[s]
        for u in H:
            net = sum(y*((s==u)-(t==u)) for (s,t),y in dual.items())
            check(net == (1-len(H) if u==root else 1), "dual divergence")
        check(min(dual.values())>0 and sum(edges[e]*y for e,y in dual.items())==sum(H.values()),
              "dual cost")

    def tower(order):
        H = dict.fromkeys(nodes, Q(0))
        for i in order:
            pi = {s:(s[i],s[2]) for s in nodes}
            cost = {}
            for (s,t),w in E.items():
                k = pi[s],pi[t]
                val = w-H[s]+H[t]
                cost[k] = min(val,cost.get(k,val))
            # Path relaxation, independently certified afterwards.
            h = {pi[zero]:Q(0)}
            for _ in range(8):
                for (s,t),w in cost.items():
                    if t in h:
                        h[s]=min(h.get(s,h[t]+w),h[t]+w)
            check(len(h)==8, "quotient coverage")
            verify_flow(cost,h,pi[zero])
            H = {s:H[s]+h[pi[s]] for s in nodes}
        return H

    x,y = tower((0,1)), tower((1,0))
    H = {s:max(x[s],y[s]) for s in nodes}
    check((sum(x.values()),sum(y.values()),sum(H.values()))==(88,76,Q(203,2)), "baseline")
    base = H.copy()
    rounds = []
    while True:
        slack = {(s,t):w+H[t]-H[s] for (s,t),w in E.items()}
        check(min(slack.values())>=0, "nonnegative reduced cost")
        locked = {zero}
        while True:
            add = {s for (s,t),q in slack.items() if q==0 and t in locked} - locked
            if not add:
                break
            locked.update(add)
        if len(locked)==len(nodes):
            break
        U = set(nodes) - locked
        price = min(w for (s,t),w in slack.items() if t in locked and s in U)
        check(price > 0, "nontrivial cut")
        for s in U:
            H[s] += price
        rounds.append((len(U),price,sum(H.values())))
    check(rounds == [(9,Q(1,2),106),(5,Q(1,2),Q(217,2))], "successive cuts")
    verify_flow(E,H,zero)
    r = [H[s]-base[s] for s in nodes if H[s]>base[s]]
    m = sum(r)/len(r)
    V = sum((x-m)**2 for x in r)/len(r)
    cost = sum((x-min(r))**2 for x in r)/len(r)
    check((m,V,cost) == (Q(7,9),Q(5,81),Q(5,36)) and cost==V+(V/(max(r)-m))**2,
          "one-sided floor attained")
    print("A quotient 203/2 -> 106 -> 217/2, tight dual; 9-state residual MSE=5/36 vs 5/81")


def verify_overlap():
    # Inward coordinates. Derive every input row directly from the word.
    a = list(map(int, "1111101000010000001010001111111100"))
    R = (4,6,15,17,18,19,28,30)
    K = (-15,-13,-12,-11,-10,-8,3,4,5,6,8)
    L = len(a)
    sig = [1-2*x for x in a]

    def cross(x,y,k):
        return sum(x[i]*y[i+k] for i in range(max(0,-k), min(len(x),len(x)-k)))

    def overlap(x,k):
        return cross(x,[1-z for z in x],k)

    counts = {k:overlap(a,k) for k in range(1-L,L)}
    check(sum(a)==17 and max(counts.values())==8 and
          tuple(k for k in counts if counts[k]==8)==K, "original contacts")
    def linear(i,k):
        return sig[i]*((1-a[i+k] if 0<=i+k<L else 0)-(a[i-k] if 0<=i-k<L else 0))
    rows = {k:tuple(linear(i,k) for i in R) for k in K}
    check(rows[-10]==(0,)*8 and rows[-12]==(0,1,-1,0,1,0,-1,0)
          and rows[-8]==(0,0,1,0,0,-1,0,-1)
          and rows[3]==(0,0,0,0,-1,1,1,0), "cubic upper slopes")
    check(tuple(x+y-sig[i] for x,y,i in zip(rows[4],rows[6],R))==(0,1,0,0,0,0,1,3),
          "balanced slope 4+6")
    pairs = {k:tuple((i,i+k) for i in R if i+k in R) for k in (-12,-10,-8,3,4,6)}
    check(pairs=={-12:((18,6),(30,18)), -10:((28,18),), -8:(), 3:((15,18),),
                  4:((15,19),),6:()}, "quadratic contact supports")

    # Derivative with respect to fractional lag. Left and reflected right strips.
    first, last = (Q(1,3),Q(1,3),0,Q(2,3)), (0,0,1,Q(1,3))
    middle = (Q(2,3),Q(2,3),0,0)
    P, T = (0,1,0,1), (1,0,1,0)
    active = (4,15,18,19)
    def derivative(k,left,right):
        return sum(sig[i]*(r*((1-a[i+k+1] if 0<=i+k+1<L else 0)
                             -(1-a[i+k] if 0<=i+k<L else 0))
                      -l*((a[i-k-1] if 0<=i-k-1<L else 0)
                          -(a[i-k] if 0<=i-k<L else 0)))
                   for i,l,r in zip(active,left,right))
    expected = [(-1,2,0,0,3,1),(0,-3,0,-3,0,0),(-1,0,2,0,3,1),
                (0,-1,0,-3,3,1),(0,-1,-2,3,-9,-3),(-2,3,2,3,3,1)]
    for k,data in zip([j for j in K if j+1 in K],expected,strict=True):
        got = [sum(linear(i,k) for i in active)]
        for p,q in ((first,last),(middle,middle),(P,T),(T,P),(last,first)):
            check(sum(p)==sum(q) and sum(sig[i]*(l+r) for i,l,r in zip(active,p,q))==0,
                  "reflected pair conditions")
            got.append(3*derivative(k,p,q))
        check(tuple(got)==data, "interior slopes")
    # The x17 compensation is the reflection of x28 plus a constant.
    for m,b in ((1,0),(0,1)):
        vel = (6*b,0,2*b,2*m+8*b,m+b,0,m,3*b)
        check(sum(sig[i]*z for i,z in zip(R,vel))==0, "second balance")
        check([sum(c*z for c,z in zip(rows[k],vel)) for k in (-12,-8,3,4,6,-10)]
              ==[-b,-b,-b,m+10*b,-b,0], "second slopes")

    def distance(x, i, j):
        return x[i+j]-x[i] if 0<=i+j<len(x) else 0

    # Modular rank 33 witnesses for both native distance spaces.
    for parity in (1,-1):
        mat = [[distance(a,i,j)+parity*distance(a,i,-j) for j in range(1,L)]
               for i in range(L)]
        for j in range(L-1):
            pivot = next(i for i in range(j,L) if mat[i][j]%1009)
            mat[j], mat[pivot] = mat[pivot],mat[j]
            for i in range(j+1,L):
                mat[i] = [(p*mat[j][j]-q*mat[i][j])%1009 for p,q in zip(mat[i],mat[j])]
        check(all(mat[j][j]%1009 for j in range(L-1)), "native distance rank")

    # On thirds use a new second direction and solve the exchange equations
    # directly for the complement. Coefficients are in units of the reserve.
    n = L*3
    orig = [x for x in a for _ in range(3)]
    w = [0]*n
    for i,vals in zip(active,((-1,-2,0),(1,2,0),(0,0,-3),(2,0,1))):
        w[3*i:3*i+3] = vals
    y = [Q(0)]*n
    for i,c in zip(R,(6,0,2,58,51,0,0,3)):
        y[3*i:3*i+3] = [sig[i]*Q(c,100)]*3
    y[86] = -Q(3,2)
    y[51] += Q(3,2)
    t = Q(1,8192)
    prof = [z+t*h+t*t*k for z,h,k in zip(orig,w,y)]
    check(min(prof)>=0 and max(prof)<=1 and sum(prof)==51, "balanced box")
    check(sum(w) == sum(y) == 0, "balance at both orders")
    check(all((1-2*z)*h >= 0 and (1-2*z)*k >= 0 for z,h,k in zip(orig,w,y)),
          "inward directions over the full interval")

    # Use integer lag indices in units of one third of a cell.
    red = (orig, w, y)
    blue = ([1-z for z in orig], [-h for h in w], [-k for k in y])

    def overlap_coefficients(lag):
        coeffs = [Q(0)] * 5
        for i, left in enumerate(red):
            for j, right in enumerate(blue):
                coeffs[i+j] += cross(left, right, lag) / Q(3)
        return coeffs

    peak_coeffs = overlap_coefficients(-30)
    check(peak_coeffs == [8, 0, 0, -Q(3,2), -Q(51,200)], "cubic peak polynomial")
    for lag in range(1-n, n):
        if lag == -30:
            continue
        gap = [a-b for a,b in zip(peak_coeffs, overlap_coefficients(lag))]
        leading = next((i for i, c in enumerate(gap) if c), None)
        check(leading is not None, f"distinct peak polynomial at lag {lag}")
        tail = gap[leading+1:]
        check(gap[leading] > sum(abs(c)*t**i for i,c in enumerate(tail, 1)),
              f"peak over the full interval at lag {lag}")

    matrix = [[distance(orig,i,j)+distance(orig,i,-j) for j in range(1,n)] for i in range(n)]
    table = [list(map(Q,row))+[-Q(h),-Q(k)] for row,h,k in zip(matrix,w,y)]
    pivots = []
    for j in range(n-1):
        k = len(pivots)
        loc = next((i for i in range(k,n) if table[i][j]),None)
        if loc is None:
            continue
        table[k],table[loc] = table[loc],table[k]
        p = table[k][j]
        table[k] = [z/p for z in table[k]]
        for i in range(k+1,n):
            if table[i][j]:
                table[i] = [u-table[i][j]*v for u,v in zip(table[i],table[k])]
        pivots.append(j)
    def exchange_correction(rhs, direction):
        correction = [Q(0)] * (n-1)
        for k in reversed(range(len(pivots))):
            row = table[k]
            correction[pivots[k]] = row[rhs] - sum(a*b for a,b in zip(row,correction))
        check(all(sum(a*b for a,b in zip(row,correction)) == -value
                  for row,value in zip(matrix,direction)), "exchange direction")
        return correction

    check(len(pivots) == 99, "fine distance rank")
    first_correction = exchange_correction(-2, w)
    second_correction = exchange_correction(-1, y)
    reserve = Q(1,51)
    check(all(z + reserve*sum(row) == 1-z for row,z in zip(matrix,orig)), "uniform reserve")
    check(all(t*abs(h) + t*t*abs(k) < reserve
              for h,k in zip(first_correction,second_correction)), "positive exchange over the full interval")
    coeff = [reserve+t*h+t*t*k for h,k in zip(first_correction,second_correction)]
    check(all(x+sum(v*y for v,y in zip(row,coeff))==1-z
              for x,z,row in zip(orig,prof,matrix)), "every complementary height")
    peak = max((overlap(prof,k)/3,k) for k in range(1-n,n))
    gain = 8-peak[0]
    check(peak[1]==-30 and gain==Q(3,2)*t**3+Q(51,200)*t**4, "all signed lags")
    check(gain>12288*(t**4+3*t**6), "strict local gain factor")
    print(f"A 34-cell restricted real peak={peak[0]}, drop={gain}, ratio drop={gain/17}")
    print("A 34-cell exchange ranks=33/33/99; full 203 knots; drop factor >12288")


def verify_tax():
    def budget(D,b,v):
        a = v/b if D<=4*b else min(v/b, D*D/(2*D-8*b))
        A, B = D+2*a, D-2*b
        c = D*(D*A-4*a*B)/(A**3*B**2)
        m = -2*a*D/A**3+2*a*c
        H = a*b*(D*D+4*a*b)/(A**2*B**2)
        def f(x):
            return (x/(D-2*x))**2
        check(B>0 and c>=0 and a*b<=v and c*(v-a*b)==0, "dual price")
        for x in [-a,b]+[b-Q(j,7) for j in range(70)]:
            T = D-2*x
            gap = 2*D*(x+a)**2*(b-x)*((D*A-4*a*B)*T+D*A*B)/(A**3*B**2*T**2)
            check(H+m*x+c*(x*x-a*b)-f(x)==gap>=0, "quadratic majorant")
        check((a*f(b)+b*f(-a))/(a+b)==H, "sharp adversary")
        check(H < v/B**2 or v==0, "strict vs worst denominator")
        return H
    D,b = Q(9,2),Q(1,4)
    for d in (Q(1),D,Q(17,4)):
        for cap in (d/10,d/4,2*d/5):
            for v in (Q(0),Q(1,12),Q(1),Q(20)):
                budget(d,cap,v)
    thresh = Q(1,400)
    wins = [budget(D,b,Q(1,12*n))<thresh for n in range(1,21)]
    check(wins == [False]+19*[True], "sample threshold")
    H = budget(D,b,Q(1,24))
    check(H < thresh < Q(1,24)/(D-2*b)**2, "two versus three")
    law = ((Q(-1,3),Q(3,7)),(b,Q(4,7)))
    check(sum(p*x for x,p in law)==0 and sum(p*x*x for x,p in law)==Q(1,12), "sample law")
    # U^2 independent of Z, E=-Z/U. Check A,B,C without square roots.
    energy = ((Q(1,8),Q(185,216)),(Q(217,8),Q(31,216)))
    check(sum(u*p for u,p in energy)==4 and sum(p for u,p in energy)==1 and
          sum((Q(1,4)+x)**2*p*q/u for u,p in energy for x,q in law)==1, "E1 realization")
    for n in (1,2):
        tax = Q(0)
        for seq in product(law,repeat=n):
            err = sum(y for y,_ in seq)/n
            wt = Q(1)
            for _,p in seq:
                wt *= p
            c = Q(1,4)+err
            g = (4-c)/(5-2*c)
            risk = lambda z: 4-Q(15,2)*z+D*z*z
            check(risk(g)-risk(Q(5,6))==2*(err/(D-2*err))**2, "fitted tax")
            tax += wt*(err/(D-2*err))**2
        check((tax<thresh)==(n==2) and tax<=budget(D,b,Q(1,12*n)), "tested law")
    print(f"C capped tax v=1/24: sharp={H} < 1/400 < 1/384; iid guarantee n=2 vs 3")


def verify_b():
    """Independent integers and Fractions. No portal modules or saved pivots."""
    from collections import Counter
    from fractions import Fraction as Q
    from itertools import product
    from math import isqrt

    check(5 - Q(11, 8)**5 == Q(2789, 32768), "Green scalar margin")

    # Odd sieve. Index i represents 2i+1. The numerical checks use 1-based primes.
    cap = 3_430_000
    composite = bytearray(cap // 2)
    for i in range(1, (isqrt(cap)+1)//2):
        if not composite[i]:
            p = 2*i+1
            first = (p*p)//2
            composite[first::p] = bytes([1])*len(composite[first::p])
    ps = [0, 2] + [2*i+1 for i in range(1, cap//2) if not composite[i]]
    J, N = 80_000, 245_324
    check((ps[J+1], ps[N+1]) == (1020389, 3426557), "prime endpoints")
    L, U = Q("6.792337851902163"), Q("6.792337851902164")
    c = Q("6.792")
    scale = 10**48
    shift = int(scale*c)
    check(shift == scale*c and L < U < 7, "prime shifts")
    # Upper Taylor coefficients of reciprocal pivots. Each integer represents
    # a multiple of 1/scale. The constant coefficient of the pivot rounds down.
    def ceil_div(x, y):
        return -((-x)//y)

    b = [0]*5
    moment = 0
    for j in range(1, J+1):
        p, q = ps[j], ps[j+1]
        edge2 = (ps[j-1]*q)**2
        diag = q*q + (p*p if j < J else -p)
        d = scale*diag - shift - edge2*b[0]
        check(d > 0, "positive lower pivot")
        a = [0, scale + edge2*b[1], edge2*b[2], edge2*b[3], edge2*b[4]]
        b = [ceil_div(scale**2, d)]
        for k in range(1, 5):
            b.append(ceil_div(sum(a[i]*b[k-i] for i in range(1, k+1)), d))
        moment += ceil_div(sum(i*a[i]*b[4-i] for i in range(1, 5)), scale)
    margin = 1 - Q(moment, scale)*(L-c)**4
    check(margin > Q(1, 10**12), "shifted inverse fourth moment")
    # Upper pivots give domination by a completed-square form with negative end.
    shift = int(scale*U)
    check(shift == scale*U, "exact upper shift")
    d = 1
    for j in range(1, N+1):
        p, q = ps[j], ps[j+1]
        d = scale*(p*p + q*q) - shift - (scale*ps[j-1]*q)**2//d
        check(d > 0 if j < N else d < 0, "upper form sign")
    check((L-c)**2 * (1/(U-c)**2 + 1/(39-c)**2) > 1, "S2 insufficient")
    print("B prime infimum in (6.792337851902163, 6.792337851902164), J=80000 N=245324")
    # For each sign choice on G8 the all-ones probe is cyclic. Work on G8
    # with the signed probe instead, reducing its Krylov columns modulo 1009.
    for mask in range(256):
        v = [1-2*((mask >> i)&1) for i in range(8)]
        basis = {}
        for _ in range(8):
            w = [z % 1009 for z in v]
            for i in range(8):
                if not w[i]:
                    continue
                if i not in basis:
                    basis[i] = [(z*pow(w[i], -1, 1009)) % 1009 for z in w]
                    break
                w = [(z-w[i]*u) % 1009 for z, u in zip(w, basis[i])]
            v = [0]+v+[0]
            v = [((ps[i]**2+ps[i+1]**2)*v[i] - ps[i-1]*ps[i+1]*v[i-1]
                  - ps[i]*ps[i+2]*v[i+1]) % 1009 for i in range(1,9)]
        check(len(basis) == 8, "G8 cyclic probe")

    # Machin enclosure, then two form comparisons with fixed hopping.
    def atan_sum(q, terms):
        return sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(terms))

    pi_lo = 16*atan_sum(5, 36) - 4*atan_sum(239, 13)
    pi_hi = 16*atan_sum(5, 37) - 4*atan_sum(239, 12)
    P = 10**48
    pi_a = Q((P*pi_lo)//1, P)
    pi_b = pi_a + Q(1, P)
    check(3 < pi_a <= pi_lo < pi_hi < pi_b < 4, "pi enclosure")
    t = 13/(4*pi_b)
    error = 2*(13/(4*pi_a)-t)

    def tail_count(e, lower, order):
        kappa = 8*(pi_a if lower else pi_b)/13
        E = e + (error if lower else -error)
        diag = lambda i: kappa*i*(i+2)-E
        d8, d9, d10 = map(diag, (8, 9, 10))
        check(d8 > 2*t > 0, "positive Jacobi tail")
        r2 = (2*t/d8)**2
        m2 = t*t/(d8*d9)
        m4 = m2*m2 + m2*t*t/(d9*d10)
        series = 1 + (m2 if order == 4 else 0)
        series += (m4 if order == 4 else m2)/(1-r2 if lower else 1)
        # Leading determinants of rows 0,...,7 after the boundary correction.
        u, v = Q(0), Q(1)
        count = 0
        for i in range(8):
            diagonal = diag(i) - (t*t*series/d8 if i == 7 else 0)
            u, v = v, diagonal*v - t*t*u
            check(v != 0, "Jacobi minor")
            count += int(u*v < 0)
        return count

    z0 = -181012705094406968026663790072693
    z1 = 5870112655752759558106429198333219
    for h, count in zip((z0, z0+1, z1, z1+1), (0, 1, 1, 2)):
        e = Q(h, 10**33)
        check([tail_count(e, l, 4) for l in (False, True)] == [count]*2, "Jacobi S4")
        check([tail_count(e, l, 2) for l in (False, True)] ==
              ([0,1] if h < 0 else [1,2]), "Jacobi S2 ambiguity")
    check(Q(z1-z0, 10**33) == Q("6.051125360847166526133092988405912"), "gap center")
    print("B G8 cyclic probes=256/256; Jacobi gap 6.051125360847166526133092988405912 +/- 1e-33 (strict)")

    def walsh(row):
        return [sum(v*(-1)**((i & k).bit_count()) for i, v in enumerate(row))
                for k in range(len(row))]

    def probe(row):
        n = len(row)
        w = walsh(row)
        for r in (1, 2, 4):
            h = [v**r for v in w]
            # Apply convolution to (1 - 2 delta_0) by row sums and first column.
            m = sum(row)
            s = sum((1-2*(i == 0))*(m-2*v) for i, v in enumerate(row))
            check(s == (n-4)*h[0] + 4*row[0] and sum(h) == n*row[0], "switched moment")
            if r < 4:
                row = [sum(row[i]*row[i^j] for i in range(n)) for j in range(n)]
        return w

    phases = balanced = 0
    for dim in range(5):
        n = 2**dim
        monomials = [[1-2*((x&m) == m) for x in range(n)]
                     for m in range(n) if m.bit_count() <= 2]
        overlaps = walsh([-1]+[1]*(n-1))
        check(overlaps == [n-2]+[-2]*(n-1), "universal probe")
        row = [1]*n
        for index in range(2**len(monomials)):
            if index:
                toggle = (index & -index).bit_length()-1
                row = [a*b for a,b in zip(row,monomials[toggle])]
            w = probe(row)
            radical = sum(all(row[x^y]*row[x] == row[y]*row[0] for x in range(n))
                           for y in range(n))
            check(max(z*z for z in w) == n*radical and
                  sum(z**4 for z in w) == n**3*radical, "Gauss singular moments")
            phases += 1
            balanced += int(w[0] == 0)
    check((phases,balanced) == (2198,948), "Boolean census")
    check(len({tuple(sorted(walsh(r))) for r in
               ([1,1,1,-1], [1,-1,-1,-1])}) == 1, "opposite Gauss signs")
    # J4-I4. Select an odd submask in each row, then impose column parity.
    carry = [0]*256
    choices = [[x for x in range(16) if x.bit_count()%2 and not x&(1<<i)] for i in range(4)]
    for rows in product(*choices):
        cols = [sum((x>>i)&1 for x in rows) for i in range(4)]
        if all(y%2 for y in cols):
            code = sum(1<<i for i,x in enumerate(rows) if x.bit_count() == 3)
            code += sum(16<<i for i,y in enumerate(cols) if y == 3)
            carry[code] += 1
    g = walsh(carry)
    check(Counter(g) == {0:26,8:176,16:52,32:2}, "J4-I4 Gauss distribution")
    check(probe(g) == [256*v for v in carry] and carry[0] == 9, "carry Gram")
    print(f"B Boolean phases={phases}, balanced={balanced}; J4-I4 Gauss counts 0:26 8:176 16:52 32:2; covers=9")


def verify_c():
    """Unnormalized Walsh eigenvalues of random Boolean Cayley convolution."""
    from collections import Counter
    from fractions import Fraction as Q
    from itertools import product
    from math import comb

    # Verify matrix exchange directly against two families of Frobenius squares.
    def mul(a, b):
        return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)

    def gap(a, b):
        return sum((x-y)**2 for r,s in zip(a,b) for x,y in zip(r,s))

    def powers(a):
        eye = tuple(tuple(int(i == j) for i in range(len(a))) for j in range(len(a)))
        p = [eye]
        for _ in range(8):
            p.append(mul(p[-1],a))
        return p

    matrices = (((0, 1), (1, 0)), ((1, 0), (0, -1)), ((1, 2), (2, 3)),
                ((Q(1,3), Q(2,5)), (Q(2,5), Q(-1,7))))
    for x, y, d in product(matrices, repeat=3):
        left, right = powers(x), powers(y)
        for k in range(1, 5):
            v = [mul(mul(left[r], d), right[k-r]) for r in range(k+1)]
            tr = []
            for r in range(2*k+1):
                p = mul(mul(d, left[r]), mul(d, right[2*k-r]))
                tr.append(p[0][0]+p[1][1])
            sos = sum(gap(a,b) for a,b in zip(v, v[1:]))
            sos += 2*sum((r+1)*(k-1-r)*gap(v[r], v[r+2]) for r in range(k-1))
            check((2*k+1)*(tr[0]+tr[-1])-2*sum(tr) == sos >= 0, "C rational exchange")
    print("C exchange 64 symmetric triples x k=1..4, exact Frobenius gaps")

    # m signed summands in each of four equal cells. Record the first three
    # coefficients for joining the two halves of an independent quadruple.
    def cells(m):
        terms = [(m - 2 * j, comb(m, j)) for j in range(m + 1)]
        marg = [Counter() for _ in range(4)]
        partial = Counter()
        for (x, i), (y, j), (z, k), (w, l) in product(terms, repeat=4):
            rows = (x+y+z+w, x+y-z-w, x-y+z-w, x-y-z+w)
            mass = i*j*k*l
            partial[rows[:3]] += mass
            low = 4*m
            for hist, score in zip(marg, rows):
                low = min(low, abs(score))
                hist[low] += mass
        return marg, partial

    def joint(n):
        marg, _ = cells(n//4)
        _, half = cells(n//8)
        # The triple law is invariant under all eight sign switches.
        abs_half = Counter()
        for (a, b, c), mass in half.items():
            check(half[abs(a), abs(b), abs(c)] == mass, "C triple sign symmetry")
            abs_half[abs(a), abs(b), abs(c)] += mass
        independent = Counter()
        for (a, b, c), mass in abs_half.items():
            for (x, y, z), ways in half.items():
                low = min(abs(a+x), abs(a-x), abs(b+y), abs(c+z))
                independent[low] += mass*ways
        check(all(sum(h.values()) == 2**n for h in marg+[independent]), "C block total")
        return marg+[independent]

    # Exact five-row and six-row intersections on 64 signs above 64/3.
    def high(q, t):
        blocks = []
        for v in product((-1, 1), repeat=4):
            x = (1,) + v
            if q == 6:
                x += ((-1)**v.count(-1),)
            blocks.append(x if sum(x) > 0 else tuple(-i for i in x))
        check(all(4*sum(c) == 24 for c in zip(*blocks)), "C majority baseline")
        budget = q*(24-t)//2
        def visit(start, left, loss):
            count = int(all(24-2*y >= t and (24-2*y-t)%4 == 0 for y in loss))
            for j in range(start, len(blocks)):
                v = blocks[j]
                for r in range(1, min(4, left//sum(v))+1):
                    count += comb(4, r)*visit(j+1, left-r*sum(v),
                                             tuple(y+r*z for y, z in zip(loss, v)))
            return count
        result = 32*visit(0, budget, (0,)*q)
        check(result == (32 if t == 24 else {5:610304,6:32768}[q]), "C high intersections")
        return result

    # Integrate 1 - product(1 - n_i/r) from the first four binomial moments.
    def envelope(m, L):
        def value(a, b, c, d):
            prod = a*b*c*d
            def numerator(x):
                return prod-(a-x)*(b-x)*(c-x)*(d-x)
            v = [numerator(x) for x in range(5)]
            total = 0
            for j in range(1, 5):
                v = [y-x for x, y in zip(v, v[1:])]
                total += m[j-1]*v[0]
            return Q(total, prod)
        hi = min(value(1, L, a, a+1) for a in range(1, max(2, L)+1))
        lo = max(value(a, a+1, b, b+1) for b in range(1, max(3, L)+1)
                 for a in range(1, b+1))
        return max(0, lo), hi

    def direct(n):
        # Independent Gray-code enumeration, adding one character at a time.
        W = [[(-1)**((i & j).bit_count()) for j in range(n)] for i in range(n)]
        values = [sum(row) for row in W]
        counts = Counter()
        for k in range(1 << n):
            if k:
                p = (k & -k).bit_length()-1
                delta = 2 if (k >> (p+1)) & 1 else -2
                values = [v+delta*w for v, w in zip(values, W[p])]
            ways = Counter(map(abs, values))
            check(sum(a*a*b for a, b in ways.items()) == n*n, "C full Parseval")
            check(len({x%4 for x in ways}) == 1, "C residue class")
            counts[max(ways)] += 1
        return counts

    for n in (8, 16, 64):
        h = joint(n)
        mass = 1 << n
        exact = direct(n) if n < 64 else None
        bounds = {}
        for t in range(2, n+1, 2):
            r = t % 4
            def tail(hist):
                return sum(v for k, v in hist.items() if k >= t and k%4 == r)
            m = [comb(n, j)*tail(h[j-1]) for j in range(1, 4)]
            m.append((comb(n, 3)//4)*(tail(h[3]) + (n-4)*tail(h[4])))
            cap = min(n, n*(n-r*r)//(t*t-r*r)) if t > r else n
            lo, hi = envelope(m, cap)
            hi = min(hi, m[0], mass//2)
            if max(0, t-4)**2 < n:
                lo = mass//2
            if n == 64 and t >= 22:
                fifth = 64*63*62*60*56//120
                m.extend([fifth*high(5, t), (fifth//6)*high(6, t)] if t <= 24 else [0, 0])
                occupancy = [sum((-1)**(j-i)*comb(j, i)*m[j-1]
                                 for j in range(i, 7)) for i in range(1, 7)]
                z = sum(occupancy)
                check(min(occupancy) >= 0 and lo <= z <= hi, "C circuit inversion")
                lo = hi = z
            # Every orbit of pointwise multiplication by signed characters has size 2n.
            orbit = 2*n
            lo = -((-lo)//orbit)*orbit
            hi = (hi//orbit)*orbit
            check(0 <= lo <= hi <= mass//2, "C tail interval")
            if exact is not None:
                check(lo == hi == tail(exact), "C exhaustive max law")
            bounds[t] = (lo, hi)
        if n == 64:
            tail22 = Q(bounds[22][0]+bounds[24][0], mass)
            check(tail22 == Q(15852649790246719, 36028797018963968), "C W64 peak tail")
            print(f"C W64 Pr(peak>=22)={tail22}")
            print("C W64 parity-tail counts t=18,20,22,24", " ".join(
                f"{t}=[{lo},{hi}]" for t, (lo, hi) in bounds.items() if 18 <= t <= 24))
        for k in range(1, 5):
            ends = [Q(sum((t**(2*k)-max(0,t-4)**(2*k))*b[j] for t,b in bounds.items()),
                      mass) for j in range(2)]
            trace = Q(n*sum(comb(n,j)*(n-2*j)**(2*k) for j in range(n+1)), mass)
            check(ends[0] <= ends[1] < trace <= n*(2*k*n)**k, "C strict trace improvement")
            if n == 64:
                small, large = [(444, 449), (217785, 219593), (117609871, 118351507),
                                (70370861899, 70652781267)][k-1]
                check(small < ends[0] <= ends[1] < large, "C W64 published bounds")
            print(f"C W{n} p={2*k} peak=[{ends[0]},{ends[1]}] trace={trace}")


def verify_d():
    """Truth-table repairs, the singular four-bit example and marked Gram closure."""
    from collections import Counter
    from fractions import Fraction as Q
    from functools import lru_cache, reduce
    from itertools import product
    from math import comb, factorial
    from operator import xor

    for n in (3, 4):
        # Build the complete lookup by evaluating ANF monomials, no Walsh tests.
        size = 1 << n
        domain = range(size)
        degree = {0: 0}
        for m in domain:
            monomial = sum(1 << i for i in domain if (i & m) == m)
            degree.update({t ^ monomial: max(d, m.bit_count()) for t, d in degree.items()})
        check(len(degree) == 1 << size, "D ANF bijection")
        polar = {}
        rank = {}
        for t, d in degree.items():
            if d <= 2:
                rows = tuple(sum((((t >> (i ^ j)) ^ (t >> i) ^ (t >> j) ^ t) & 1) << j
                                 for j in domain) for i in domain)
                polar[t] = rows
                rank[t] = {1: 0, 4: 2, 16: 4}[len(set(rows))]
        kinds = Counter()
        for t, d in degree.items():
            v = reduce(xor, (i for i in domain if t >> i & 1), 0)
            odd = t.bit_count() % 2
            check(odd == (d == n), "D top parity")
            if n == 4 and not odd:
                check((d <= 2) == (v == 0), "D even syndrome")
            if d <= 2:
                kinds["quadratic"] += 1
                continue
            if n == 4 and odd:
                q = t ^ (1 << v)
                check(q in rank, "D unique correction")
                kinds["single" + str(rank[q])] += 1
                continue
            if n == 3:
                near = [t ^ (1 << i) for i in domain]
                constant = True
            else:
                near = [t ^ (1 << i) ^ (1 << (i ^ v)) for i in domain if i < (i ^ v)]
                derivative = sum((((t >> i) ^ (t >> (i ^ v)) ^ t ^ (t >> v)) & 1) << i
                            for i in domain)
                check(all(polar[q][v] == derivative for q in near), "D contraction")
                constant = (derivative == 0)
            check(len({polar[q] for q in near}) == 8, "D eight distinct forms")
            profile = Counter(rank[q] for q in near)
            check(profile == ({0: 1, 2: 7} if constant else {2: 4, 4: 4}), "D rank profile")
            kinds["constant" if constant else "varying"] += 1
        check(kinds == ({"quadratic": 128, "constant": 128} if n == 3 else {
            "quadratic": 2048, "constant": 3840, "varying": 26880,
            "single0": 512, "single2": 17920, "single4": 14336}), "D census")
    print("D ANF 3-bit=128+128 4-bit=2048+3840+26880+32768 repair-ranks=1:7:0|0:4:4")

    # F4 in polynomial basis (1,w) with w^2=w+1.
    def mul(x, y):
        return (x if y & 1 else 0) ^ ((x * 2 ^ (7 if x & 2 else 0)) if y & 2 else 0)

    V = range(16)
    F = []
    J = []
    for x in V:
        a, b = divmod(x, 4)
        F.append(8 * int(a != 0) + 4 * int(b != 0) + mul(a, mul(b, b)))
        J.append(4 * mul(2, a) + mul(3, b))
    check(F[0] == 0 and sorted(Counter(F).values()) == [1, 3, 3, 3, 3, 3], "D fibers")
    check(all(J[J[x]] ^ J[x] ^ x == 0 for x in V), "D order three")
    check({F[x] ^ F[J[x]] for x in V} == set(range(4)), "D projection obstruction")
    P = [[F[x] ^ F[y] ^ F[x ^ y] for y in V] for x in V]
    check(all(P[x][y ^ z] == P[x][y] ^ P[x][z] for x, y, z in product(V, repeat=3)),
          "D polarization")
    def bits(f):
        return [sum(((mask & f(x, y)).bit_count() % 2) << (16*x+y)
                    for x, y in product(V, repeat=2)) for mask in V]
    X, Y, Z = bits(lambda x,y: F[x]), bits(lambda x,y: F[y]), bits(lambda x,y: P[x][y])
    vals = Counter(256 - 2 * (a ^ b ^ c).bit_count() for a,b,c in product(X,Y,Z))
    check(vals == {-128: 15, -32: 1500, 16: 2320, 64: 260, 256: 1}, "D Sq census")
    print("D m=2 Sq histogram", sorted(vals.items()))

    # Symmetrize the harness coefficient functional before evaluating either
    # orientation. Entries are orientation weights times 48 with digits in B,A,C order.
    weights = {0:2, 1:8, 100:8, 11:24, 101:24, 12:48, 22:48, 111:48, 112:48,
               211:48, 3:-24, 13:-48, 103:-24, 202:-48, 300:-24, 301:-24}
    fact = factorial
    @lru_cache(None)
    def triangle(a,p,q):
        return Q(fact(a)*fact(p), fact(a+p+1) * (a+p+q+2) * 2**(a+p+q+2))

    @lru_cache(None)
    def diag(a,p,q):
        return Q(fact(a)*fact(p+q), fact(a+p+q+2)*2**(a+p+q+2))

    @lru_cache(None)
    def first(a,b,p,q):
        # Vandermonde convolution of the two binomial factors.
        m = a+b+p+q+3
        return Q(fact(a)*fact(b)*fact(p)*fact(q) *
                 sum(comb(a+b+1,a-i)*comb(p+q+1,p+1+i) for i in range(a+1)),
                 (2**m)*fact(m))

    @lru_cache(None)
    def second(a,b,p,q):
        m = a+b+p+q+3
        return Q(fact(a)*fact(b)*fact(p)*fact(a+p+q+1), fact(a+p+1)*fact(m)*2**m)

    def kernel(j,c,k,d):
        # First detector in H, second in K. All powers unscaled here.
        acc = Q(0)
        for e, mult in weights.items():
            indices = (e//100, e//10 % 10, e % 10)
            for h,l,r in product(range(2), repeat=3):
                u,v,w = indices[0]-h, indices[1]-l, indices[2]-r
                if min(u,v,w) < 0 or v*w or (not d and (v+w)) or (not c and u):
                    continue
                p,q = j-1+h,k-1+l+r
                scale = Q(mult,48) * (1 if h else j) * (k,1,Q(1,k+1))[l+r]
                i, m = c-1+u, d-1+v+w
                left, right = Q((-1)**u,fact(u)), Q((-1)**(v+w),fact(v+w))
                if not d:
                    contrib = left*triangle(i,p,q) - (diag(i,p,q) if not u else 0)
                elif not c:
                    contrib = right*triangle(m,q,p) - (diag(m,p,q) if not (v+w) else 0)
                else:
                    contrib = left*right*(first(i,m,p,q) + first(m,i,q,p))
                    if not (v+w):
                        contrib -= left*second(i,m,p,q)
                    if not u:
                        contrib -= right*second(m,i,q,p)
                    if not (u+v+w):
                        length = c+d+p+q+1
                        contrib += (Q(fact(i)*fact(m)*fact(p+q), fact(length)*2**length)
                                    + diag(c+d-1,p,q))
                acc += scale*contrib
        return acc

    def gram(a,b):
        j,c = a
        k,d = b
        if c == d == 0:
            return Q(1,12) + Q((j+2)*(k+2),4*(j+1)*(k+1)) + Q(j*k,6*(j+k-1))
        return (kernel(j,c,k,d)+kernel(k,d,j,c)) * (1 if c else 2**j) * (1 if d else 2**k)

    def integral(i,k):
        # Integral of x^i (1/2-x)^k on [0,1/2], by expansion.
        return sum(Q((-1)**l * comb(k,l), (i+l+1)*2**(i+k+1)) for l in range(k+1))

    def response(a):
        j,c = a
        if c == 0:
            return Q(j+2,2*j+2), Q(1,24) - Q(1,12*(j+1)) - Q(1,8*(j+1)*(j+3))
        n = j+c+1
        u = integral(c,j)
        e = integral(c+1,j)/2 - u/(2*n+2)
        def hat(i,k):
            return integral(i,k) - integral(i+1,k)
        return (e-u, e/2 - u/3 + hat(c,j)/2 + hat(c,j+1)/(j+1) +
                (2**n)*u*hat(0,n) - (2**(n+1))*e*hat(0,n+1))

    mark = (1,3)
    def mixed(j):
        return (-Q(53,53760)-Q(57,5120*(j+1))+Q(1,48*(j+3))+Q(1,128*(j+4))
                -Q(1,128*(j+5))-Q(1,960*(j+6)))
    coeff = [Q(-1,48),Q(1,32),Q(0),Q(-1,96),Q(-3,1280),Q(1,640),Q(1,6720)]
    def proj(f):
        return sum(v*f((i+1,0)) for i,v in enumerate(coeff))
    for j in range(1,12):
        check(gram(mark,(j,0)) == mixed(j) == proj(lambda a: gram(a,(j,0))), "D all rows")
    check(response(mark) == (Q(-11,7680),Q(31,114688)), "D mark integrals")
    check(gram(mark,mark) == Q(529,25804800), "D mark norm")
    s = gram(mark, mark) - proj(lambda a: gram(a,mark))
    r = proj(lambda a: response(a)[1]) - response(mark)[1]
    check(proj(lambda a: response(a)[0]) == response(mark)[0], "D residual constant")
    check((s,r) == (Q(4426027,619934515200),-Q(41,7372800)), "D residual")
    h = Q(1864813,21772800) - r*r/s
    t = Q(991,6480)/h
    M = Q(19,27) + h*t*t
    check(h>0 and t==Q(235801722616320,132052724446327), "D maximizer")
    check(M == Q(128987643609263,132052724446327) > Q(4061265542324,4157771773255),
          "D strict gain")
    print("D Gram std+mk1(1,3) s=%s r/t=%s max=%s" % (s,r,M))

    # One matrix for both the archived and the closed families.
    marks = [(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(3,2),(3,3),(3,4),
             (4,2),(1,7),(1,6),(2,5),(6,3),(1,5),(6,2),(4,3)]
    model = [(j,0) for j in range(1,14)] + marks
    matrix = [[gram(a,b) if i<=j else None for j,b in enumerate(model)]
              for i,a in enumerate(model)]
    for i in range(len(model)):
        for j in range(i):
            matrix[i][j] = matrix[j][i]
    def optimize(family):
        # Eliminate one detector at a time, carrying both coefficients of Delta.
        table = []
        for i in family:
            a,b = response(model[i])
            table.append([matrix[i][j] for j in family] + [a, -a-b])
        p,q,z = Q(0),Q(5,3),-Q(3,4)
        for i,row in enumerate(table):
            diag, c, d = row[i],row[-2],row[-1]
            check(diag>0, "D positive Gram pivot")
            p,q,z = p+c*c/diag,q+2*c*d/diag,z+d*d/diag
            for tail in table[i+1:]:
                f = tail[i]/diag
                for k in range(i+1,len(row)):
                    tail[k] -= f*row[k]
        check(p == Q(19,27) and q == Q(991,3240) and z<0, "D quadratic")
        return p-q*q/(4*z)
    check(optimize([0,1,3,14]) == Q(4061265542324,4157771773255), "D baseline solve")
    check(optimize([0,1,3,4,5,6,14]) == M, "D projected solve")
    old = optimize([0,1,2,3,4,5,9] + list(range(13,30)))
    new = optimize(list(range(30)))
    def cutoff(k):
        return optimize(list(range(k))+list(range(13,30)))
    check(cutoff(11)<cutoff(12)==new, "D least sufficient ordinary cutoff")
    print("D 17 marks: cutoff 11 strictly loses, 12 ties 13")
    check(new > old > M, "D strict gain with 17 marks")
    from hashlib import sha256
    old_order = list(range(6)) + list(range(13,26)) + [9] + list(range(26,30))
    scale = [2**j if c==0 else 1 for j,c in model]
    archived = " ".join(str(matrix[i][j]/(scale[i]*scale[j]))
                        for i,j in product(old_order,repeat=2))
    check(sha256(archived.encode("ascii")).hexdigest() ==
          "30823c82b3766b46a0d824b13c9941ec34ab7eec6ca05af6578774dc590b8a64",
          "D regenerate all 576 archived Gram entries")
    check((old*10**18//1,new*10**18//1,(new-old)*10**18//1) ==
          (976789444939804780,976789444947557785,7753005), "D archived and enlarged")
    print("D Gram 576/576 verified, all std + 17 marks max=%s" % new)


if __name__ == "__main__":
    verify_capacity()
    verify_quotient()
    verify_overlap()
    verify_b()
    verify_c()
    verify_tax()
    verify_d()
    print("PASS exact integer and rational checks")
