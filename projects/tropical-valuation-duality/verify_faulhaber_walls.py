"""Exact modular experiments on signed binomial sums."""
from math import comb, factorial
from functools import cache
from operator import mul
from fractions import Fraction
import json
from pathlib import Path


def check(ok, context):
    if not ok:
        raise RuntimeError(context)


def vp(x, p):
    check(x != 0, 'zero residue, increase precision')
    j = 0
    while x % p == 0:
        j += 1
        x //= p
    return j


def choose(x, k):
    return comb(x, k) if x >= 0 else (-1)**k * comb(k-x-1, k)


def direct(x, m, s, a=-4):
    return sum(comb(x,k)*a**(x-k)*comb(2*k,k)*choose(m*x+s*k,s*k)
               for k in range(x+1))


def factorial_order(d,p):
    v = 0
    while d:
        d //= p
        v += d
    return v


@cache
def projection(p, cap):
    """Lagrange weights reducing nodes 0..pD-1 to 0..D-1.

    Future tests f(k) have [k^d] of order >= d-v_p(d!). Indeed each
    transfer evaluates f(pk+d0), and hence preserves this class. The
    class is multiplicative by binomial integrality. It contains unit
    denominators (pk+j)^-1, affine factors with slope divisible by p,
    and (a^(p-1))^k via the binomial expansion. For J see below.

    In log J(u,v)=F(u+v)-F(u)-F(v), linear terms cancel. In degree
    d>=3 odd, the b>=d-1 summand in F has order >=
       b - v_p(d(d-1)) + v_p(B_{b+1-d}) + v_p(H_b).
    Here v_p(B_j)>=-1 (also follows by taking the linear term in
    the falling-factorial sum, since v_p(i!)>=v_p(i+1)-1).
    B_0,B_1 are integral. Thus we have d-v_p(d!) except possibly
    for b=d-1 when (p-1)|(d-1). At d=p the mixed terms gain 1,
    at d>=2p-1 the factor (d-2)! pays 1. Exponentiation preserves
    this estimate by integrality of d!/prod((i!)^e_i e_i!), counting
    set partitions. Integral affine substitution also preserves the
    bound (Taylor coefficients contain the binomial multiplier).
    J is the ratio of normalized unit products even for signed tops,
    by polynomial continuity, without division by a zero binomial.

    The interpolation error for each k^d, d>=D, is an integral
    polynomial times k(k-1)...(k-D+1), divisible by D! on integers.
    Check all degrees until d-v_p(d!) >= d*(p-2)/(p-1) suffices.
    """
    D = cap
    while True:
        cost = factorial_order(D,p)
        if all(d-factorial_order(d,p)+cost >= cap
               for d in range(D,2*cap+1)):
            break
        D += 1
    def row(t):
        c = comb(t-1,D-1)
        out = [c]
        for j in range(1,D):
            c = c*(D-j)*(t-j+1)//(j*(t-j))
            out.append(c)
        return out
    q = p**cap
    return tuple(zip(*([x%q for x in row(t)] for t in range(D,p*D))))


@cache
def tables(p,cap):
    q = p**cap
    matrix = projection(p,cap)
    D = len(matrix)
    inv = [pow(i,-1,q) if i%p else 1 for i in range(6*p*D+1)]
    return matrix, inv


def sequence(p, m, s, n, depth, cap, a=-4):
    """At length x, state b weights are
    binom(x,k) a^(x-k) C_k binom(mx+sk+b, sk+b), 0<=b<s.
    Lift to length px, index i=pk+d and state b. The old state
    is h=floor((sd+b)/p), so sk+h=floor((si+b)/p).
    """
    q = p**cap
    matrix, inv = tables(p,cap)
    D = len(matrix)
    check(1<=s<=6 and n<D and a%p,(s,n,a))
    weights = [[comb(n,k)*a**(n-k)*comb(2*k,k)*choose(m*n+s*k+b,s*k+b)%q
                for b in range(s)] for k in range(n+1)]
    x = n
    values = [sum(row[0] for row in weights)%q]
    c = 2*pow(a,-1,q)%q
    for level in range(1,depth+1):
        # E[pt+e] = J(mx,t) * prod_{j=1}^e (p(mx+t)+j)/(pt+j).
        # At e=p-1 the product advances J to t+1.
        E = []
        u = 1
        M = p*m*x
        for j in range(p*len(weights)*s):
            if j%p:
                u = u*(M+j)*inv[j]%q
            E.append(u)
        # The ratio of the first three factors at pk and k is
        # R=J(k,x-k) T(k) a^((p-1)(x-k)). Advance it by one
        # p-block of consecutive ratios, removing the lower ratio
        # at the three positions where factors are multiples of p.
        R = pow(a,(p-1)*x,q)
        out = [[] for _ in range(s)]
        for k,row in enumerate(weights):
            y = R
            for d in range(p):
                i = p*k+d
                for b, col in enumerate(out):
                    col.append(y*E[s*i+b]*row[(s*d+b)//p]%q)
                t = (p*x-i if d else 1)*(2*i+1 if 2*d+1!=p else 1)
                if d+1 != p:
                    t = t*c*inv[i+1]**2%q
                R = R*t%q
                y = y*t%q
                if not d:
                    y = y*(p*x-i)%q
                if 2*d+1 == p:
                    y = y*(2*i+1)%q
        values.append(sum(out[0])%q)
        x *= p
        if level < depth:
            def reduce_nodes(col):
                if len(col) <= D:
                    return col
                tail = col[D:]
                return [(col[j]+(-1)**(D-1-j)*sum(map(mul,tail,coeff)))%q
                        for j,coeff in enumerate(matrix)]
            weights = list(zip(*(reduce_nodes(col) for col in out)))
    for j,z in enumerate(values):
        if n*p**j <= 150:
            check(z == direct(n*p**j,m,s,a)%q, (p,m,s,n,j,a))
    return values


def filt(v, p, K):
    z = [0]+[b-a for a,b in zip(v,v[1:])]
    for j in range(3,K+1):
        z = [0]+[b-p**j*a for a,b in zip(z,z[1:])]
    return z


@cache
def bernoulli(n):
    if not n:
        return Fraction(1)
    return -sum(comb(n+1,k)*bernoulli(k) for k in range(n))/(n+1)


def hull(cloud):
    vertices = []
    for x,y in cloud:
        while len(vertices) >= 2:
            (a,b),(c,d) = vertices[-2:]
            if (d-b)*(x-c) < (y-d)*(c-a):
                break
            vertices.pop()
        vertices.append([x,y])
    return vertices


def polygons(p):
    N = p*p
    cap = N+12
    q = p**cap
    # Guard v_p(N!) places for d*T_d = sum i*logT_i*T_{d-i}.
    guard = vp(factorial(N),p)
    prec = cap+guard
    mod = p**prec
    # b>=cut has order >= b-2*floor(log_p(b+1)) >= prec
    cut = prec+12
    check(cut+1 < p**5 and p**5-1-10 >= prec, p)
    def rat(a):
        e = vp(a.denominator,p)
        return e, a.numerator*pow(a.denominator//p**e,-1,mod)%mod
    B = [rat(bernoulli(i)) for i in range(cut)]
    H = [sum(pow(t,-b,mod) for t in range(1,p))%mod for b in range(cut)]
    F = [0]*(N+1)
    L = [0]*(N+1)
    for d in range(3,N+1,2):
        v, u = rat(Fraction(1,d*(d-1)))
        for b in range(d-1,cut):
            w, z = B[b+1-d]
            check(b >= v+w, (b,d))
            F[d] += (-1)**(b-1)*p**(b-v-w)*H[b]*comb(b-1,d-2)*z
        F[d] = F[d]*u%mod
        L[d] = (2**d-2)*F[d]%mod
    T = [1]
    G = [1]
    A = [-L[i]*pow(1-p**i,-1,mod)%mod for i in range(1,N+1)]
    for d in range(1,N+1):
        e = vp(d,p)
        prec -= e
        cur = p**prec
        for seq, log in ((T,L[1:]),(G,A)):
            total = sum(i*log[i-1]*seq[d-i] for i in range(3,d+1,2))
            check(total%p**e == 0, (d,total))
            seq.append(total//p**e*pow(d//p**e,-1,cur)%cur)
    check(cur == q,p)
    def cloud(seq, indices):
        return [[i,vp(seq[i]%q,p)] for i in indices]
    f = cloud(F,range(3,N+1,2))
    log = cloud(L,range(3,N+1,2))
    t = cloud(T,[0,3]+list(range(5,N+1)))
    g = cloud(G,[0,3]+list(range(5,N+1)))
    return dict(central_units=[[d,G[d]//p**e%p] for d,e in g], F=f,logT=log,T=t,central=g,logHull=hull(log),THull=hull(t),
                activeHull=hull(t[1:]),centralHull=hull(g))


def traces(p,s):
    t = p-sum((y*y-x**3+(x if s==4 else -1))%p==0
              for x in range(p) for y in range(p))
    return [t,-t] if s==6 and p%4==3 and t else [t]


def apply_q(z,p,j,t):
    return [u - (t*p**j*z[i-1] if i>=1 else 0)
            + (p**(2*j+1)*z[i-2] if i>=2 else 0)
            for i,u in enumerate(z)]


def cm_filters(v,p,s,K):
    ts = traces(p,s)
    z = filt(v,p,2)
    for j in range(1,K+1):
        for t in ts:
            z = apply_q(z,p,j,t)
    y = z
    for j in range(3,K+1):
        y = [0]+[b-p**j*a for a,b in zip(y,y[1:])]
    return z,y


def naive(K,r):
    return (K+1)*r-comb(K-1,2)


def jobs():
    # Run the two long split-trace cases first.
    for m in (-1,1):
        yield (7,m,6,1,30,134,-4)
    for p,R,cap in ((11,10,83),(13,11,96),(5,11,96),(7,9,70)):
        for s in (1,2):
            for n in ([1] if p==13 else [1,2]):
                for m in ([0,-1-p*p] if p==13 else [0,-1,1,-2,2,-3,3,6,-1-p*p]):
                    yield (p,m,s,n,R,cap,-4)
    for p,R,cap in ((5,12,48),(7,18,87)):
        for s in ([3,4,6] if p==5 else [3,4]):
            for m in (-1,1,2):
                yield (p,m,s,1,R,cap,-4)
        for a in (-1,-2,-3,1,2):
            for s in (1,2):
                for m in (0,-1,1,-2,2):
                    yield (p,m,s,1,p,39,a)


def run(job):
    return sequence(*job)


def angular(x,p,q):
    x %= q
    if not x:
        return None
    e = vp(x,p)
    return [e,x//p**e%p]


def central_test(poly):
    # m=0, n=1: -C(2*5^r,5^r) = -C_infinity G(5^r).
    # A surviving degree d contributes (5^d-1) prod(5^d-5^j)
    # times 5^(d*(r-K+1)). The limit C_infinity is 2 mod 5.
    orders = dict(poly['central'])
    units = dict(poly['central_units'])
    check((orders[24], orders[25]) == (21, 19), orders)
    bounds = []
    for K in range(3, 25):
        # For d>=26, d-v_5(d!) >= 3d/4, hence order >=20.
        low = min([20]+[e for d,e in orders.items() if d>K])
        target = K+1-(K+1)//5
        bounds.append([K, low, target])
        check((low < target) == (K >= 23), K)
    cases = []
    for K in (23, 24):
        r = K-1
        value = sum(range(3, K+1))+orders[25]
        unit = -2*(-1)**(K-1)*units[25] % 5
        check(naive(K,r)-value == K-18 and unit, K)
        cases.append(dict(K=K, r=r, naive=naive(K,r),
                          floor_prediction=naive(K,r)-(K+1)//5,
                          actual=[value,unit]))
    return dict(p=5, m=0, n=1, a=-4, s=[1,2], tail_from=26, tail_min=20,
                degree=25, bounds_K_min_target=bounds, cases=cases)


def evaluate(rows):
    limits = {5:10, 7:8, 11:10, 13:12}
    polys = {p:polygons(p) for p in limits}
    groups, cm, other, regimes = {}, {}, {}, []
    for job,v in rows:
        p,m,s,n,R,cap,a = job
        q = p**cap
        if s > 2:
            ts = traces(p,s)
            for K in range(2,p):
                z,y = cm_filters(v,p,s,K)
                linear = filt(v,p,K)
                start = (2*len(ts)+1)*K-2
                group = cm.setdefault((p,s,K), [])
                for r in range(start,start+3):
                    base = naive(K,r)-len(ts)*K*K
                    pair = angular(y[r],p,q)
                    check(pair is not None, (job,K,r))
                    group.append(dict(m=m,r=r,traces=ts,base=base,DQ=pair,
                                      D=angular(linear[r],p,q),Q=angular(z[r],p,q)))
            continue
        if a != -4:
            z = filt(v,p,p-1)
            pairs = [angular(x,p,q) for x in z[p-2:]]
            check(all((x is None) == (a == -2 and m == 0) for x in pairs),job)
            other.setdefault((p,a,s), []).append(dict(m=m,values=pairs))
            continue
        for K in range(3,limits[p]+1):
            z = filt(v,p,K)
            for r in range(K-1,min(K+1,R)+1):
                pair = angular(z[r],p,q)
                base = naive(K,r)
                check(base < cap and (pair or (s,m,n)==(1,1,1)), (job,K,r))
                groups.setdefault((p,K,s,r), []).append([m,n,pair])
            if p == 11 and K == 9 and n == 1:
                terms = [angular(t,p,q) for t in (z[9],-p**10*z[8],z[9]-p**10*z[8])]
                regimes.append(dict(s=s,m=m,terms=terms))

    grid, stairs = [], {}
    for (p,K,s,r), values in sorted(groups.items()):
        base = naive(K,r)
        best = min((x for x in values if x[2]), key=lambda x:x[2][0])
        deficit = base-best[2][0]
        check(deficit == (K+1)//p, (p,K,s,r))
        stairs.setdefault(p,{})[K] = deficit
        grid.append(dict(p=p,K=K,s=s,r=r,base=base,deficit=deficit,
                         drops=sum(u is not None and u[0]<base for _,_,u in values),
                         witness=best,values=values))
    expected = {(2,-3):[[62,7],[63,7],[62,7]], (2,-2):[[63,8],[62,7],[62,7]],
                (2,2):[[62,10],[62,1],[63,2]], (1,-122):[[62,10],[62,6],[62,5]],
                (2,-122):[[62,2],[62,10],[62,1]]}
    actual = {(x['s'],x['m']):x['terms'] for x in regimes}
    check(all(actual[k] == t for k,t in expected.items()),actual)
    combined = []
    for (p,s,K), values in sorted(cm.items()):
        deficit = max(x['base']-x['DQ'][0] for x in values)
        check(deficit == int(K == p-1), (p,s,K))
        combined.append(dict(p=p,s=s,K=K,deficit=deficit,values=values))
    alternate = []
    for (p,a,s), values in sorted(other.items()):
        minima = [min(u[0] for x in values if (u := x['values'][i])) for i in range(3)]
        target = [2*r if a<0 else 2*r-1 if (p,a)==(5,1) else r
                  for r in range(p-2,p+1)]
        check(minima == target,(p,a,s,minima))
        alternate.append(dict(p=p,a=a,s=s,K=p-1,minima=minima,rows=values))
    return dict(jobs=len(rows),polygons=polys,central=central_test(polys[5]),
                legend=dict(pair='[valuation, leading unit mod p], null means zero modulo p^cap',
                            grid='[m,n,pair], a=-4', regimes='p=11 n=1 r=9 signed lags then sum',
                            cm='n=1 a=-4', other='n=1 r=p-2,p-1,p',
                            parameters='p,m,s,n,depth,cap,a'),
                parameters=[job for job,_ in rows],grid=grid,stairs=stairs,
                regimes=regimes,cm=combined,other=alternate)


if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    work = list(jobs())
    with ProcessPoolExecutor(max_workers=6) as pool:
        cert = evaluate(list(zip(work,pool.map(run,work))))
    path = Path(__file__).with_name('faulhaber_walls_cert.json')
    path.write_bytes((json.dumps(cert,sort_keys=True,separators=(',',':'))+'\n').encode())
    for prime, steps in cert['stairs'].items():
        print('p',prime,'K from 3, deficits',list(steps.values()))
    print(len(work),'jobs checked, central K=23:',cert['central']['cases'][0])
    print('CM wall and alternate weights checked')
