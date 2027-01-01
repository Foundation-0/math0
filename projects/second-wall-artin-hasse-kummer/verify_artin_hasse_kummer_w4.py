"""Signed digit transfer and interpolation."""
import os
from math import comb, factorial
from hashlib import sha256
from concurrent.futures import ProcessPoolExecutor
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
    # Translate a window by <=16 nodes at a time to keep weights small.
    return tuple(zip(*(row(t) for t in range(D,D+16))))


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
                while len(col)>D+16:
                    tail = col[-16:]
                    offset = len(col)-D-16
                    col[offset:] = [(col[offset+j]+(-1)**(D-1-j)*sum(map(mul,tail,coeff)))%q
                                    for j,coeff in enumerate(matrix)]
                tail = col[D:]
                return [(col[j]+(-1)**(D-1-j)*sum(map(mul,tail,coeff)))%q
                        for j,coeff in enumerate(matrix)]
            weights = list(zip(*(reduce_nodes(col) for col in out)))
    for j,z in enumerate(values):
        if n*p**j <= 150:
            check(z == direct(n*p**j,m,s,a)%q, (p,m,s,n,j,a))
    return values


def base(K,r):
    return (K+1)*r-comb(K-1,2)


def filtered(seq,p,K,ts=(),start=3,difference=True):
    z = seq
    if difference:
        z = [b-a for a,b in zip(z,z[1:])]
    for j in range(start,K+1):
        z = [b-p**j*a for a,b in zip(z,z[1:])]
    for t in ts:
        for j in range(1,K+1):
            z = [c-t*p**j*b+p**(2*j+1)*a for a,b,c in zip(z,z[1:],z[2:])]
    return z


def orders(z,q,p):
    return [vp(x%q,p) if x%q else None for x in z]


@cache
def bern(i):
    if i==0:
        return Fraction(1)
    return -sum(comb(i+1,k)*bern(k) for k in range(i))/(i+1)


def divide(x,k,p,q):
    e = p**vp(k,p)
    check(x%e==0,k)
    return x//e*pow(k//e,-1,q)%q


def logarithm(C,p,q):
    # log(C^(p-1))/(p-1). For k>=2M, k-v(k)>=M.
    u = C**(p-1)-1
    check(u%p==0,C)
    t = u
    total = 0
    for k in range(1,2*q.bit_length()):
        if t==0:
            break
        total += divide(t,k,p,q)
        # keep extra places for divisors up to 2*bit_length(q)
        t = -t*u%(q*q)
    return divide(total,p-1,p,q)


def scalar(x,p,q):
    # q=p^M. k-v(k!) >= 3k/4. Exact powers through the cutoff.
    check(x%p==0,x)
    t = f = total = 1
    for k in range(1,2*q.bit_length()):
        t = t*x%(q*q)
        if not t:
            break
        f *= k
        total += divide(t,f,p,q)
    return total%q


def twists(p,n,R,cap,C):
    q = p**cap
    c = logarithm(C,p,q*q)
    ah = [1]
    rat = [1]
    for r in range(1,R+1):
        a = n*p**(r-1)
        rat.append(rat[-1]*pow(C,-(p-1)*a,q)%q)
        h = 0
        k = p
        while k*r-vp(k,p)<cap:
            h += divide(pow(-c*a,k,q*q),k,p,q)
            k *= p
        ah.append(ah[-1]*scalar(h%q,p,q)%q)
    return rat,ah


def wall(v,p,s,m,n,cap,ts):
    K = p-1
    q = p**cap
    r0 = K-1+2*K*len(ts)
    R = len(v)-1
    floors = [base(K,r)-len(ts)*K*K for r in range(r0,R+1)]
    def apply(w,start=3):
        return filtered([x*y%q for x,y in zip(v,w)],p,K,ts,start)
    check(floors and floors[-1]<cap,(p,s))
    raw = filtered(v,p,K,ts)
    row = dict(p=p,s=s,m=m,n=n,cap=cap,traces=ts,r0=r0,base=floors,
               raw=orders(raw,q,p),D_only=orders(filtered(v,p,K),q,p),tests={})
    # Linear response in q_p(C). Verify for every residue, including zero.
    def residues(z):
        out = []
        for x,b in zip(z,floors):
            check(x%p**(b-1)==0,(p,s,m,b))
            out.append(x//p**(b-1)%p)
        return out
    initial = residues(raw)
    def test(C):
        rat,ah = twists(p,n,R,cap,C)
        a = apply(ah)
        result = dict(AH=orders(a,q,p),rational_D3=orders(apply(rat),q,p),
                      rational_D1=orders(apply(rat,1),q,p))
        if (p,m,n)==(5,-26,1):
            for name,w in [('raw',[1]*len(v)),('AH',ah),('rational',rat)]:
                u = [x*y%q for x,y in zip(v,w)]
                z = [y*pow(x,-1,q)%q-1 for x,y in zip(u,u[1:])]
                result[name+'_ratio_D3'] = orders(filtered(z,p,K,(),3,False),q,p)
                result[name+'_ratio_D1'] = orders(filtered(z,p,K,(),1,False),q,p)
        if ts:
            def padded(w,start=3):
                u = [x*y%q for x,y in zip(v,w)]
                return orders(filtered([u[0]]+u,p,K,ts,start)[:1],q,p)[0]
            result['AH_padded'] = padded(ah)
            result['rational_padded'] = padded(rat)
            result["rational_D1_padded"] = padded(rat,1)
            row["base_D1_padded"] = floors[0]+p-2*K+1
            row['raw_padded'] = padded([1]*len(v))
            row['base_padded'] = floors[0]-p
        return residues(a),result
    resp = [(x-y)%p for x,y in zip(test(1-p)[0],initial)]
    slope = n*v[0]
    for t in ts:
        slope *= 1-t
    check(resp==[slope%p]*len(resp),(p,s,resp))
    roots = []
    rat_roots = []
    rat_base = floors[-1]-2*K+1
    check(len(floors)==3 and v[0]%p==v[1]%p,(s,m,n))
    for h in range(p):
        C = 1+p*((-h)%p)
        obs,result = test(C)
        check(obs==[(x+h*y)%p for x,y in zip(initial,resp)],(p,s,m,n,h))
        order = result['rational_D1'][0]
        check(order is not None and order>=rat_base-1,(p,s,m,h,order))
        if order>=rat_base:
            rat_roots.append(h)
        if not any(obs):
            roots.append(h)
            row['tests'][str(C)] = result
    for C in (4,16,27,64,432):
        h = (C**(p-1)-1)//p%p
        obs,result = test(C)
        check(obs==[(x+h*y)%p for x,y in zip(initial,resp)],(p,s,m,n,C))
        row['tests'][str(C)] = result
    if not ts:
        check(rat_roots==roots,(p,s,m,n,rat_roots,roots))
    row.update(rational_D1_base=rat_base,rational_D1_q_samples=rat_roots)
    row.update(raw_residue=initial,response=resp,common_q=roots)
    return row


def job(args):
    p,s,m,n,R,cap,ts = args
    v = sequence(p,m,s,n,R,cap)
    q = p**cap
    if ts is not None:
        return wall(v,p,s,m,n,cap,ts)
    return dict(p=p,s=s,m=m,n=n,cap=cap,
                D={str(K):orders(filtered(v,p,K),q,p)[:2]
                   for K in range(3,R+2)})


def jobs():
    for s in (6,4,3):
        yield 11,s,-1,1,31,210,[0]
    for s in (2,1):
        yield 59,s,-1,1,13,122,None
    yield 7,6,-1,1,31,141,[-4,4]
    for p in reversed(PRIMES):
        for s in (6,4,3,2,1):
            if p==59 and s<=2:
                continue
            if s>2:
                yield p,s,-1,1,{59:14,67:8}.get(p,6),26 if p==59 else 17,None
                continue
            R = 8 if p==67 else 6
            yield p,s,-1,1,R,base(R,R)+6,None
    for p in (5,7,11):
        for s in (1,2):
            for m,n in [(0,1),(-1-p*p,1),(-1,1),(-1,2),(2,1)]:
                yield p,s,m,n,p,base(p-1,p)+6,[]
    for p,s,t in [(5,3,0),(5,4,-2),(5,6,0),(7,3,-4),(7,4,0)]:
        for m in ([-1,1] if p==5 else [-1]):
            yield p,s,m,1,3*(p-1)+1,94 if p==7 else 53,[t]


PRIMES = [p for p in range(5,72) if all(p%i for i in range(2,p))]

def central(p,N,M):
    """Taylor coefficients modulo p^M. Guard by v(N!) for exp.
    F from the Faulhaber sum. Terms b>=cut have order >=
    b-v(d(d-1))-1 >= prec for d<=N. Even degrees vanish by reflection.
    Tail d>N has order >= d-v(d!) >= 3d/4, also after either twist.
    """
    check(3*(N+1)>=4*M,p)
    prec = M+factorial_order(N,p)
    q = p**prec
    cut = prec+N+2
    H = [sum(pow(i,-b,q) for i in range(1,p))%q for b in range(cut)]
    L = [0]*(N+1)
    for d in range(3,N+1,2):
        for b in range(d-1,cut):
            z = bern(b+1-d)*comb(b-1,d-2)*(-1)**(b-1)*p**b/(d*(d-1))
            L[d] += divide(z.numerator,z.denominator,p,q)*H[b]
        L[d] = L[d]*(2**d-2)%q
    c = logarithm(4,p,q*q)
    def exp(A):
        out = [1]
        mod = q
        for d in range(1,N+1):
            x = sum(i*A[i]*out[d-i] for i in range(1,d+1,2))
            mod //= p**vp(d,p)
            out.append(divide(x,d,p,mod))
        check(mod==p**M,p)
        return [x%mod for x in out]
    result = {}
    for name in ('raw','AH','rational'):
        A = L.copy()
        if name=='AH':
            k = p
            while k<=N:
                A[k] = (A[k]+divide(pow(-c,k,q*q),k,p,q))%q
                k *= p
        if name=='rational':
            A[1] = -(p-1)*c%q
        G = [0]+[A[d]*pow(p**d-1,-1,q)%q for d in range(1,N+1)]
        result[name] = (exp(A),exp(G))
    mod = p**M
    for a in (1,2,3):
        T,G = result['raw']
        def at(f,x):
            return sum(t*pow(x,i,mod) for i,t in enumerate(f))%mod
        check((at(T,a)*comb(2*a,a)-comb(2*p*a,p*a))%mod==0,(p,a))
        check((at(G,a)*at(T,a)-at(G,p*a))%mod==0,(p,a))
    for name in ('AH','rational'):
        for f in result[name]:
            check(all(x%p**min(i,M)==0 for i,x in enumerate(f)),(p,name))
    return L,result


def value(f,p,M,K,r,ratio=False,start=3,project=False):
    # Extract common lag weight and minimum degree before working mod p^M.
    # T-1 uses p^(r-1), G uses p^r with difference factor (p^d-1).
    shift = r-(K-start+1)-1
    check(shift>=0,(K,r,start))
    first = K+1 if project or start==1 or f[1]==f[2]==0 else 1
    q = p**M
    z = 0
    for d in range(first,len(f)):
        if start<=d<=K or not f[d]:
            continue
        w = 1 if ratio else p**d-1
        for j in range(start,K+1):
            w = w*(p**(d-j)-1 if d>=j else 1-p**(j-d))%q
        e = (d-first)*shift+sum(min(j,d)-min(j,first) for j in range(start,K+1))
        z += w*f[d]*pow(p,e,q)
    return first*shift+sum(min(j,first) for j in range(start,K+1))+vp(z%q,p)


def survey():
    rows = []
    pairs = []
    for p in PRIMES:
        indices = [i for i in range(2,p-1,2) if bern(i).numerator%p==0]
        pairs.extend([[p,i] for i in indices])
        M = 40 if p==5 else 24
        L,data = central(p,60 if p==5 else 32,M)
        T,G = data['raw']
        for d in range(3,min(p,21),2):
            # H_(d-1)/p = (d-1)/d B_(p-d) mod p.
            b = -(2**d-2)*bern(p-d)/(d*d)
            check(L[d]%p**d==0 and (L[d]//p**d*b.denominator-b.numerator)%p==0,(p,d))
        for K in range(3,1+max([6]+[p-i-1 for i in indices])):
            rs = range(K-1,K+2)
            d = K+1
            row = dict(p=p,K=K,r0=K-1,base=[base(K,r) for r in rs],
                       T=[value(T,p,M,K,r,True) for r in rs],
                       S=[value(G,p,M,K,r) for r in rs],
                       L_order=vp(L[d],p) if d%2 else None,
                       scaled_units=[x[d]//p**d%p if x[d]%p**d==0 else None
                                     for x in (L,T,G)])
            rows.append(row)
            if p-d in indices:
                row['log_filter'] = [value(L,p,M,K,r,True) for r in rs]
                check(row['log_filter']==[x+1 for x in row['base']],row)
                # Independent sum over unordered odd partitions of d.
                def part(rem,lo):
                    if not rem:
                        yield ()
                    for j in range(lo,rem+1,2):
                        for tail in part(rem-j,j):
                            yield (j,)+tail
                terms = {}
                for parts in part(d,3):
                    z = Fraction(1)
                    for j in set(parts):
                        e = parts.count(j)
                        z *= (-(2**j-2)*bern(p-j)/(j*j))**e/factorial(e)
                    terms['+'.join(map(str,parts))] = divide(z.numerator,z.denominator,p,p)
                check(sum(terms.values())%p==row['scaled_units'][1],terms)
                row['partitions'] = terms
        if p==5:
            square = []
            for K,r in [(23,22),(23,23),(24,23)]:
                row = dict(K=K,r=r,base=base(K,r),floor=base(K,r)-(K+1)//p)
                for name,(t,g) in data.items():
                    row[name] = {key:dict(d24=vp(f[24],p),d25=vp(f[25],p),
                                          D3=value(f,p,M,K,r,key=='T'),
                                          above_K=value(f,p,M,K,r,key=='T',project=True),
                                          D1_at_r_plus_2=value(f,p,M,K,r+2,key=='T',1))
                                 for key,f in [('T',t),('S',g)]}
                square.append(row)
    check(pairs==[[37,32],[59,44],[67,58]],pairs)
    return rows,square,pairs

def main():
    survey_rows,square,pairs = survey()
    with ProcessPoolExecutor(max(1, min(7, os.cpu_count() or 1))) as pool:
        rows = list(pool.map(job,jobs()))
    A = [x for x in rows if 'tests' in x]
    B = [x for x in rows if 'D' in x]
    check(len(A)==42 and len(B)==90,(len(A),len(B)))
    for x in A:
        p,s = x['p'],x['s']
        if s<=2:
            check(len(x['common_q'])==1,x)
            if x['m']==0:
                check(x['tests']['4']['AH']==x['base'],x)
            if x['m']==-26:
                key = '6' if s==1 else '4'
                t = x['tests'][key]
                check(x['raw']==[11,16,21] and t['AH']==[12+(s==1),17,22],x)
                check(t['rational_D3']==[3,4,5] and t['rational_D1']==[15],x)
                check(t['AH_ratio_D3']==t['AH'] and t['rational_ratio_D1']==[15+(s==1)],x)
        else:
            check(bool(x['common_q'])==((p,s,x['m']) in [(5,3,-1),(5,4,1)]),x)
            check(x['raw_padded']>=x['base_padded']-1,x)
    for x,expected in zip(square,[(292,299,22,297),(317,323,23,321),(316,323,23,322)]):
        for key in ('T','S'):
            a,b,c = (x[name][key] for name in ('raw','AH','rational'))
            check((a['D3'],b['D3'],c['D3'],c['above_K'])==expected,x)
            check((a['d25'],b['d25'],c['d25'])==(19,27,25),x)
    for x in B:
        check(all(None not in values for values in x['D'].values()),x)
    central_grid = {(x['p'],x['K']):x for x in survey_rows}
    for p in PRIMES:
        x = central_grid[p,4]
        check(x['T'][0]==x['S'][0]==(11 if p==5 else 13 if p==37 else 12),x)
    for p,i in pairs:
        K = p-i-1
        x = central_grid[p,K]
        check(x['L_order']==K+2 and x['T']==x['S']==[b+(p==37) for b in x['base']],x)
        for y in B:
            if y['p']==p and y['s']<=2:
                check(y['D'][str(K)][0]==base(K,K-1)+(p==37 and y['s']==1),y)
    for K in (4,6,7,8):
        x = central_grid[67,K]
        check(x['T']==x['base'],x)
    cert = dict(all_checks_passed=True,primes=PRIMES,irregular_pairs=pairs,
                first_wall=A,square_wall=square,central=survey_rows,signed=B,
                legend=dict(D='r starts at K-1, D1 starts at K+1. Add 2K per trace for DQ. Padded starts one earlier with initial difference zero.',
                            tests='keys are C. AH and rational multiply S by cumulative step twists. common_q solves AH at all unpadded DQ depths.',
                            scaled_units='log T,T,G at K+1 divided by p^(K+1) mod p. null for negative scaled order.',
                            orders='null means zero mod p^cap. Empty means no valid depth. S at m=0,n=1 independent of s.',
                            above_K='Taylor projection removing degrees 1 and 2 before D3. D1_at_r_plus_2 uses two extra levels.'))
    payload = (json.dumps(cert,sort_keys=True,indent=2)+'\n').encode()
    Path(__file__).with_name('artin_hasse_kummer_cert.json').write_bytes(payload)
    print('all_checks_passed: true',sha256(payload).hexdigest())


if __name__=='__main__':
    main()
