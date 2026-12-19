"""Independent exact factorial-table evaluation plus audit of the full deep grid."""
from math import comb
from array import array
from pathlib import Path
from csv import DictReader
from collections import defaultdict
from hashlib import sha256

def require(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)

def valuation(x, p):
    if x == 0:
        return 14
    d = 0
    while x % p == 0:
        x //= p
        d += 1
    return min(14, d)

def evaluate(N, m, s, p):
    # One table of factorials stripped of p, and its inverse table.
    M = m*N
    top = max(2*N, s*N + M if M >= 0 else -M-1)
    q = p**14
    fact, order = array('Q',[1]), array('I',[0])
    u, e = 1, 0
    for j in range(1,top+1):
        while j%p == 0:
            j //= p
            e += 1
        u = (u*j)%q
        fact.append(u)
        order.append(e)
    rev = array('Q',[1])*(top+1)
    u = pow(u,-1,q)
    for j in range(top,0,-1):
        rev[j] = u
        x = j
        while x%p == 0:
            x //= p
        u = u*x%q
    require(u==1,('inverse table',N,m,s,p))
    result = 0
    for k in range(N+1):
        result = -4*result%q
        t = s*k
        a = M+t if M>=0 else -M-1
        if t>a:
            continue
        v = (order[N]+order[2*k]+order[a]-3*order[k]-order[N-k]-order[t]-order[a-t])
        require(v>=0,(N,k,v))
        if v<14:
            z = fact[N]*fact[2*k]*fact[a]*rev[k]**3*rev[N-k]*rev[t]*rev[a-t]*p**v
            result = (result-z if M<0 and t%2 else result+z)%q
    return result

def small(N,m,s):
    def binomial(t):
        return comb(m*N+t,t) if m>=0 else (-1)**t*comb(-m*N-1,t)
    return sum((-4)**(N-j)*comb(N,j)*comb(2*j,j)*binomial(s*j) for j in range(N+1))

def traces(p):
    def character(t):
        return (pow(t,(p-1)//2,p)+1)%p-1
    return tuple(-sum(character(x**3+c(x)) for x in range(p))
                 for c in (lambda x:1,lambda x:-x,lambda x:-1))

def main():
    path = Path(__file__).with_name("deep.csv")
    DEEP_SHA256 = "f049a84365852bd47c741286376865452bfdc0cb59dabc7e8958d587072b9c22"
    require(sha256(path.read_bytes()).hexdigest() == DEEP_SHA256, DEEP_SHA256)
    primes = (5,7,11,13,17,19)
    wanted = {(p,s,m,n) for p in primes for s in (3,4,6)
              for m in (-p,-3,-2,-1,0,1,2,3,p) for n in (1,2,3)}
    wanted.update((p,s,m,n) for s in (3,4,6) for p,m,n in ((13,13,5),(5,-1,5),(7,2,7)))
    minima = defaultdict(list)
    totals = [0,0,0,0,0]
    controls = {}
    forced = {}
    with path.open(encoding='ascii') as stream:
        for row in DictReader(stream):
            p,s,m,n = key = tuple(int(row[k]) for k in ('p','s','m','n'))
            wanted.remove(key)
            a3,a4,twist = traces(p)
            a = a4 if s==4 else a3
            b = twist if s==6 else a
            require((a,b)==(int(row['a']),int(row['b'])),key)
            vs = [int(row['V'+str(r)]) for r in range(6)]
            for r,v in enumerate(vs):
                N = n*p**r
                require(0<=v<p**14,key)
                if N<=55:
                    require(small(N,m,s)%p**14==v,(key,r,'integer'))
                    totals[0]+=1
                if (N<=2500 or (p in (5,7) and n<=2 and abs(m)==1)
                    or (p==13 and m==13 and n==5 and r<=3)):
                    require(evaluate(N,m,s,p)==v,(key,r,'table'))
                    totals[1]+=1
            d = [0]+[x-y for x,y in zip(vs[1:],vs)]
            def q(c,r):
                return d[r]-p*c*d[r-1]+p**3*d[r-2]
            vals = [valuation(q(a,r),p) for r in range(2,6)]
            prod = [valuation(d[r]-p*(a+b)*d[r-1]+(2*p**3+p*p*a*b)*d[r-2]
                              -p**4*(a+b)*d[r-3]+p**6*d[r-4],p) for r in (4,5)]
            require(vals+prod==[int(row[k]) for k in ('Q2','Q3','Q4','Q5','P4','P5')],key)
            if s!=6 or a==b:
                require(all(v>=2*r-1 for r,v in enumerate(vals,2)),key)
                totals[2 if s!=6 else 3]+=4
                minima[s,'ordinary' if a else 'inert','multiple' if m%p==0 else 'unit'].append(vals)
            if s==6:
                require(prod[0]>=6 and prod[1]>=8,key)
                totals[4]+=2
                minima[6,'product','all'].append(prod)
            if key==(7,3,1,1):
                controls['lift']=[valuation(q(3,3),7),vals[1]]
            if key==(5,3,1,1):
                controls['sign']=[valuation(d[3]-125*d[1],5),vals[1]]
            if key==(7,6,-1,1):
                require((d[4]-98*d[2])%7**7==7**6 and prod==[6,8],(key,prod))
            if s==6 and p==7 and n==1 and m in (1,2):
                require(d[2]%49==0 and d[3]%343==0,key)
                forced[m]=((d[3]+343*d[1])//343*pow(d[2]//49,-1,49))%49
            if key==(7,6,1,2):
                controls['split']=[vals[2],valuation(q(b,4),p)]+prod
            if p==13 and m==13 and n==5 and s!=6:
                require(vals==[3,5,7,9],(key,vals))
    require(not wanted,wanted)
    require(forced=={1:10,2:38},forced)
    print('s6 forced traces modulo 49',forced)
    require(controls['lift']==[4,5] and controls['sign']==[4,5] and
            max(controls['split'][:2])<7 and controls['split'][2:]==[6,8],controls)
    print('deep.csv SHA256',sha256(path.read_bytes()).hexdigest())
    print('integer, tables, genus-one, equal traces s6, product s6',totals)
    for k in sorted(minima):
        print(*k,list(map(min,zip(*minima[k]))))
    print('negative controls',controls)
    print('PASS')

if __name__=='__main__':
    main()
