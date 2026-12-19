"""Proof checks by factorization of p-1, integer recurrences, and products."""
import json
from copy import deepcopy
from functools import cache
from math import gcd, lcm, prod
from pathlib import Path

# J. Integer Seq. 17, 14.8.2, Table 3, left column followed by right.
PUBLISHED = (0, 0, 0, 11, 20, 34, 55, 149, 134, 45, 140, 307, 818, 1347, 799,
             1934, 455, 1277, 13565, 24574, 22094, 43164, 112001, 170379,
             442479, 5419606, 483887978, 6095337569, 54018520, 504780818763137)

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

@cache
def small_prime(n):
    # Prove existence of elements whose orders have the requisite
    # prime-power parts modulo every prime divisor of n.
    if n == 2:
        return True
    if n < 3 or n % 2 == 0 or n > 10**15:
        return False
    u = n - 1
    primes = set()
    b = 2
    while b*b <= u:
        if u % b == 0:
            primes.add(b)
            while u % b == 0:
                u //= b
        b += 1 if b == 2 else 2
    if u != 1:
        primes.add(u)
    return all(any(pow(w,n-1,n) == 1 and gcd(pow(w,(n-1)//d,n)-1,n) == 1
                   for w in range(2, min(n,100))) for d in primes)

def seq(r,s,n):
    out = [r,s]
    for i in range(2,n):
        out.append(out[-1]+out[-2])
    return out

@cache
def data_for(q,t,q0):
    b = (t*t+2*t+5)//4
    require(gcd(b,t)==1 and b > t, "seed gcd/size")
    x = seq(t,b,5042)
    g = seq(1,q+1,2523)
    for i in range(2521):
        require(x[2*i] == g[i]*(2*g[i+1]-g[i]), "even product")
        require(x[2*i+1] == g[i]**2+g[i+1]**2, "odd norm")
        if i:
            require(min(g[i],2*g[i+1]-g[i])>1, "proper factors")
    old = seq(1+q0**2,q0*(q0+2),5042)
    return x,old

def wheel_bound(q,goal):
    counts=[]
    for sign in [-1,1]:
        good=0
        for i in range(1,106):
            p = 2*q*i+sign
            if gcd(p,105)==1 and (any((y*y-p)%5 == 0 for y in range(5)) == (sign==1)):
                good+=1
        counts.append(good)
    require(counts==[24,24],"wheel")
    d=2**410
    require(2*410*2>100*5*3 and 4*125==5*100,"Selberg density")
    m=q-1-q//300-4*d**2
    require(299*m>=298*q, "rounding")
    require((2*q-1)*125*m*4>88*11*q*q, "factorial constant")
    require(88**298>2**1861 and 2**(q.bit_length()*2)<=2**1860, "exponent")
    require(q>299*7 and 81<2**7, "end correction")
    require(goal==q*(q//300) and goal>3*10**551, "claimed number of terms")

    h=q*q
    require(2*840*2>=224*5*3 and 4*280==5*224,"second sieve")
    require(123+1==seq(2,1,11)[10]+1<128,"phi power")
    denominator=lcm(900,560,36000)
    paid=(denominator//560+14*(denominator//36000)+denominator//900)*h
    require((goal-4*(1<<1680))*denominator>paid,"joint avoidance")
    require(h>900*10**551 and h*h>10**1107,"rough lower bounds")

    m2=q-1-q//295-4*d*d
    require(m2*294>=293*q and q>(1+4*d*d)*294*295, "refined rounding")
    require(500*(2*q-1)*m2>11*88*h and 88**293>2**1861, "refined comparison")
    require(11**4<64*4**4 and 2**1862>(q+2)**2, "size estimates")
    u=16384*q
    require(3*1862*40000*h<u*(u-1), "collision allowance")
    require(40000*(q*(q//295)-q-goal)>h, "block survivors")
    require(4*u*h+2*q**3+h.bit_length()<65540*q**3, "index exponent")
    require(201*3*295 < 60000*4, "conditional series")

    scale=300*512*511*17910*10*25000
    slack=scale//300-scale//(512*511)
    require(2*slack*17910>17*7*scale,"rank weight")
    require(slack-7*42*(scale//(5*17910))>scale//25000,"tail survival")
    require(q>512**100 and 199*900==100*1791,"depth growth")
    require(24*10**4+24*7000+12*4900+4*3430+2401>48*10**4,
            "Taylor upper bound for log 2")

def capacity(rows):
    # Direct counts after excluding 0 modulo each chosen exponent.
    classic=(2,3,5,7,11,17,19,23,31,41,47,53,61,107,109,181,541,1087,1103,2207,2521,4481,5779)
    for pp,L,sums,ex in [
        (classic,8640,[(859,864),(14,15),(199,480)],(set(),set())),
        ([v[0] for v in rows],5040,[(2021,1260),(1103,1680),(113,120)],({1601},{764940961}))]:
        rr={}
        for p in pp:
            require(small_prime(p),"bank prime")
            a,b=0,1
            for z in range(1,L+1):
                a,b=b,(a+b)%p
                if not a:
                    break
            B = p if p==5 else (p-1 if p%5 in (1,4) else p+1)
            require(a==0 and B%z==0,"bank rank")
            rr[p]=(z,B//z)
        require(lcm(*(u for u,v in rr.values()))==L,"bank LCM")
        for r,exc in zip([5,7],ex):
            require({p for p,(z,v) in rr.items() if gcd(z,v)%r==0}==exc,"exceptions")
        for s,(num,den) in zip((2,3,6),sums):
            hits=0
            allowed=sum(gcd(h,s)==1 for h in range(L))
            for z,v in rr.values():
                if v%gcd(s,z)==0:
                    hits+=sum(gcd(h,s)==1 for h in range(1,L,z))
            require(hits*den==allowed*num,"capacity")

def prove(c):
    names=set('q T shift q0 width k base J M R bound rows'.split())
    require(set(c)==names and all(type(c[k]) is int for k in names-{'rows'}),"schema")
    rows=c['rows']
    require(type(rows) is list and len(rows)==30 and all(type(a) is list and len(a)==4
            and all(type(i) is int for i in a) for a in rows),"rows schema")
    q,t,k,w=(c[s] for s in ('q','T','k','base'))
    require(2**900<q<2**930 and k==480 and w==3 and (q-1)%(1<<k)==0 and (1<<(2*k))>q,"q shape")
    require(pow(w,(q-1)//2,q)==q-1, "q order")
    require(t==2*q+1 and t%5==4 and t%8==3 and gcd(t,3)==1 and pow(2,q,t)==t-1,"T order")
    require((q*q+q-1)%19**3==18*19**2 and small_prime(19),"norm exponent")
    M=c['M']
    pp=[a[0] for a in rows]
    require(pp==sorted(set(pp)) and pp[0]==2 and prod(pp)==2*M and t>2*M, "cover product")
    require(all(small_prime(p) for p in pp),"cover primality")
    require(tuple(a[3] for a in rows)==PUBLISHED, "published residues")
    q0=c['q0']
    require(0<q0<2*M and all(q0%p==s for p,_,_,s in rows), "CRT")
    require(c['shift']==44 and c['J']==39587, "reconstruction choices")
    a,b=1,q0
    for _ in range(c['shift']):
        a,b=b,a+b
    require(gcd(b,4*M)==1 and 0<=c['R']<4*M and (b*c['R']-2*a-b)%(4*M)==0,"rotation")
    require(t%(4*M)==c['R'] and ((q-1)>>k)//M==c['J'], "CRT lift")
    require(c['width']==lcm(*(a[1] for a in rows))==5040, "rank lcm")
    f=seq(0,1,5042)
    require(f[5040]%(2*M)==0 and gcd(f[5041],2*M)==1, "scalar period")
    x,old=data_for(q,t,q0)
    for p,z,r,_ in rows:
        require(0<=r<z and f[z]%p==0 and all(f[d]%p for d in range(1,z)), "minimal rank")
        require(x[r]%p==0 and x[r+1]%p!=0, "zero index")
    require(all(gcd(a,2*M)>1 for a in x[1:5040:2]),"odd cover")
    require(all(gcd(a,2*M)>1 for a in old[:5040:2]),"published even cover")
    wheel_bound(q,c['bound'])

def run():
    c=json.loads(Path(__file__).with_name('certificate.json').read_text())
    prove(c)
    capacity(c["rows"])
    print('A PASS prime proofs, seed, CRT rotation, both covers, identities, wheel, Selberg inequalities, bank capacities')
    print('bound',c['bound'])
    failures=[]
    for i in range(30):
        alt=deepcopy(c)
        row=alt['rows'][i]
        row[2]=(row[2]+1)%row[1]
        failures.append(('wrong root '+str(row[0]),alt))
    for name,change in [('q',1<<480),('T',40),('base',-2),('k',1),('width',-2520),
                        ('q0',2),('J',1),('M',2),('R',4),('shift',2),('bound',1)]:
        alt=deepcopy(c)
        alt[name]+=change
        failures.append(('wrong '+name,alt))
    for i,j,v in [(0,1,6),(2,1,14),(12,1,63),(29,0,571385160581763),(6,3,1)]:
        alt=deepcopy(c)
        alt['rows'][i][j]=v
        failures.append(('altered row '+str(i),alt))
    for name,alt in failures:
        try:
            prove(alt)
        except ValueError as err:
            print('reject',name,'by',err)
        else:
            raise SystemExit('accepted mutation '+name)
    for n in (1,4,9,25,341,561,1105,1729,2047,3215031751):
        require(not small_prime(n), 'composite passes')
    print('A negatives rejected',len(failures)+10,'of',len(failures)+10)

if __name__=='__main__':
    run()
