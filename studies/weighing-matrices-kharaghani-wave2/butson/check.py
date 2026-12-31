"""Offline independent arithmetic checks. Use --full for the order-15 enumerations."""
import csv
import io
import sys
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
QS = (3,4,5,6,7,8,9,10,12)


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def read(path):
    with (BASE/path).open(newline='') as f:
        return list(csv.DictReader(f))


def divisor(n,q):
    """A prime of odd valuation inducing conjugation by a power of Frobenius."""
    for p in range(2,n+1):
        if n%p or q%p==0 or any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        x=n
        e=0
        while x%p==0:
            x//=p
            e+=1
        if e%2:
            for j in range(1,q+1):
                if pow(p,j,q)==q-1:
                    return p,j
    return None


def screen():
    data=read('aalto.csv')
    require([int(row['n']) for row in data]==list(range(2,22)), 'small table')
    def status(n,q):
        if n==1:
            return 'E'
        source=data[n-2][str(q)] if n<=21 else None
        prime={3:3,4:2,5:5,7:7,8:2,9:3}.get(q)
        if prime and n%prime:
            require(source in (None,''),'prime-power conflict')
            return 'P'
        if n%2 and divisor(n,q):
            require(source in (None,'','0'),'determinant conflict')
            return 'D'
        if source is not None:
            require(source!='','unresolved blank')
            return {'U':'U','0':'X'}.get(source,'E')
        if q in (4,8) or (q%2==0 and n%4==0):
            return 'E'
        if q in (3,9) and n in (24,27,30,36,48,54,63):
            return 'E'
        if q==7 and n in (28,49,56):
            return 'E'
        if q in (5,10) and n in (25,50):
            return 'E'
        if q in (6,12) and (n%2==0 or n in (25,27,31,39,49,57,63)):
            return 'E'
        if q==10 and n in (34,38,45,49):
            return 'E'
        if (q==3 and n in (39,42,57,60)) or (q==5 and n in (30,40,55,60)) or (q==6 and n in (37,43,61)):
            return 'U'
        if q==5 and n==45:
            return 'Z'
        return '?'
    result=io.StringIO()
    wr=csv.writer(result,lineterminator='\n')
    wr.writerow(('n',*QS))
    tally=Counter()
    for n in range(1,65):
        row=[status(n,q) for q in QS]
        wr.writerow((n,*row))
        tally.update(row)
    if sys.argv[1:]==['--table']:
        print(result.getvalue(),end='')
        return
    require(result.getvalue()==(BASE/'table.csv').read_text(),'screen')
    require(sum(tally.values())==576,'cell count')
    print('Butson screen', ' '.join(f'{k}={v}' for k,v in sorted(tally.items())))
    excluded=[]
    for q,orders in [(3,(39,42,57,60)), (5,(30,40,55,60)), (7,(42,63))]:
        for n in orders:
            if n%q==0 and n%(q*q) and divisor(n,q):
                excluded.append((n,q,*divisor(n,q)))
    require(excluded==[(42,3,2,1),(60,3,5,1),(30,5,2,2),(40,5,2,2),(60,5,3,2),(42,7,3,3)],'cocyclic norm tests')


def signs():
    records=read('pairs.csv')
    require([int(r['n']) for r in records]==[14,22,26],'two-block orders')
    for r in records:
        p=int(r['n'])//2
        mask=(1<<p)-1
        def rotate(x,j):
            return ((x<<j)|(x>>(p-j)))&mask
        def canonical(x):
            return min(rotate(x,j) for j in range(p))
        def profile(x):
            return tuple(p-2*(x^rotate(x,h)).bit_count() for h in range(1,1+p//2))
        signs={x:profile(x) for x in range(mask+1) if 2*x.bit_count()<p and canonical(x)==x}
        allowed={(a,b) for a in signs for b in signs if a<=b and all((u+v)%5==0 for u,v in zip(signs[a],signs[b]))}
        def scale(x,u):
            return canonical(sum(((x>>j)&1)<<((u*j)%p) for j in range(p)))
        a,b=int(r['signA']),int(r['signB'])
        require(all(x+y==10 for x,y in zip(profile(a),profile(b))),'projected sum')
        orbit={tuple(sorted((scale(a,u),scale(b,u)))) for u in range(1,p)}
        require(orbit==allowed, 'missing sign pair')
        size=5**(p-1)
        require((int(r['examinedA']),int(r['examinedB']),int(r['found']))==((size-1)//4+1,size,0),'phase counts')
    print('Sign projections checked for lengths 7, 11, 13')


ZERO=(0,0,0,0)
ROOTS=[(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(-1,0,1,0),(0,-1,0,1)]
ROOTS+= [tuple(-x for x in r) for r in ROOTS]


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def complement(x):
    return tuple(-a-b for a,b in zip(x,ROOTS[0]))


def norm(x):
    return tuple(sum(a*b*ROOTS[i-j][k] for i,a in enumerate(x) for j,b in enumerate(x)) for k in range(4))


def border():
    counts=Counter({ZERO:1})
    log=read('border.csv')
    require([r['group'] for r in log]==['7x1x1','8x1x1','4x2x1','2x2x2','D8','Q8'],'group coverage')
    for m in range(1,9):
        next_counts=Counter()
        for x,k in counts.items():
            for r in ROOTS:
                next_counts[plus(x,r)]+=k
        counts=next_counts
        if m<7:
            continue
        solutions={x for x in counts if complement(x) in counts and plus(norm(x),norm(complement(x)))==(m+1,0,0,0)}
        alpha=(-1,2,1,-1) if m==7 else (0,0,0,2)
        orbit=set()
        for u in (1,5,7,11):
            x=tuple(sum(c*ROOTS[u*i%12][j] for i,c in enumerate(alpha)) for j in range(4))
            orbit.update((x,complement(x)))
        require(solutions==orbit and len(orbit)==4,'orbit of block sums')
        rows=log[:1] if m==7 else log[1:]
        for row in rows:
            for x,col,words in [(alpha,'alpha','wordsA'),(complement(alpha),'beta','wordsB')]:
                require(int(row[col])==sum(t*128**j for j,t in enumerate(x)) and counts[x]==int(row[words]),'block sum counts')
            require(2*m+1==int(row['n']) and int(row['hits'])==0 and int(row['cross_tests'])==(m*int(row['top_pairs']))**2,'alignment counts')
    # The weighted orthogonality equation for the two fixed rows at order 17.
    valid=[]
    for b in ROOTS:
        for u,v in product(ROOTS,repeat=2):
            tot=plus(plus(ROOTS[0],u),v)
            if plus(plus(ROOTS[0],b),tuple(5*x for x in tot))==ZERO:
                valid.append((b,u,v))
    require(valid==[(ROOTS[6],ROOTS[4],ROOTS[8]),(ROOTS[6],ROOTS[8],ROOTS[4])],'fixed rows')
    require(read('five.csv')==[dict(words='4148',keys='2138',triples='127572',representatives='1585',options='241334',aligned='0',successes='0')],'five-orbit search')
    print('Border sums and fixed-row equations checked')


def further_searches():
    records=read('prime.csv')
    require(len(records)==17,'prime case count')
    for r in records:
        m,q,g=(int(r['n'])//3,int(r['q']),int(r['g']))
        seen={0}
        count=0
        for j in range(1,m):
            if j in seen:
                continue
            count+=1
            while j not in seen:
                seen.add(j)
                j=j*g%m
        require(int(r['words'])==q**count and int(r['joined'])==int(r['hits'])==0,'prime block census')
    records=read('sextic.csv')
    require(len(records)==12,'sixth-root count')
    for r in records:
        m=int(r['n'])//2
        # z^2=z-1, conjugation sends z to 1-z.
        a,b=int(r['alpha']),int(r['beta'])
        solutions=set()
        for x,y in product(range(-m,m+1),repeat=2):
            if (2*x+1)**2+(2*x+1)*2*y+(2*y)**2==2*m+1:
                solutions.add(x+y*128)
        y=(a+64)//128
        c=a-255*y
        require(solutions=={a,b,c,-1-c} and a+b==-1 and int(r['hits'])==0,'sixth-root sums')
    print('Prime and sixth-root search restrictions checked')


def controls():
    hits=[(int(r['n']),int(r['g'])) for r in read('mult.csv') if int(r['found'])]
    require(hits==[(34,4),(38,18),(50,7)],'multiplier witnesses')
    pairs=(BASE/'mult_words.txt').read_text().splitlines()
    require(len(pairs)==len(hits),'witness count')
    for (n,g),line in zip(hits,pairs):
        u,v=([int(x) for x in w] for w in line.split())
        m=n//2
        for w in (u,v):
            require(len(w)==m and all(w[g*j%m]==w[j] for j in range(m)),'multiplier')
        H=[]
        for k in range(m):
            H.append(u[k:]+u[:k]+v[k:]+v[:k])
            H.append([(5-v[(i-k)%m])%10 for i in range(m)]+[-u[(i-k)%m]%10 for i in range(m)])
        for i,row in enumerate(H):
            for other in H[:i]:
                a=Counter((x-y)%10 for x,y in zip(row,other))
                require(len({(-1)**j*(a[j]-a[j+5]) for j in range(5)})==1,'cyclotomic remainder')
    print('Three tenth-root search controls checked by full row products')


if __name__=='__main__':
    screen()
    if sys.argv[1:]!=['--table']:
        signs()
        border()
        further_searches()
        controls()
        if sys.argv[1:]==['--full']:
            import runpy
            runpy.run_path(str(BASE/'fifteen.py'),run_name='__main__')
            runpy.run_path(str(BASE/'seventeen.py'),run_name='__main__')
