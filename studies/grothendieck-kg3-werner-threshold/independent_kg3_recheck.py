#!/usr/bin/env python3
"""Independent fixed-point proof for the two-qubit Werner visibility certificate.

Python standard library only.  No reference results or verifier code are
read; every intermediate is recomputed from the gzipped certificate.

Usage:
    python3 -I -B independent_kg3_recheck.py [all|finish|geometry|bounds]
                                            [--cert PATH] [--work-dir DIR]

With no mode word (or 'all') the full proof is rebuilt from scratch.  All
intermediate files (node grid, accumulation partitions, counts, coefficient
table) are written inside a temporary directory that is removed on exit, so
the working tree stays clean; --work-dir DIR keeps them in DIR instead
(required for the 'finish' mode, which reuses a previous directory).
--cert PATH selects the certificate .json.gz (default: the file next to
this script).
"""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import sys
import json
import gzip
import hashlib
import struct
import tempfile
from pathlib import Path
from fractions import Fraction as Rat
from math import isqrt, comb, factorial
from functools import lru_cache
import multiprocessing as mp

HERE = Path(__file__).resolve().parent
CERT = HERE / "kg3_certificate.json.gz"
WORK = None
MODE = "all"
N = 3401
KAPPA = Rat(17823,10000)
TARGET = Rat(13839711,20000000)
SCALE = 1<<100
WEIGHT = 1<<40
COEF = 1<<44
BINS = [(20,32769,1048576),(24,4096,524304),(28,0,65536)]
T = 1<<56
D = 1<<84
PARTS = 4

def check(test, message):
    if not test:
        raise ArithmeticError(message)

def decimal(q, places=22):
    z = abs(q)*10**places
    a,b = divmod(z.numerator//z.denominator,10**places)
    return ('-' if q<0 else '') + str(a)+'.'+str(b).zfill(places)

def integers(a):
    if isinstance(a,dict):
        return all(map(integers,a.values()))
    if isinstance(a,list):
        return all(map(integers,a))
    return type(a) is int

def obj(items):
    check(len(dict(items))==len(items), 'duplicate key')
    return dict(items)

def load_input():
    stream = CERT.read_bytes()
    raw = gzip.decompress(stream)
    c = json.loads(raw,object_pairs_hook=obj)
    print('gzip sha256',hashlib.sha256(stream).hexdigest())
    print('json sha256',hashlib.sha256(raw).hexdigest())
    check(integers(c) and sorted(c)==['N','cells','m','pairs','radii','root','v_cert'],'input')
    check(all(len(c[t])==2 and min(c[t])>0 for t in ('root','v_cert')),'rationals')
    check(c['N']==N==2*c['m']-3 and c['m']==1702 and Rat(*c['v_cert'])==TARGET,'claim')
    check(len(c['radii'])==3 and len(c['cells'])==1025,'dimensions')
    pairs=c['pairs']
    check(len(pairs)==46 and sum(w for w,_ in pairs)==WEIGHT,'mixture')
    for w,ab in pairs:
        check(0<w<WEIGHT//16 and len(ab)==2,'weight / pair')
        for side in ab:
            check(sorted(side)==['M','coef','eta'] and 3200<=side['M']<=5600 and side['M']%2==0,'grid')
            check(len(side['coef'])==3 and all(len(r)==640 for r in side['coef']),'coefficients')
            check(len(side['eta'])==2 and 0<Rat(*side['eta'])<Rat(1,60),'width')
    print('weight numerators',min(w for w,_ in pairs),max(w for w,_ in pairs),sum(w for w,_ in pairs))
    return c

def round_div(a,b):
    return (a+b//2)//b

def ceiling(q):
    return -(-q.numerator//q.denominator)

def dy(q):
    return Rat(ceiling(q*SCALE),SCALE)

def sqrt_floor(q):
    return Rat(isqrt(q.numerator*SCALE**2//q.denominator),SCALE)

def sqrt_ceil(q):
    return sqrt_floor(q)+Rat(1,SCALE)

def atan_small(d):
    # 110 terms, ending negative
    return sum(Rat((-1)**j,(2*j+1)*d**(2*j+1)) for j in range(110))

PI0 = 4*(atan_small(2)+atan_small(3))
PI1 = PI0+Rat(1,1<<216)
PI = dy(PI1)
check(PI0>Rat(3141592653589793238462643383279,10**30) and
      PI1<Rat(3141592653589793238462643383280,10**30),'pi endpoints')

@lru_cache(None)
def ex(q):
    # Directed lower sum. Rounding loss <= 768 exp(q) / 2^192.
    # From term 769 on, ratio <= 1/6, first omitted < (384/769)^769.
    check(0<=q<=128,'exp argument')
    unit=1<<192
    a=b=unit
    for k in range(1,769):
        b=b*q.numerator//(k*q.denominator)
        if b==0:
            break
        a+=b
    return Rat(a,unit),Rat(a,unit-(1<<12))

def prelim(c):
    p = Rat(*c['root'])
    check(0<p<1,'root')
    a,b = p.as_integer_ratio()
    # Independent binomial formula using Rodrigues, times m! b^m.
    m=c['m']
    v=sum(comb(m,i)**2 * (a-b)**i * (a+b)**(m-i) for i in range(m+1))
    num,rem=divmod(factorial(m)*v,2**m)
    check(rem==0 and num<0,'Legendre sign')
    vals=[1,a]
    for j in range(1,m):
        vals=[vals[1],(2*j+1)*a*vals[1]-(j*b)**2*vals[0]]
    check(vals[-1]==num,'scaled recurrence')
    print('A_m negative, bits',num.bit_length(),'abs big-endian sha256',hashlib.sha256((-num).to_bytes((num.bit_length()+7)//8,'big')).hexdigest())
    # Direct sinh series, x < 1.
    x=PI/(2*KAPPA)
    check(0<x<1,'sinh domain')
    sh=sum(x**j/factorial(j) for j in range(1,32,2))+2*x**33/factorial(33)
    check(sh<1,'Krivine')
    print('sinh upper',decimal(sh),'q',p)

@lru_cache(None)
def rotation(m):
    # Rational polynomials at a 180-bit step. Accumulate at 168 bits.
    z=Rat(ceiling(PI1*(1<<180)/m),1<<180)
    r=1<<168
    def component(p):
        t=sum((-1)**i*z**(2*i+p)/factorial(2*i+p) for i in range(10))
        return ceiling(r*t)
    co,si=component(0),component(1)
    xx,yy=r,0
    tab=[]
    for _ in range(2*m):
        tab.append((round_div(xx,1<<68),round_div(yy,1<<68)))
        xx,yy=round_div(xx*co-yy*si,r),round_div(yy*co+xx*si,r)
    check(abs(xx-r)+abs(yy)<1<<20,'rotation error')
    return tab

# The vector arithmetic below uses a signed polynomial in 2^224. Its
# coefficients are linear combinations only. All lanes are checked by l1.
def fields(seq,width):
    bias=1<<(8*width-1)
    return int.from_bytes(b''.join((a+bias).to_bytes(width,'big') for a in seq),'big')

def broadcast(m,width):
    radix=1<<(width*8)
    return (radix**m-1)//(radix-1)

@lru_cache(2)
def bases(m):
    tab=rotation(m)
    shift=(1<<223)*broadcast(m,28)
    out=[]
    for k in range(1,640,2):
        c,s=zip(*(tab[k*i%(2*m)] for i in range(m)))
        out.append((fields(c,28)-shift,fields(s,28)-shift))
    return out

def normsq(a):
    return sum(v*v for v in a)

def scalar(a,b):
    return sum(x*y for x,y in zip(a,b))

def wedge(a,b):
    return tuple(a[j]*b[k]-a[k]*b[j] for j,k in ((1,2),(2,0),(0,1)))

def curve(side):
    m=side['M']
    eta=Rat(*side['eta'])
    table=bases(m)
    poly=[[0]*4 for _ in range(3)]
    l1=[0]*4
    bound0=bound1=bound2=dev=imag=complex_d=0
    H=1<<54
    for j,(co,si) in enumerate(table):
        k=2*j+1
        lo,hi=ex(k*eta)
        ch=(hi+1/lo)/2
        sh=(hi-1/hi)/2
        C=ceiling(ch*H)
        S=ceiling(sh*H)
        fn=0
        for row,z in zip(side['coef'],poly):
            a,b=row[2*j:2*j+2]
            fn+=a*a+b*b
            real=a*co+b*si
            quad=b*co-a*si
            z[0]+=real
            z[1]+=k*quad
            z[2]+=C*real
            z[3]+=S*quad
            for t,f in enumerate((1,k,C,S)):
                l1[t]+=(abs(a)+abs(b))*f
        amp=Rat(isqrt(fn)+1,COEF)
        bound0+=amp
        bound1+=k*amp
        bound2+=k*k*amp
        dev+=dy(amp*(ch-1))
        imag+=dy(amp*sh)
        complex_d+=dy(k*hi*amp)
    check(max(l1)*(SCALE+1)<1<<222 and max(l1[:2])<8*COEF,'linear capacity')
    check(bound0<3 and bound1<6 and bound2<320 and complex_d<26,'coefficient bounds')
    off=1<<223
    bias=off*broadcast(m,28)
    def extract(z,step):
        r=(z+bias).to_bytes(m*28,'big')
        return [round_div(int.from_bytes(r[i:i+28],'big')-off,step) for i in range(0,len(r),28)]
    pos,vel,U,V=[list(zip(*(extract(z[t],COEF*(1 if t<2 else H)) for z in poly))) for t in range(4)]
    half=PI/(2*m)
    slack=Rat(1,1<<84)
    jmin=min(wedge(x,v)[2] for x,v in zip(pos,vel))
    pole=min(x*x+y*y for x,y,z in pos)
    xmin=Rat(isqrt(min(map(normsq,pos))),SCALE)-bound1*half-slack
    xmax=Rat(isqrt(max(map(normsq,pos)))+1,SCALE)+bound1*half+slack
    vmax=Rat(isqrt(max(map(normsq,vel)))+1,SCALE)+bound2*half+slack
    jlo=Rat(jmin,SCALE**2)-bound0*bound2*half-slack
    rho=Rat(isqrt(pole),SCALE)-bound1*half-slack
    check(jlo>0 and rho>Rat(1,2) and xmin>Rat(1,2) and xmax<3,'simple graph')
    check(vmax/xmin<4 and 2*half*bound1<rho,'speed / angular step')
    # Work with the oriented ray +x instead of a sign count on x.
    # Count crossings on the full polygon. Also certify the original sign test.
    check(min(abs(x) for x,y,z in pos)>SCALE>>36,'x sign separation')
    ring=pos+[tuple(-i for i in p) for p in pos]
    edges=list(zip(ring,ring[1:]+ring[:1]))
    check(min(wedge(x,y)[2] for x,y in edges)>SCALE**2>>48,'polygon orientation')
    count=sum(a[1]<=0<b[1] for a,b in edges)
    check(count==1 and sum((a[0]>0)!=(b[0]>0) for a,b in edges)==2,'winding')
    check(xmin-dev>imag and dev+imag<Rat(1,8),'analyticity')
    # At strip nodes enclose C=|U cross V| and A=U.U-V.V separately.
    # Independently extend both extrema of A by the centered cosine bound.
    eps=1<<156  # 2^-44 in scale^2
    cr=[isqrt(normsq(wedge(u,v)))+1+eps for u,v in zip(U,V)]
    re=[normsq(u)-normsq(v) for u,v in zip(U,V)]
    amin=Rat(min(re)-eps,SCALE**2)
    amax=Rat(max(re)+eps,SCALE**2)
    check(amin>0,'strip nodes')
    nt=Rat(max((a*SCALE+b-eps-1)//(b-eps) for a,b in zip(cr,re)),SCALE)
    angle=1278*half
    check(0<angle<1,'cosine denominator')
    coslow=1-angle**2/2
    # max h <= max_grid h + (max_grid-min_grid)*(sec(angle)-1)/2
    factor=(1/coslow-1)/2
    dlow=amin-(amax-amin)*factor
    check(dlow>Rat(1,4),'strip sine-kernel bound')
    lower=Rat(max(cr),SCALE**2)+nt*amax
    tau=dy(nt+lower*factor/dlow)
    check(tau<Rat(1,32),'complex ellipse')
    # cosh(2t) <= 1+4t^2 in range
    one_error=dy(2*ex(N*tau)[1]*complex_d*(2+4*tau**2)/(sqrt_floor(dlow)*(ex(2*m*eta)[0]-1)))
    pvec=[]; dvec=[]
    for x,v in zip(pos,vel):
        r2=normsq(x)
        rv=scalar(x,v)
        length=isqrt(r2<<96)
        pvec.append(tuple(round_div(t<<138,length) for t in x))
        dvec.append(tuple(round_div((a*r2-t*rv)<<138,length*r2) for a,t in zip(v,x)))
    check(max(map(normsq,pvec))<4<<180 and max(map(normsq,dvec))<16<<180,'normalized nodes')
    return pvec,dvec,dy(vmax/xmin),one_error,[dy(v) for v in (jlo,rho,xmin,xmin-dev-imag,dlow,nt,tau,vmax/xmin,one_error)]

def axis_check(side,p,d):
    # At 0 and pi/2 the raw coordinates and derivatives are integers in
    # coefficient units. Compare normalized squares as rational inequalities.
    for j in (0,side['M']//2):
        x=[]; y=[]
        for r in side['coef']:
            if j==0:
                x.append(sum(r[::2]))
                y.append(sum(k*r[k] for k in range(1,640,2)))
            else:
                x.append(sum((-1)**i*r[2*i+1] for i in range(320)))
                y.append(-sum((-1)**i*(2*i+1)*r[2*i] for i in range(320)))
        l=normsq(x)
        xd=scalar(x,y)
        for v,f,a in [(p[j],x,1),(d[j],[l*b-u*xd for u,b in zip(x,y)],l)]:
            for u,b in zip(v,f):
                check(u*b>=0 and max(0,abs(u)-1)**2*a*a*l <= (b<<90)**2 <=
                      (abs(u)+1)**2*a*a*l,'exact axis control')

def store_grid(c):
    # Save independent 90-bit point/tangent samples for the binning stage.
    rows=[]
    alias=0
    stats=[]
    samples=[]
    for i,(w,pair) in enumerate(c['pairs']):
        data=[curve(s) for s in pair]
        for side,(p,d,speed,err,row) in enumerate(data):
            axis_check(pair[side],p,d)
            stats.append(row)
            for j in [0,1,len(p)//3,len(p)-1]:
                samples.append([i,side,j,p[j],d[j]])
        a,b=data
        alias+=Rat(w,WEIGHT)*(a[2]*b[3]+b[2]*a[3])
        rows.append([[p,d] for p,d,*_ in data])
    check(alias>0 and alias<Rat(1,10**9),'aliasing')
    print('exact axes checked',2*len(stats))
    for name,col in zip('J rho xmin strip_gap Dlow node_tau tau speed alias'.split(),zip(*stats)):
        print(name,decimal(min(col)),decimal(max(col)))
    print('analytic alias upper',decimal(alias))
    (WORK / 'spots.json').write_text(json.dumps(samples))
    packed=json.dumps([alias.as_integer_ratio(),rows],separators=(',',':')).encode()
    print('90-bit grid sha256',hashlib.sha256(packed).hexdigest())
    if MODE=='finish':
        check(packed==(WORK / 'grid.json').read_bytes(),'node stage mismatch')
    else:
        (WORK / 'grid.json').write_bytes(packed)
    return alias,rows

# Independent deposition. Fold before locating a bin. Round the inner product
# at 56 bits and retain the entire offset for every power, including the cube.
# The odd symmetry is applied only to the derivative weight.
SLOTS=(0,169,320,489)
WIDTH=88
def tally(group):
    arrays=[[0]*(b+1) for _,a,b in BINS]
    middle,near,end=arrays
    coarse_start=32769<<36
    count=mass_lo=mass_hi=mass_mid=0
    for pair in range(group,len(GRID),PARTS):
        (p,g),(q,h)=GRID[pair]
        m=len(p); n=len(q)
        w=WEIGHTS[pair]
        check(16*w<WEIGHT and m*n>=10**7,'lane size')
        # scale 60 on both positions, 88 on the weighted tangent, 60 on the other
        def reduce60(x):
            return (x+(1<<29))>>30
        def weighted(x):
            return round_div(x*w,4*WEIGHT*m*n)
        unit=broadcast(m,16)
        def vectors(rows,f):
            return [fields(map(f,column),16)-(unit<<127) for column in zip(*rows)]
        a,b,c=vectors(p,reduce60)
        i,j,k=vectors(g,weighted)
        bias=unit<<63
        for y,v in zip(q,h):
            dot=a*reduce60(y[0])+b*reduce60(y[1])+c*reduce60(y[2])+bias
            deriv=i*reduce60(v[0])+j*reduce60(v[1])+k*reduce60(v[2])+bias
            # Each high word is a signed nearest integer, within one unit.
            ts=memoryview(dot.to_bytes(16*m,'big',signed=True)[::-1]).cast('q')[1::2].tolist()
            ds=memoryview(deriv.to_bytes(16*m,'big',signed=True)[::-1]).cast('q')[1::2].tolist()
            for t,l in zip(ts,ds):
                if t<0:
                    t=-t
                    l=-l
                u=T-t
                if u>=coarse_start:
                    r=(u+34359738368)>>36
                    z=u-(r<<36)
                    mass_mid+=abs(l)
                    middle[r]+=l*((z<<169)+1)*((z*z<<320)+1)
                elif u>=17592186044416:
                    r=(u+2147483648)>>32
                    z=(u-(r<<32))<<4
                    mass_lo+=abs(l)
                    near[r]+=l*((z<<169)+1)*((z*z<<320)+1)
                else:
                    if u<0:
                        check(u>=-2,'endpoint rounding')
                        u=0
                    r=(u+134217728)>>28
                    z=(u-(r<<28))<<8
                    mass_hi+=abs(l)
                    end[r]+=l*((z<<169)+1)*((z*z<<320)+1)
        count+=m*n
        print('partition',group,'pair',pair,'products',count,flush=True,file=PROGRESS)
    check(mass_mid+mass_lo+mass_hi<16*D,'group mass')
    path=WORK / ('partition%d.bin'%group)
    with path.open('wb') as out:
        for x,(_,start,stop) in zip(arrays,BINS):
            check(not any(x[:start]),'underflow bins')
            for r in range(start,stop+1,8192):
                out.write(b''.join(a.to_bytes(WIDTH,'big',signed=True) for a in x[r:r+8192]))
    return [count,mass_mid,mass_lo,mass_hi,hashlib.sha256(path.read_bytes()).hexdigest()]

def accumulate(cert,grid):
    global GRID, WEIGHTS, PROGRESS
    GRID=grid
    WEIGHTS=[p[0] for p in cert['pairs']]
    with open(WORK / 'partitions.log','w') as PROGRESS:
        with mp.get_context('fork').Pool(PARTS) as pool:
            stats=pool.map(tally,range(PARTS))
    (WORK / 'counts.json').write_text(json.dumps(stats))
    return stats

# Check every radius and create disjoint integration cells. Worst cases in the
# middle/near fine ranges occur at the smallest u. Use global bound at ends.
def ellipse(u,r):
    check(0<=u<=1 and r>0,'ellipse domain')
    if u>=2*r and 2-u>=2*r:
        return sqrt_ceil(2*r*r/(u*(2-u))),1
    return sqrt_ceil(2*r),0

def error_function(u,h,r,k):
    check(0<h<r,'strict Taylor radius')
    t,branch=ellipse(u,r)
    return dy(ex(N*t)[1]*(h/r)**k*r/(r-h)),branch

def validate_cells(c):
    tips=[a for _,a,b in BINS]
    fine=[]
    worst=[0]*3
    growth=1
    counts=[[0,0] for _ in range(3)]
    for (bits,a,b),radius in zip(BINS,c['radii']):
        check(len(radius)==2 and min(radius)>0,'fine radius format')
        f,branch=error_function(Rat(a,2**bits),Rat(1,2**(bits+1)),Rat(*radius),4)
        fine.append(f)
        print('fine bits',bits,'interior ellipse',branch,'error',decimal(f))
    for l,i,j,s,t in c['cells']:
        check(l in (0,1,2) and t>0 and s>t,'level / multiplier')
        bits,a,b=BINS[l]
        check(a<=i==tips[l]<=j<=b,'cell coverage')
        tips[l]=j+1
        center=Rat(i+j,2**(bits+1))
        dis=Rat(4+j-i,2**(bits+1))
        rem,branch=error_function(center,dis,dis*Rat(s,t),24)
        counts[l][branch]+=1
        worst[l]=max(worst[l],rem)
        power=dy(ex(N*ellipse(center,dis)[0])[1])
        growth=max(growth,power)
    check(tips==[b+1 for _,a,b in BINS] and growth<512,'end coverage or growth')
    print('coarse counts [global,interior]',counts,'growth',decimal(growth))
    print('coarse errors',*[decimal(a) for a in worst])
    return fine,worst,growth

# All moments after deposition are unpacked. Transpose the Chebyshev recurrence
# and propagate functionals of the shifted monomials. No packed recurrence,
# no approximate Legendre coefficients, and no truncation to odd update steps.
FIX=110
def integrate(row):
    l,first,last,s,t,raw=row
    bits=BINS[l][0]
    span=last-first+4
    center=first+last
    weights=[[] for _ in range(4)]
    for p in raw:
        for q,shift in enumerate(SLOTS):
            a=p% (1<<(SLOTS[q+1]-shift)) if q<3 else p
            if q<3 and a>=1<<(SLOTS[q+1]-shift-1):
                a-=1<<(SLOTS[q+1]-shift)
            check(abs(a)<=1<<(89+35*q),'signed extraction')
            weights[q].append(a)
            if q<3:
                p=(p-a)>>(SLOTS[q+1]-shift)
    nodes=list(range(first-last,last-first+1,2))
    # z=(2*b-center+2*e)/span. L(z^j) contains just the q<=3 terms.
    vector=[]
    for j in range(24):
        v=0
        for q in range(min(3,j)+1):
            if j>q:
                weights[q]=[a*b for a,b in zip(weights[q],nodes)]
            v+=comb(j,q)*sum(weights[q]) << (35*(3-q))
        vector.append(round_div(v<<FIX,(D<<105)*span**j))
    check(max(map(abs,vector))<64<<FIX,'transpose initial norm')
    # L applied to z^i T_k, computed modulo z^24.
    steps=bits+1
    mid=2**steps-center
    prev=vector+[0]
    cur=[round_div(mid*prev[r]-span*prev[r+1],1<<steps) for r in range(24)]+[0]
    out=[cur[0]]
    for degree in range(2,N+1):
        nxt=[((mid*cur[r]-span*cur[r+1])>>bits)-prev[r] for r in range(24)]
        prev,cur=cur,nxt+[0]
        if degree&1:
            out.append(cur[0])
    return out

def all_coefficients(c,stats):
    bufs=[]
    for index,(_,a,b,d,digest) in enumerate(stats):
        buf=(WORK / ('partition%d.bin'%index)).read_bytes()
        check(hashlib.sha256(buf).hexdigest()==digest,'stage digest')
        bufs.append(memoryview(buf))
    def items():
        indices=[0,sum(b-a+1 for bit,a,b in BINS[:1]),sum(b-a+1 for bit,a,b in BINS[:2])]
        for l,i,j,r,t in c['cells']:
            start=WIDTH*(indices[l]+i-BINS[l][1])
            stop=start+WIDTH*(j-i+1)
            bins=[sum(int.from_bytes(b[o:o+WIDTH],'big',signed=True) for b in bufs)
                  for o in range(start,stop,WIDTH)]
            yield (l,i,j,r,t,bins)
    moments=[0]*((N+1)//2)
    with mp.get_context('fork').Pool(PARTS) as pool:
        for vals in pool.imap(integrate,items(),chunksize=4):
            check(len(vals)==len(moments),'orders')
            moments=[a+b for a,b in zip(moments,vals)]
    check(max(map(abs,moments))<3<<FIX,'functional mass')
    # Exact integers C(2i,i), no recurrent rounding of g.
    choose=[comb(2*i,i) for i in range(N+1)]
    ans=[]
    for i in range(len(moments)):
        n=2*i+1
        total=sum(moments[i-j]*choose[j]*choose[n-j] for j in range(i+1))
        ans.append(Rat(total*2*(2*n+1), n*(n+1)<<(FIX+2*n)))
    return ans

def finalize(c,stats,alias,bounds,vals):
    cnt,*masses=[sum(a) for a in zip(*(r[:4] for r in stats))]
    check(cnt==sum(a['M']*b['M'] for _,(a,b) in c['pairs'])==951160000,'products')
    check(sum(masses)<2*D,'mass')
    print('products',cnt,'absolute masses [units 2^-84]',masses)
    mass=[Rat(a,D) for a in masses]
    fine,coarse,growth=bounds
    # Allow two dyadic units in t and d, plus independent tangent tabulation.
    # Markov alone is adequate, even right at +-1.
    errors={'alias':alias,'tangent':Rat(1,1<<54)+Rat(2*cnt,D),
            'argument':sum(mass)*N*N*Rat(2,T),
            'fine':scalar(mass,fine),
            'coarse':scalar(mass,coarse)*Rat(4,3),
            'transpose':Rat(24*growth*(N+2)**2,1<<FIX)*len(c['cells'])}
    for name,q in errors.items():
        print('error',name,decimal(q,26))
    total=dy(sum(errors.values()))
    print('uniform budget (ceiling / 2^100)',(total*SCALE).numerator,decimal(total))
    check(0<total<Rat(1,10**8),'budget')
    # Sum directed dyadic enclosures, 140 fractional bits, to avoid the
    # needless denominator growth of a sum of 1700 different fractions.
    weights=[Rat(2*n+1,n*(n+1)) for n in range(1,N+1,2)]
    first=vals[0]-weights[0]*total
    certified=Rat(sum(ceiling((abs(a)+b*total)*(1<<140))
                      for a,b in zip(vals[1:],weights[1:])),1<<140)
    check(first>0 and certified>=0,'positive interval')
    q=Rat(*c['root'])
    result=q*first/(1+KAPPA*certified)
    print('central c1',decimal(vals[0],28))
    print('central tail',decimal(sum(map(abs,vals[1:])),28))
    for title,x in [('c1_lower',first),('S_upper',certified),('v_lower',result),
                    ('excess',result-TARGET),('K_target',1/TARGET)]:
        print(title,x,decimal(x,26))
    check(result>TARGET and 1/TARGET<Rat(14451168815,10**10),'certification failed')
    check(TARGET>Rat(69198527604950,10**14) and 1/TARGET<Rat(1445117453523,10**12),'comparison')
    (WORK / 'independent_coefficients.tsv').write_text(''.join(
        f'{2*j+1}\t{decimal(v,35)}\t{decimal(ceiling(err*total*10**35)*Rat(1,10**35),35)}\n'
        for j,(v,err) in enumerate(zip(vals,weights))))
    print('VERIFIED',TARGET)

def run():
    c=load_input()
    prelim(c)
    bounds=validate_cells(c)
    if MODE=='bounds':
        return
    alias,grid=store_grid(c)
    if MODE=='geometry':
        return
    if MODE=='finish':
        stats=json.loads((WORK / 'counts.json').read_text())
    else:
        stats=accumulate(c,grid)
    for j,data in enumerate(stats):
        print('partition',j,*data)
    values=all_coefficients(c,stats)
    finalize(c,stats,alias,bounds,values)


def main():
    global CERT, WORK, MODE
    args=sys.argv[1:]
    flags=[]
    work_dir=None
    i=0
    while i<len(args):
        a=args[i]
        if a=='--cert':
            i+=1
            check(i<len(args),'--cert needs a path')
            CERT=Path(args[i])
        elif a=='--work-dir':
            i+=1
            check(i<len(args),'--work-dir needs a path')
            work_dir=Path(args[i])
        else:
            flags.append(a)
        i+=1
    check(flags in ([],['all'],['finish'],['geometry'],['bounds']),'unknown mode')
    MODE=flags[0] if flags else 'all'
    if MODE=='finish':
        check(work_dir is not None,'finish mode needs --work-dir')
    # Portability: the packed word arithmetic assumes a little-endian host
    # with fixed native type sizes; fail cleanly otherwise.
    check(sys.byteorder=='little','native word order')
    for code,size in (('q',8),('Q',8),('I',4),('H',2)):
        check(struct.calcsize(code)==size,'native type size of '+code)
    if work_dir is None:
        with tempfile.TemporaryDirectory(prefix='kg3_recheck_') as td:
            WORK=Path(td)
            run()
    else:
        WORK=work_dir
        WORK.mkdir(parents=True,exist_ok=True)
        run()


if __name__=='__main__':
    main()
