"""Exact rational Delsarte/spherical and balanced constant-weight certificates."""
from fractions import Fraction as F
from math import comb, isqrt
from itertools import combinations
from pathlib import Path
import json

def add(a,b):
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a),len(b)))]

def scale(a,b):
    return [x*b for x in a]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def poly_eval(p,t):
    r = 0
    for x in p[::-1]:
        r = r*t+x
    return r

def gegen(d,n):
    # P_k(1)=1. Store monomials in ascending degree order.
    p = [[F(1)],[F(0),F(1)]]
    for k in range(1,n):
        p.append(add([0]+scale(p[k],F(2*k+d-2,k+d-2)),
                     scale(p[k-1],F(-k,k+d-2))))
    assert all(sum(g)==1 for g in p)
    return p

def expand(d,f):
    coeff = []
    for g in reversed(gegen(d,len(f)-1)):
        c = f[-1]/g[-1]
        coeff.append(c)
        f = add(f,scale(g,-c))
        assert f.pop()==0
    return coeff[::-1]

def bernstein(f,a,b):
    # Expand f(a+(b-a)u) in degree n Bernstein basis on [0,1].
    n = len(f)-1
    p = [sum(f[j]*comb(j,i)*a**(j-i) for j in range(i,n+1))*(b-a)**i
         for i in range(n+1)]
    return [sum(p[i]*F(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]

def certify_sign(f,lo,hi,depth=0):
    vals = bernstein(f,lo,hi)
    if max(vals)<=0:
        return 1
    assert depth<24 and vals[0]<=0 and vals[-1]<=0, (lo,hi,max(vals))
    mid=(lo+hi)/2
    return certify_sign(f,lo,mid,depth+1)+certify_sign(f,mid,hi,depth+1)

def factored(d,roots):
    f=[F(1)]
    for t in roots:
        f=add([0]+f,scale(f,-t))
    return f,expand(d,f)

def packing(d):
    # The squared factors give an exact sign proof at the interior zeros.
    if d in (8,24):
        r = [F(-1,2),F(0)] if d==8 else [F(i,4) for i in range(-2,2)]
        roots = [F(-1), F(1,2)] + 2*r
        f,c = factored(d,roots)
        assert all(roots.count(x)%2==0 for x in r)
        assert sum(c)/c[0] == {8:240,24:196560}[d]
        proof = dict(roots=roots)
    else:
        if d==4:
            # Rounding error at a double root is avoided by lowering c0.
            c = list(map(F, ['0.999','3.6181','6.1156','7.0393','5.0199',
                             '2.313',0,0,0,'0.4525']))
        else:
            # Rounded from the optional exact grid LP. The Bernstein
            # certificate below, not that grid, proves the continuous bound.
            assert d==16
            c = [F(199999,200000)] + [F(v,10**10) for v in [
                126111638015,738745677961,2718974444709,6995619826403,
                13288020222272,18742593254920,19376298861477,13490118059314,
                5024528955631,0,0,1588329544560,1038467651982,0]]
        f=[]
        for p,x in zip(gegen(d,len(c)-1),c,strict=True):
            f=add(f,scale(p,x))
        proof=dict(bernstein_leaves=certify_sign(f,F(-1),F(1,2)))
    assert c[0]>0 and min(c)>=0 and expand(d,f)==c
    bound=sum(c)/c[0]
    assert int(bound)=={4:25,8:240,16:8313,24:196560}[d]
    return dict(P_coeff=c,monomials=f,max_inner_product=F(1,2),
                M_upper=bound,integer_upper=int(bound),**proof)

def balanced(d):
    # Johnson distance i is half Hamming distance. At weight d/2 the
    # embedding in dimension d-1 gives the degree 1,2 positive kernels.
    w=d//2
    x=[1-F(4*i,d) for i in range(w+1)]
    freq=[comb(w,i)**2 for i in range(w+1)]
    kernels=[[F(1)]*(w+1), x, [((d-1)*t*t-1)/(d-2) for t in x]]
    for j in range(3):
        for k in range(j):
            assert dot(freq,[a*b for a,b in zip(kernels[j],kernels[k])])==0
    c=[F(1,d-1),F(1),F(d-2,d-1)]
    vals=[dot(c,v) for v in zip(*kernels)]
    assert all(v<=0 for v in vals[d//4:])
    bound=vals[0]/c[0]
    # Matching constant-weight packings, independent of the dual.
    if d==24:
        # Paley, q=23. Row sums vanish outside the first row.
        squares={i*i%23 for i in range(1,23)}
        rows=[[1]+[1 if (i-j)%23 in squares else -1 for j in range(23)]
              for i in range(23)]
    else:
        rows=[[(-1)**((i&j).bit_count()) for j in range(d)] for i in range(1,d)]
    code=rows+[scale(r,-1) for r in rows]
    assert all(sum(r)==0 for r in code)
    assert max(dot(a,b) for a,b in combinations(code,2))==0
    assert len(code)==bound==2*(d-1)
    return dict(M=int(bound),weight=w,min_hamming=w,Q_coeff=c,values=vals,
                words=[''.join('1' if x>0 else '0' for x in r) for r in code])

def vertex_solve(active):
    a=[list(map(F,row)) for row in active]
    for j in range(len(a)):
        k=next((i for i in range(j,len(a)) if a[i][j]),None)
        if k is None:
            return None
        a[k],a[j]=a[j],a[k]
        a[j]=scale(a[j],1/a[j][j])
        for i in range(len(a)):
            if j!=i:
                a[i]=add(a[i],scale(a[j],-a[i][j]))
    return [row[-1] for row in a]

def shell(d):
    if d==24:
        # External input, Theorem 1 and Sec. 3 of the contact polytope
        # classification cited in FINDINGS. v dot minimal_vector <= 2.
        return dict(M=196560,polar_radius_sq=F(8,3),cosine_sq=F(3,8),
                    input="Leech contact polytope classification")
    assert d in (4,8)
    # Intersect the polar (v dot root <= 1) with the even signed
    # permutation chamber x1 >= ... >= x_{d-1} >= |x_d|.
    constraints=[]
    for i in range(d-1):
        row=[0]*(d+1)
        row[i],row[i+1]=-1,1
        constraints.append(row)
    constraints += [[0]*(d-2)+[-1,-1,0], [1,1]+[0]*(d-2)+[1]]
    if d==8:
        constraints.append([1]*d+[2])
    vertices=set()
    for active in combinations(constraints,d):
        v=vertex_solve(active)
        if v and all(dot(row[:-1],v)<=row[-1] for row in constraints):
            vertices.add(tuple(v))
    m=max(dot(v,v) for v in vertices)
    assert m==1
    return dict(M=24 if d==4 else 240,polar_radius_sq=m,cosine_sq=1/(2*m),
                chamber_vertices=sorted(vertices))

# Rational enclosures only. No conversion to a binary floating-point value.
def sqrt_bounds(q):
    den=10**14
    a=isqrt(q.numerator*den**2//q.denominator)
    lower=F(a,den)
    upper=lower if lower*lower==q else lower+F(1,den)
    assert lower**2<=q<=upper**2
    return lower,upper

def chord(cos2):
    a,b=sqrt_bounds(cos2)
    return [2-2*b,2-2*a]

def cap_floor(d,M):
    # |S^(d-2)|/|S^(d-1)| = 4^k / (pi * C(2k,k)), k=d/2-1.
    # Use a strict lower bound for pi via the alternating Machin series.
    def atan_partial(n,count):
        return sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(count))
    pi_lo = 16*atan_partial(5,8)-4*atan_partial(239,3)
    assert pi_lo>F(314159,100000)
    k=d//2-1
    c=4**k/(pi_lo*comb(2*k,k))
    def fails(t):
        return (M*c)**2*(1-t*t)**(d-1)<((d-1)*t)**2
    # M caps of threshold t have combined area below one.
    den=10**10
    lo,hi=0,den
    while hi-lo>1:
        mid=(hi+lo)//2
        if fails(F(mid,den)): hi=mid
        else: lo=mid
    t=F(hi,den)
    assert 0<t<1 and fails(t)
    return 2-2*t

def covering(d):
    # Prefix-optimal ternary witness v_i = sqrt(i)-sqrt(i-1).
    lo=hi=F(0)
    for i in range(1,d+1):
        a,b=sqrt_bounds(i*(i-1))
        lo+=2*i-1-2*b
        hi+=2*i-1-2*a
    tern=[chord(1/lo)[0],chord(1/hi)[1]]
    estimates={}
    def family(name,M,interval):
        lower=cap_floor(d,M)
        assert lower<=interval[0]<=interval[1]
        estimates[name]=dict(size_ceiling=M,any_code_strict_floor=lower,
                             model_lower=interval[0],model_upper=interval[1])
    family('binary',2**d,chord(F(1,d)))
    family('ternary',3**d-1,tern)
    family('midrise4',16**d,chord(F(225,224+d)))
    family('balanced_signs',comb(d,d//2),[F(2),F(2)])
    for name,base in [("integer7",15),("int4_twos_complement",16)]:
        # Use x=(1,delta,...,delta), 14 delta+(d-1)delta^2=1.
        # Upper bound by unbiased unit-grid rounding, using the symmetric part.
        _,u=sqrt_bounds(F(7*7,7*7+d-1))
        family(name,base**d-1,[chord((1+u)/2)[0],chord(F(196,196+d-1))[1]])
    if d in (4,8,24):
        s=shell(d)
        family('minimal_shell',s['M'],chord(s['cosine_sq']))
    return estimates

def decimal(q):
    # Truncate for display only. The JSON always stores the exact fractions.
    return '%d.%08d'%divmod(q.numerator*10**8//q.denominator,10**8)

if __name__=='__main__':
    output={}
    for d in (4,8,16,24,64):
        record=output[d]=dict(cover=covering(d))
        if d!=64:
            p=record['packing']=packing(d)
            b=record['balanced']=balanced(d)
            print(d,'spherical LP <=',p['M_upper'],'floor',p['integer_upper'],
                  'balanced optimum',b['M'])
        if d in (4,8,24):
            record['shell']=shell(d)
        for name,r in record['cover'].items():
            print(d,name,'cap',decimal(r['any_code_strict_floor']),
                  'model_LB',decimal(r['model_lower']))
    Path('certificates/duals.json').write_text(json.dumps(output,indent=2,default=str)+'\n')
