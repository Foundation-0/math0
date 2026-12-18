"""Oracle A. Direct products and bounded sums. No upstream imports."""
from math import prod, comb, isqrt
from functools import cache
from fractions import Fraction as Rat
from hashlib import sha256

def need(p, *context):
    if not p:
        raise ArithmeticError(context)

def tri(d):
    return d*(d+1)//2

def pairs(d):
    return d*(d-1)//2

@cache
def gen(d):
    return prod(2**d - 2**h for h in range(d))

@cache
def planes(n, t, q=2):
    if t < 0 or t > n:
        return 0
    t = min(t, n-t)
    return prod(q**i-1 for i in range(n-t+1,n+1)) // prod(q**i-1 for i in range(1,t+1))

@cache
def ranks(n):
    return [0]+[-(-planes(tri(d),n-d)//gen(d)) for d in range(1,n+1)]

@cache
def period(p):
    return next(h for h in range(1,p) if 2**h%p==1)

@cache
def top(t,n):
    return min(t*pairs(n),int(t>0)*n+int(t>1)*pairs(n))

@cache
def blocks(q,h,r):
    return sum(comb(q*h//r,i) for i in range(1+h//r))

def charge(q,j,e,d):
    w = e-d
    def term(t,r,simple=False,prime=False):
        z = 0
        for h in range(0 if simple else r,d+1,r if prime else 1):
            if simple and 0<h<r:
                continue
            u = d-h
            cost = d*w if simple else t*w*max(u,h//r)
            z += blocks(q,h,r) << (cost+top(t,u)+top(t,h))
        return z << (e*tri(t))
    if q not in (9,15):
        return term(1,6 if q==7 else period(q),prime=True)
    table = [[0,0],[1,1,1],[1,2],[1,2,2],[2]] if q==9 else [[0],[1,1,1],[1,1,2],[2]]
    total = sum(term(t,2) for t in table[j])
    if q==15 and j>=2:
        total += term(2,4,True)
    if j==0:
        total += 2**d+16**d if q==9 else 8**d
    return total

@cache
def tower(a,d):
    if d in (1,a):
        return 1
    w=a-d
    depth=tri(d)+min(d*(w-1),pairs(w-1))
    root=2*d*sum(planes(tri(d)-1,t-1) << ((w-t)*(tri(d)+min(pairs(t),2*min(d,t)*t//3))+min(d,t)*pairs(w-t)) for t in range(1,min(w,tri(d))+1))
    return min((2**depth-1)*tower(a-1,d),root)

def plain(p,a):
    if a>=64:
        return 0
    total=0
    c=p.bit_length()
    for d in range(1,a+1):
        w=a-d
        v=d//period(p)
        F=v
        while v:
            v//=p
            F+=v
        W=min(2**a,((p-1)&(1-p))**d)+p**F-1
        if planes(tri(d)-w,c)<256*W*gen(d)*planes(w+c,c):
            total+=W*tower(a,d)
    return total

def depth_cost(q,j,a,res=8):
    e=a-j
    v=q.bit_length()+j
    z=0
    for d in range(1,e+1):
        cost=charge(q,j,e,d)
        if not cost:
            continue
        w=e-d
        lower=0 if w==0 else 1
        for t in range(lower,min(w,tri(d))+1):
            if planes(tri(d)-t,v)>=gen(d)*planes(w+v,v)*(cost<<res):
                continue
            s=min(d,t)
            L=w-t
            cap=planes(tri(d),t) << (L*(tri(d)+min(pairs(t),2*s*t//3))+s*pairs(L))
            z+=cost*cap
    return z

def shorter(q,a):
    cap=sum(ranks(a+q.bit_length()))
    js = range(5) if q==9 else range(4) if q==15 else range(1,((q-1)&(1-q)).bit_length())
    rest = sum(depth_cost(q,j,a) for j in js)
    act = 0 if q in (9,15) else plain(q,a)
    return (len(js)+int(q not in (9,15)))*cap+256*(rest+act),256*cap
def F(d,w,t):
    r=(1+isqrt(8*t+9))//2
    L=w-t
    b=max(0,pairs(d-2*r+2)-t-2) if 2*r-2<=d else 0
    h=min(d,t)
    def z(i):
        return (L*min(12*pairs(t),2*i*t)+3*i*pairs(L)-3*b*max(0,i-4*r))//12
    return w*tri(d)-t*t+2+max(z(i) for i in [4*h,4*min(h,r),min(4*h,3*t-3)])

@cache
def EP(n):
    return max((n-i)*(tri(i)-n+i)-i*i+1 for i in range(1,n+1) if n-i<=tri(i))

@cache
def marked(e,d):
    w=e-d
    raw=sum(tri(d)+min(i*d,pairs(i)) for i in range(w))
    if w==0:
        return 0
    f=max(F(d,w,t) for t in range(1,min(w,tri(d))+1))
    return min(raw,f+(w*min(w,d)-1).bit_length())

def middle(q,a):
    lower=EP(a+q.bit_length())
    ret=-10**8
    js=range(5) if q==9 else range(4) if q==15 else range(1,((q-1)&(1-q)).bit_length())
    for j in js:
        v=q.bit_length()+j
        e=a-j
        for d in range(1,e+1):
            C=charge(q,j,e,d)
            if C==0:
                continue
            cost=(C-1).bit_length()
            w=e-d
            if v*(tri(d)-2*w-v)-d*d-2>=cost+8:
                continue
            delta=cost+marked(e,d)+e.bit_length()+8-lower
            ret=max(ret,delta)
    return ret

def big3(e,d):
    w=e-d
    raw=(e*e+3)//4+e+(11*d+4)//5
    mark=e+(d-1)*w+2*d.bit_length()
    L=(2*d).bit_length()
    m=EP(e+3)-3*e.bit_length()-6
    if not w:return raw-m
    worst=-10**8
    for t in range(1,min(w,tri(d))+1):
        T=3*(tri(d)-w-t)-11-d*d
        i=min(d*d,raw+6-T)
        if i<0 or T>=mark+6:continue
        s=min(d,t)
        l=w-t
        ab=raw+min(t*(tri(d)-t),t*L+(t-1)*i)+2+l*(tri(d)+min(pairs(t),2*s*t//3))+s*pairs(l)-m
        if ab>0:
            ab=min(ab,mark+F(d,w,t)-max(0,2*d-3-t)*l-m)
        worst=max(worst,ab)
    return worst

def corridor(e,v,mode):
    worst=-10**7
    for d in range(1,e+1):
        w=e-d
        bill=(d*w+e if mode==1 else 2*d*w+pairs(d)+3*e)+4*d+e.bit_length()+2
        if v*(tri(d)-2*w-v)-d*d-2>=bill+8:
            continue
        worst=max(worst,bill+marked(e,d)+e.bit_length()+8-EP(e+v))
    return worst

def tail():
    def margins(e):
        return (9*e*e-40*e-800,375*e*e-23760*e-77600,
                49*e*e-1680*e-5400,12*e*e-565*e-2800,6*e*e-835*e-4800,
                e*e-45*(4*e+12),e*e-36*5*e)
    for col in zip(*(margins(e) for e in (256,257,258))):
        x,y,z=col
        need(0<x<y and y-x<z-y,col)
    for p in (3,5,7,11,13):
        f=period(p)
        need((2**f-1)%(p*p)>0 and p**(5*p)<2**(6*f*(p-1)),p)

if __name__=='__main__':
    tail()
    for q in (5,7,9,11,13,15):
        for a in range(13-q.bit_length(),36):
            x,y=shorter(q,a)
            need(25*x<=y,q,a)
            print(q,a,-(-10**9*x//y),sha256((hex(x)+hex(y)).encode()).hexdigest())
        if q not in (9,15):
            for a in range(36,64):
                need((plain(q,a)<<8)<=1<<EP(a+q.bit_length()),q,a)
        row=[middle(q,a) for a in range(36,140)]
        need(max(row)<=0,q,max(row))
        print('middle',q,len(row),max(row),36+row.index(max(row)),flush=True)
    for v,t in ((4,1),(6,2)):
        row=[corridor(e,v,t) for e in range(136,260)]
        need(max(row)<=0,v,max(row))
        print('coarse',v,len(row),max(row),136+row.index(max(row)),flush=True)
    for e in range(63,259):
        need(max(big3(e,d) for d in range(2,e+1))<=0,e)
    print('S3',63,258,6)
