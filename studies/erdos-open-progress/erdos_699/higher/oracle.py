"""Separate integer proof replay for the four indices. Run in isolated Python."""
from bisect import bisect_left
from collections import Counter
import ctypes
from itertools import combinations
from math import factorial, prod
import subprocess

# i: multiplicity, degree, exponent of 4, integer loss in pair bound
TABLE = {4:(6,17,5,2),5:(5,18,6,6),6:(7,30,10,4),8:(8,45,15,5)}
PRIMES = (2,3,5,7)
MAX_BITS = 332193

def require(ok, why):
    if not ok:
        raise ValueError(why)

def low(i, m, degree, exponent, loss):
    small = [p for p in PRIMES if p<i]
    den = (i if i==5 else 1)*factorial(i-1)
    a, b = 2*(i*m-degree), len(small)*m
    require((2*den)**(2*m) < 2**(loss*b)*4**(2*exponent), 'pair loss')
    require(a*7>=b*8 and 16*(7*a-8*b)>=(loss-5)*7*b, 'common exponent')
    survivors = {}
    def row(n):
        large = 1
        for t in range(i):
            x = n-t
            for p in small:
                while x%p==0:
                    x //= p
            large *= x
        large //= 5 if i==5 else 1
        if large**m*4**exponent < n**degree:
            survivors[n] = large

    for n in range(2*i+2, 65536):
        row(n)
    # Enumerate each exact q-power and the minimum lower p-power
    # consistent with its index-specific bound. Band widths vary by height.
    L = 16
    while L < 768:
        U = min(768, L + max(1, L//32))
        lo, hi, bound = 1<<L, 1<<U, 1<<(L*a//b-loss)
        rows = set()
        for p,q in combinations(small,2):
            powers = [p]
            while powers[-1] < hi:
                powers.append(powers[-1]*p)
            Q = q
            while Q<hi:
                idx = bisect_left(powers, (bound-1)//Q+1)
                Q0 = Q
                Q *= q
                if idx>=len(powers) or powers[idx]>=hi:
                    continue
                P = powers[idx]
                step = P*Q0
                v = pow(Q0,-1,P)
                for delta in range(1-i,i):
                    base = Q0*((delta*v)%P)
                    # n ≡ base + s, s = n mod Q0, r=s+delta mod P
                    first = lo-(i-1)+(base-lo+i-1)%step
                    for n0 in range(first,hi,step):
                        x = max(n0,n0-delta,lo)
                        y = min(n0+i,n0+i-delta,hi)
                        rows.update(range(x,y))
        for n in rows:
            row(n)
        L = U
    return survivors

def factor_data(values):
    # GNU factor supplies proposals. The checks below prove primality from
    # first principles and verify the product of each list.
    fs = {}
    todo = set(values)
    while todo:
        elems = sorted(todo)
        lines = subprocess.run(['factor'], input=''.join(str(x)+'\n' for x in elems),
                               check=True,text=True,capture_output=True).stdout.splitlines()
        require(len(lines)==len(elems),'factor count')
        todo = set()
        for n,line in zip(elems,lines):
            items = list(map(int,line.split(':')[1].split()))
            require(all(2<=p<=n for p in items) and prod(items)==n,'factor product')
            fs[n] = items
            todo.update(p-1 for p in items if p>2)
        todo.difference_update(fs)
    proven = {2}
    for p in sorted({p for xs in fs.values() for p in xs} - proven):
        pp = set(fs[p-1])
        require(pp<=proven,'primality chain')
        # An element with order p-1 forces primality.
        ok = any(pow(a,p-1,p)==1 and all(pow(a,(p-1)//q,p)!=1 for q in pp)
                 for a in range(2,min(10000,p)))
        require(ok,'primitive root not found')
        proven.add(p)
    return fs

def valuation(n,j,p):
    result = 0
    d = p
    while d<=n:
        result += n//d - j//d - (n-j)//d
        d *= p
    return result

def verify_columns(i, survivors):
    ff = factor_data(n-t for n in survivors for t in range(i))
    tests = 0
    for n,v in sorted(survivors.items()):
        active = {}
        for t in reversed(range(i)):
            for p,e in Counter(ff[n-t]).items():
                if p>=i and valuation(n,i,p)>0:
                    active[p] = (p**e,t)
        require(prod(p**valuation(n,i,p) for p in active)==v,'valuation mismatch')
        periods = [(1,i+1)]
        # Keep the progressions as (step, least term >= i+1).
        for p in active:
            d,t = active[p]
            out = []
            for step,start in periods:
                if start+step>n//2:
                    out.append((step,start))
                    continue
                inv = pow(step,-1,d)
                for goal in range(t+1):
                    nxt = start + step*((goal-start)*inv%d)
                    if nxt<=n//2:
                        out.append((step*d,nxt))
            periods = out
            if not out:
                break
        for step,start in periods:
            for j in range(start,n//2+1,step):
                tests += 1
                require(any(valuation(n,j,p)>0 for p in active),f'candidate {(n,i,j)}')
    print(f'i={i} passed_poly={len(survivors)} largest={max(survivors)} Legendre_tests={tests} bad=0', flush=True)

# Use GMP for extended Euclid on very large integers, via its public C ABI.
class MP(ctypes.Structure):
    _fields_ = [('alloc',ctypes.c_int),('size',ctypes.c_int),('ptr',ctypes.c_void_p)]
lib = ctypes.CDLL('libgmp.so')
for name,args,ret in [
        ('init',[ctypes.POINTER(MP)],None),
        ('clear',[ctypes.POINTER(MP)],None),
        ('set_str',[ctypes.POINTER(MP),ctypes.c_char_p,ctypes.c_int],ctypes.c_int),
        ('get_str',[ctypes.c_char_p,ctypes.c_int,ctypes.POINTER(MP)],ctypes.c_char_p),
        ('gcdext',[ctypes.POINTER(MP)]*5,None)]:
    fn = getattr(lib,'__gmpz_'+name)
    fn.argtypes = args
    fn.restype = ret

def bezout(a,b):
    A,B,G,X = (MP() for _ in range(4))
    for z in (A,B,G,X):
        lib.__gmpz_init(z)
    try:
        for z,num in ((A,a),(B,b)):
            code = lib.__gmpz_set_str(z,format(num,'x').encode(),16)
            require(code==0,'GMP conversion')
        lib.__gmpz_gcdext(G,X,None,A,B)
        # GMP bounds this coefficient by the second input. Reserve additional
        # digits for signs and terminal NUL.
        buf = ctypes.create_string_buffer((a.bit_length()+b.bit_length())//4+16)
        require(lib.__gmpz_get_str(buf,16,G)==b'1','gcd')
        return int(lib.__gmpz_get_str(buf,16,X),16)
    finally:
        for z in (A,B,G,X):
            lib.__gmpz_clear(z)

def high():
    lengths = {p:(p**MAX_BITS).bit_length() for p in PRIMES}
    def weak(p,x):
        num = p**(x*MAX_BITS//lengths[p])
        require(1<<(x-4)<=num<=1<<x,'weak power bound')
        return num
    L, boxes, bands = 768,0,0
    while L<MAX_BITS:
        step = L//20
        U = min(MAX_BITS,L+step)
        K = L*8//7-5
        for x in range((K-U)//step*step, U, step):
            y = K-x-step
            require(min(x,y)>=4 and x+y>=U+9,'band width')
            A = {p:weak(p,y) for p in PRIMES[:-1]}
            B = {p:weak(p,x) for p in PRIMES[1:]}
            threshold = 1<<(U-y+4)
            for p,q in combinations(PRIMES,2):
                boxes += 1
                coef = bezout(A[p],B[q])
                for d in range(1,8):
                    h = (coef*d)%B[q]
                    require(min(h,B[q]-h)>=threshold,f'unresolved small difference {L=} {p=} {q=} {x=} {y=} {U=} {d=}')
        L = U
        bands += 1
    print(f'range=[2^768,2^{L}) bands={bands} boxes={boxes} small_differences=0')

if __name__=='__main__':
    for index,params in TABLE.items():
        verify_columns(index,low(index,*params))
    high()
    print('PASS')
