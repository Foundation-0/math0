"""Independent single-cover check. For x = u + B*t, crosses out all t in a bit mask."""
import math
import sys

def verify(filename):
    seen=set()
    L=1
    B=453600
    native=bytearray(B)
    outer=[]
    with open(filename,encoding='ascii') as inp:
        for line in inp:
            m,r=[int(v) for v in line.split()]
            if m<=2 or not 0<=r<m or m in seen:
                raise ValueError('domain or repetition')
            seen.add(m)
            n=2*m+1
            if any(n%j==0 for j in range(2,1+math.isqrt(n))):
                raise ValueError('not a prime')
            L=L*m//math.gcd(m,L)
            g=math.gcd(m,B)
            if g==m:
                native[r::m]=bytes([1])*(B//m)
            else:
                outer.append((m//g,r,g,pow(B//g,-1,m//g)))
    if not seen:
        raise ValueError('empty')
    H=L//math.gcd(B,L)
    target=(1<<H)-1
    masks={d:target//((1<<d)-1) for d,r,g,f in outer}
    n=sum(native)*H
    for u,flag in enumerate(native):
        if flag:
            continue
        hit=0
        for d,r,g,f in outer:
            a=r-u
            if a%g==0:
                hit|=masks[d]<<((a//g)*f%d)
        if hit!=target:
            k=((target^hit)&-(target^hit)).bit_length()-1
            raise ValueError(f'hole {u+k*B}')
        n+=hit.bit_count()
    if n!=H*B:
        raise ValueError('inexact sum')
    print('passed',len(seen),'period',L,'checked',n,'using',B,'fibres of length',H)
if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'rows.txt')
