"""Independent witness masks by factorial valuations."""
import hashlib

def factorial_order(n,p):
    x=0
    while n:
        n//=p
        x+=n
    return x

def test():
    primes=set(range(2,201))
    for t in range(2,15):
        primes.difference_update(range(t*t,201,t))
    sha=hashlib.sha256()
    total=0
    boundary=[]
    for n in range(4,201):
        masks=[]
        for k in range(n//2+1):
            x=0
            for p in primes:
                if factorial_order(n,p)>factorial_order(n-k,p)+factorial_order(k,p):
                    x|=2**p
            masks.append(x)
        for j in range(2,1+n//2):
            for i in range(1,j):
                v=masks[i]&masks[j]
                v=(v>>i)<<i
                if v==0:
                    raise ValueError((n,i,j))
                if v.bit_length()==i+1:
                    boundary.append((n,i,j))
                sha.update(v.to_bytes(26,'little'))
                total+=1
    print(total,sha.hexdigest(),boundary)
if __name__=='__main__':
    test()
