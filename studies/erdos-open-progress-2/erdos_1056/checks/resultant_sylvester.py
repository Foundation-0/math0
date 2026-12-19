"""Sylvester determinant, direct products and Schur certificates."""
from hashlib import sha256
from itertools import combinations
from math import prod

def must(condition):
    if not condition:
        raise ValueError("inconsistent certificate")

def descending(offsets):
    a = [1]
    for shift in offsets:
        a = [x + shift*y for x,y in zip(a+[0], [0]+a)]
    a[-1] -= 1
    return a

def value(a, x):
    r = 0
    for v in a:
        r = x*r + v
    return r

def schur_test(offsets, a):
    # f(-i)=-1 at deg f distinct integers is the entire Schur certificate.
    must(bool(offsets) and len(set(offsets)) == len(offsets) == len(a)-1)
    must(a[0] == 1 and all(value(a,-i) == -1 for i in offsets))

def resultant(a, b):
    m,n = len(a)-1,len(b)-1
    t = [[0]*i + a + [0]*(n-i-1) for i in range(n)]
    t.extend([0]*i + b + [0]*(m-i-1) for i in range(m))
    sign = old = 1
    for j in range(len(t)-1):
        if not t[j][j]:
            r = next((i for i in range(j+1,len(t)) if t[i][j]), None)
            if r is None:
                return 0
            sign = -sign
            t[r],t[j] = t[j],t[r]
        pivot = t[j][j]
        for i in range(j+1,len(t)):
            for k in range(j+1,len(t)):
                q,r = divmod(t[i][k]*pivot - t[i][j]*t[j][k], old)
                must(r == 0)
                t[i][k] = q
        old = pivot
    return sign*t[-1][-1]

def check_record(s, t, a, b, result, p, roots):
    must(s != t)
    schur_test(s, a)
    schur_test(t, b)
    must(result == resultant(a,b) and result != 0)
    must(p >= 2 and all(p % d for d in range(2,p)))
    must(roots == tuple(x for x in range(p) if value(a,x)%p == value(b,x)%p == 0))
    must(result % (p**len(roots)) == 0)

def mutations():
    bad = []
    for i in range(4):
        s,t = (i,i+2),(i+1,i+2)
        a,b = descending(s),descending(t)
        r = resultant(a,b)
        p = (3,5,7,11)[i]
        roots = tuple(x for x in range(p) if value(a,x)%p == value(b,x)%p == 0)
        good = [s,t,a,b,r,p,roots]
        check_record(*good)
        for pos, wrong in [(0,s+(i,)), (1,()), (2,[2]+a[1:]), (3,b[:-1]+[b[-1]-1]),
                           (4,-r), (4,0), (5,p*p), (6,roots+(p,))]:
            z = good.copy()
            z[pos] = wrong
            bad.append(z)
    for row in bad:
        try:
            check_record(*row)
        except ValueError:
            continue
        raise RuntimeError("accepted false claim")
    return len(bad)

def triple_test():
    # Scan the positive factorial table, letting each triple consume one p.
    from math import factorial, gcd
    ps = [p for p in range(3,98) if all(p%i for i in range(2,p))]
    budget = {}
    for span in range(2,13):
        for left in range(1,span):
            r = resultant(descending(range(1,left+1)),descending(range(left+1,span+1)))
            must(r != 0)
            budget[left,span-left] = abs(r)
    must(budget[3,5]%17==0)
    must(not any(value(descending(range(1,4)),x)%17==value(descending(range(4,9)),x)%17==0 for x in range(17)))
    used = eq = 0
    for p in ps:
        piles = {}
        for n in range(1,p):
            piles.setdefault(factorial(n)%p,[]).append(n)
        for group in piles.values():
            for x,y,z in combinations(group,3):
                if z-x<=12:
                    index = y-x,z-y
                    budget[index],residual = divmod(budget[index],p)
                    must(residual==0)
                    used += 1
            h=p//2
            e=[i-h for i in group if i>h]
            if len(e)<2:
                continue
            D=e[-1]
            t=((factorial(h+D)*pow(factorial(h),-1,p)-1)*pow(factorial(2*D),-1,p))%p
            B=lambda i: prod(range(1,2*i,2))
            must(0<=t<B(D))
            G=gcd(*(B(i)-(1<<i)*(1+t*factorial(2*D)) for i in e))
            must(G%p==0 and gcd(G,factorial(2*D))==1)
            eq+=1
    print(f'triples={used} gcd_fibres={eq}')

def main():
    triple_test()
    primes = [n for n in range(2,98) if all(n%d for d in range(2,n))]
    records = []
    for mask in range(1,64):
        s = tuple(i for i in range(6) if mask & (1<<i))
        a = descending(s)
        schur_test(s,a)
        root_table = {p:{x for x in range(p) if prod(x+i for i in s)%p == 1} for p in primes}
        records.append((s,a,root_table))
    count = nonempty = root_count = 0
    digest = sha256()
    for (s,a,sa),(t,b,tb) in combinations(records,2):
        r = resultant(a,b)
        D = max(s+t)-min(s+t)
        must(0 < abs(r) <= ((D+1)**len(t)+1)**len(s))
        count += 1
        digest.update((str(r)+'\n').encode('ascii'))
        for p in primes:
            h = len(sa[p] & tb[p])
            must(r % p**h == 0)
            nonempty += int(h > 0)
            root_count += h
    k = mutations()
    must(k == 32)
    print(f'pairs={count}\nprime_pairs={nonempty}\nroot_total={root_count}')
    print('sha256='+digest.hexdigest())
    print(f'negative_controls={k}/{k}')

if __name__ == '__main__':
    main()
