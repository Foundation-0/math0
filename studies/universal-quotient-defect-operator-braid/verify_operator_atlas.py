"""Finite witnesses for the relational operator atlas. No input files required."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def rank(rows, p):
    piv = {}
    for values in rows:
        v = [x % p for x in values]
        for i in range(len(v)):
            d = v[i]
            if not d:
                continue
            if i not in piv:
                piv[i] = [x * pow(d, -1, p) % p for x in v]
                break
            v = [(x - d * y) % p for x, y in zip(v, piv[i])]
    return len(piv)


def components(b):
    left = b
    for p in range(2, b + 1):
        q = 1
        while left % p == 0:
            left //= p
            q *= p
        if q > 1:
            yield p, q


def crt(items):
    modulus = prod(q for q, _ in items)
    return sum(x * (modulus // q) * pow(modulus // q, -1, q)
               for q, x in items) % modulus


def local(q):
    w = list(range(q))
    if q > 2:
        w[0 if q % 2 else q // 2] = 1
    s = [0]
    for x in w:
        s.append((s[-1] + 1 - q * x) % (q*q))
    check(s.pop() == 0, 'closing increment')
    return s


def carry(s, x, y):
    b = len(s)
    z = s[x] + s[y] - s[(x+y) % b]
    check(z % b == 0, 'invalid section')
    return z // b % b


def delay(s):
    b = len(s)
    histories = [() for _ in range(b*b)]
    for k in range(1, b+1):
        histories = [old + (((z+k-1-s[(z+k-1) % b]) // b) % b,)
                     for z, old in enumerate(histories)]
        if len(set(histories)) == b*b:
            return k
    raise ValueError('delay exceeds base')


def sections():
    for b in range(2, 37):
        factors = list(components(b))
        loc = {q: local(q) for p, q in factors}
        r = max(loc)-1
        s = [crt([(q*q, v[x % q]) for q, v in loc.items()]) for x in range(b)]
        check(s[0] == 0 and all(z % b == x for x, z in enumerate(s)), 'normalization')
        left = [[crt([(q, int(j < q and x % q == j)) for q in loc])
                 for j in range(1, r+1)] for x in range(b)]
        right = [[crt([(q, pow(b//q, -1, q)*carry(v, j, y % q) if j < q else 0)
                       for q, v in loc.items()]) for j in range(1, r+1)] for y in range(b)]
        for x, y in product(range(b), repeat=2):
            check(sum(u*v for u, v in zip(left[x], right[y])) % b == carry(s,x,y),
                  'CRT decomposition')
        for p, q in factors:
            m = b//q
            check(rank([[carry(s,m*x,m*y) for x in range(q)] for y in range(q)],p)
                  == q-1, 'restricted rank')
            check(rank([[(x+y)//b for x in range(b)] for y in range(b)],p)
                  == b-1, 'ordinary rank')
            for x,y in product(range(q), repeat=2):
                check((sum(comb(x,i)*comb(y,q-i) for i in range(1,q))-(x+y)//q)%p == 0,
                      'binomial carry')
        check(delay(range(b)) == b and delay(s) == min(b,3), 'sharp delays')
        if b == 12:
            print('base 12 section',s,'length',r,'delay',delay(s))
    for b in (2,3,4,5):
        p = next(components(b))[0]
        for h in product(range(b), repeat=b-1):
            s = [0]+[x+b*t for x,t in enumerate(h,1)]
            check(rank([[carry(s,x,y) for y in range(b)] for x in range(b)],p)
                  == b-1 and min(b,3) <= delay(s) <= b, 'all small sections')
    print('sections 2..36, exhaustive 2..5 OK')


def clocks():
    for a,n in product(range(1,6),range(1,11)):
        u,v = 0,1
        for _ in range(n):
            u,v = v,a*v+u
        r,t,w = v-1,u,v-a*u-1
        g = gcd(t,w)
        h = abs(r*w-t*t)//g
        check(h % g == 0, 'Smith factors')
        for m in range(2,13):
            s,z = gcd(m,g),gcd(m,h)
            classes = defaultdict(list)
            for x,y in product(range(m), repeat=2):
                state = (x,y)
                for _ in range(n):
                    state = ((a*state[0]+state[1])%m,state[0])
                key = ((state[1]-y)%m,(state[0]-x)%m)
                check(key == ((t*x+w*y)%m,(r*x+t*y)%m), 'delay map')
                classes[key].append((x,y))
            counts = Counter()
            total = F(0)
            for (i,j),cell in classes.items():
                counts[i] += len(cell)
                check(len(cell) == s*z, 'fixed subgroup')
                for col in zip(*cell):
                    total += sum(x*x for x in col)-F(sum(col)**2,len(cell))
            collision = 1-sum(F(len(c)**2,m*m*counts[i]) for (i,j),c in classes.items())
            risk = total/(m*m)
            check((len(counts),len(classes),collision,risk) ==
                  (m//s,m*m//(s*z),1-F(z,m),F(m*m*(z*z-1),6*z*z)), 'risk')
            if m == 4 and (a,n) in ((1,3),(4,1)):
                check((r+w+2,(r+1)*(w+1)-t*t) == (4,-1), 'power traces')
                print('clock',a,n,'Smith',g,h,'collision',collision,'risk',risk)
    lam = F(3722,2705)
    counts = []
    for k in range(1,6):
        fixed = set()
        for word in product((0,1), repeat=k):
            x = sum(d*lam**(k-i-1) for i,d in enumerate(word))/(lam**k-1)
            y = x
            if not 0 < x < 1:
                continue
            for digit in word:
                y *= lam
                if y//1 != digit:
                    break
                y -= digit
            else:
                if x == y:
                    fixed.add(x)
        counts.append(len(fixed))
    check(counts == [0,0,0,0,5], 'positive periodic points')
    f = [0,0,0,0,1]
    for k in range(1,6):
        f = [(v-u)%5 for u,v in zip(f,f[1:]+f[:1])]
        check(any(f) == (k<5), 'cyclic difference')
    print('550 return observers and period-five difference OK')


def det(matrix):
    if not matrix:
        return 1
    a = [list(row) for row in matrix]
    prev,sgn = 1,1
    for k in range(len(a)-1):
        i = next((i for i in range(k,len(a)) if a[i][k]),None)
        if i is None:
            return 0
        if i != k:
            sgn = -sgn
            a[i],a[k] = a[k],a[i]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                val = a[k][k]*a[i][j]-a[k][j]*a[i][k]
                check(val % prev == 0, 'exact determinant')
                a[i][j] = val//prev
        prev = a[k][k]
    return sgn*a[-1][-1]


def erasures():
    pairs = list(map(set,combinations(range(5),2)))
    h = [[3 if i == j else (1 if i & j else -1) for j in pairs] for i in pairs]
    check(all(sum(h[i][k]*h[k][j] for k in range(10)) == 6*h[i][j]
              for i,j in product(range(10),repeat=2)), 'tight Gram')
    minors = {I:det([[h[i][j] for i in I] for j in I]) for d in (4,5)
              for I in combinations(range(10),d)}
    def e(s,d):
        return sum(minors[I] for I in combinations(s,d))
    for S in combinations(range(10),8):
        check(e(S,5)>0 and F(3*e(S,4),e(S,5)) == F(15,4), 'ETF erasure bound')
    check(F(6*6*31,36*29) == F(31,29) == F(4,6)+F(10,25-F(1,7)), 'SIC value')
    copies = list(range(6))*6
    losses = []
    for i,j in combinations(range(36),2):
        losses.append(sum(F(1,6-int(copies[i]==k)-int(copies[j]==k)) for k in range(6)))
    check(max(losses) == F(13,12) > F(31,29), 'repeated basis')
    check(any(len(set((0,0,1,1)[i] for i in I))<2 for I in combinations(range(4),2)),
          'singular control')
    # An anisotropic frame checks the determinant weights away from equality.
    rows = [(5,0),(5,0),(0,5),(0,5),(3,4)]
    def gram(indices):
        return [[sum(rows[k][i]*rows[k][j] for k in indices) for j in range(2)]
                for i in range(2)]
    full = gram(range(5))
    survivors = [gram(S) for S in combinations(range(5),3)]
    def loss(g):
        return F(25*(g[0][0]+g[1][1]),det(g))
    check(all(det(g)>0 for g in survivors), 'nonsingular frame')
    avg = sum(det(g)*loss(g) for g in survivors)/sum(map(det,survivors))
    check(max(map(loss,survivors)) > avg == 2*loss(full) > F(8,5), 'weighted identity')
    print('two erasures 45 exact equalities and 630 controls OK')


def boundaries():
    for p in (2,3,5,7):
        sec = [pow(x,p,p*p) for x in range(p)]
        for x,y,z in product(range(p),repeat=3):
            if (x+z-2*y)%p == 0:
                check((sec[x]+sec[z]-2*sec[y])//p % p ==
                      (carry(sec,x,z)-carry(sec,y,y))%p,'midpoint lift')
            check((carry(sec,x,y)+carry(sec,(x+y)%p,z)-carry(sec,y,z)
                   -carry(sec,x,(y+z)%p))%p == 0,'section identity')
        for x in range(p*p):
            check(p*(pow(x,p,p*p)-x)%(p*p)==0, 'null function')
        for i in range(p*p):
            f = prod(range(1,i+1))
            check(f % p**(i//p) == 0 and f % p**(1+i//p) != 0, 'factorial flag')
        for vals in product(range(p),repeat=p-1):
            f = (0,)+vals
            mid = all((f[x]+f[(2*y-x)%p]-2*f[y])%p==0 for x,y in product(range(p),repeat=2))
            check(mid == all(f[i] == i*f[1]%p for i in range(p)), 'fibre midpoint')
    def feasible(legs):
        states = {(0,0)}
        for leg in legs:
            states = {(x+a,y+b) for x,y in states for a,b in permutations(leg)
                      if x+a>=0 and y+b>=0}
        return (0,0) in states
    check(feasible([(0,1),(-1,1),(-1,1),(-1,0)])
          and not feasible([(0,1),(-2,2),(-1,1),(-1,0)]),'leg order')
    for b in range(2,37):
        h = (b+1)//2
        check((b-h)+(b+h)==2*b and (b-h)%b+(b+h)%b==b,'radix boundary')
        check(all((x+z-2*y)%b or x+z==2*y for x,y,z in product(range(h),repeat=3)),
              'restricted digits')
    print('section, factorial, midpoint, leg and digit controls OK')


def extra_maps():
    def pos(x,y):
        return sorted(b-a for a,b in zip(x,y))
    a,b,c = (1,0),(1,1),(0,1)
    check(pos(b,a)==pos(b,c) and pos(a,a)!=pos(a,c), 'composition obstruction')
    for b in range(2,19):
        parts = list(components(b))
        if all(p==q for p,q in parts):
            lifts = [crt([(p*p,pow(x,p,p*p)) for p,q in parts]) for x in range(b)]
            check(all(lifts[x]*lifts[y]%(b*b)==lifts[x*y%b]
                      for x,y in product(range(b),repeat=2)), 'multiplicative lift')
        else:
            for p,q in parts:
                if q==p:
                    continue
                e,f = 0,q
                while f>1:
                    e,f = e+1,f//p
                check(all(pow(p+k*q,e,q*q) for k in range(q)), 'nilpotent obstruction')
    # Scalar tensor tangent and the return map over a square-zero ideal.
    for p in (2,3,5):
        check((p-1+1-p) % (p*p) == 0 and p//p == 1, 'scalar correction')
        for u,v,w in product(range(p),repeat=3):
            f = u*v*w
            possible = {((u+p*i)*(v+p*j)*(w+p*k)-f)//p % p
                        for i,j,k in product(range(p),repeat=3)}
            tangent = {(i*v*w+j*u*w+k*u*v)%p for i,j,k in product(range(p),repeat=3)}
            check(possible == tangent, 'tensor derivative')
        for a in range(p):
            for c in range(p):
                f = lambda z: z*z+c
                if (f(a)-a)%p:
                    continue
                lifts = {d for d in range(p) if (f(a+p*d)-a-p*d)%(p*p)==0}
                check(lifts == {d for d in range(p) if ((f(a)-a)//p+(2*a-1)*d)%p==0},
                      'fixed point lifts')
    for a,p,n in ((1,2,3),(4,2,2),(1,5,20)):
        def iterate(x,y):
            for _ in range(n):
                x,y = a*x+y,x
            return x,y
        columns = []
        for x,y in ((1,0),(0,1)):
            u,v = iterate(x,y)
            check((u-x)%p == (v-y)%p == 0, 'identity reduction')
            columns.append(((u-x)//p,(v-y)//p))
        fixed = 0
        for x,y in product(range(p*p),repeat=2):
            u,v = iterate(x,y)
            fixed += int((u-x)%(p*p)==(v-y)%(p*p)==0)
        check(fixed == p**(4-rank(columns,p)), 'first return rank')
    for p in (2,3,5):
        for d in range(p):
            sizes = Counter(d*x%p for x in range(p))
            check(set(sizes.values()) == {p if not d else 1}, 'slope kernels')
    for p in (2,3):
        for v in (1,p,p*p):
            layers = [{x%p for x in range(p*p) if (v*x)%(p**j)==0} for j in range(3)]
            check(sum(len(layer)==p for layer in layers)-1 ==
                  {1:0,p:1,p*p:2}[v], 'inverse image flag')
    # Conditional means in the algebra of diagonal matrices.
    for labels in ((0,0,1,2),(0,1,2,3),(0,0,0,0)):
        f = (1,3,-2,4)
        for i in set(labels):
            cell = [x for x,y in enumerate(labels) if y==i]
            mu = F(sum(f[x] for x in cell),len(cell))
            check(sum(f[x]-mu for x in cell)==0, 'trace orthogonality')
    # In a SIC the operator Gram is (6 I + J)/7 with inverse (7 I - J/6)/6.
    for i in range(36):
        check(sum(F(6*int(k==0)+1,7)*F(42*int(k==i)-1,36) for k in range(36))
              == int(i==0),'SIC trace dual')
    # Fibre midpoints in two variables over F_2.
    f = {v: v[0]*v[1] for v in product(range(2),repeat=2)}
    check(f[1,1] != f[1,0]+f[0,1] and
          all((f[x]+f[x]-2*f[y])%2==0 for x,y in product(f,repeat=2)), 'binary control')
    for b in range(2,13):
        for c,n in product(range(2*b+1),repeat=2):
            ok = any((v+c)//b==n for v in range(2*b*b+b))
            check(ok == (n>=c//b), 'one leg')
    check(divmod(2**4,12)==(1,4) and sum(comb(4,i) for i in range(5))==16
          and max(comb(4,i) for i in range(5))==6, 'raw versus final')
    print('tangents, return ranks, trace duality and carry paths OK')


if __name__ == '__main__':
    sections()
    clocks()
    erasures()
    boundaries()
    extra_maps()
    print('PASS')
