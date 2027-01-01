#!/usr/bin/env python3
"""Independent exact certificates for the rank-two integral, Hall and ladder study. Standard library only. No project inputs."""
import ast
import math
import sys
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path


class Rejection(ValueError):
    pass


def check(ok, tag):
    if not ok:
        raise Rejection(tag)


def reject(tag, f):
    try:
        f()
    except Rejection as exc:
        check(str(exc) == tag, "wrong rejection: " + str(exc))
    else:
        raise RuntimeError("mutation survived: " + tag)


# Exact sparse multivariate polynomials. Monomials are sorted tuples of variable IDs.
class Poly:
    def __init__(self, terms):
        self.v = {m: a for m, a in terms.items() if a}

    @staticmethod
    def lift(a):
        return a if isinstance(a, Poly) else Poly({(): a})

    def __add__(self, y):
        r = self.v.copy()
        for m, a in self.lift(y).v.items():
            r[m] = r.get(m, 0) + a
        return Poly(r)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -a for m, a in self.v.items()})

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        r = {}
        for m, a in self.v.items():
            for n, b in self.lift(y).v.items():
                k = tuple(sorted(m+n))
                r[k] = r.get(k, 0) + a*b
        return Poly(r)

    __rmul__ = __mul__

    def __eq__(self, y):
        return self.v == self.lift(y).v


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def trans(A):
    return tuple(zip(*A, strict=True))


def mv(A, v):
    return tuple(sum(a*b for a, b in zip(row, v, strict=True)) for row in A)


def mul(A, B):
    return trans(tuple(mv(A, v) for v in trans(B)))


def blockvec(A):
    return tuple(x for row in A for x in row)


def mat(v, n=2):
    return tuple(v[j:j+n] for j in range(0, len(v), n))


def trace(A):
    return sum(r[i] for i, r in enumerate(A))


def sc(a, v):
    return tuple(a*x for x in v)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def red(x, m):
    return tuple(a % m for a in x)


def matrix(f, n):
    return trans(tuple(f(e) for e in eye(n)))


def det(A):
    # Laplace expansion, skipping exact structural zeroes
    if not A:
        return 1
    return sum((-1)**j * x * det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j, x in enumerate(A[0]) if x != 0)


def minor(A, I, J):
    return tuple(tuple(A[i][j] for j in J) for i in I)


def smith(A):
    # Integral determinantal divisors. For the 9 x 9 cases most minors vanish.
    n = len(A)
    prev, ds = 1, []
    for k in range(1, n+1):
        g = 0
        for I, J in product(combinations(range(n), k), repeat=2):
            g = math.gcd(g, det(minor(A, I, J)))
            if g == prev:
                break
        check(g and g % prev == 0, 'nonsingular Smith')
        ds.append(g//prev)
        prev = g
    return tuple(ds)


def vp(x, p, cap):
    if not x:
        return cap
    j = 0
    while x % p == 0 and j < cap:
        x //= p
        j += 1
    return j


def local_smith(A, p, n):
    # Independent rectangular elimination in Z/(p^n), including zero pivots.
    m = p**n
    B = [list(red(r, m)) for r in A]
    ds = []
    while B and B[0]:
        v, i, j = min((vp(x, p, n), i, j)
                      for i, row in enumerate(B) for j, x in enumerate(row))
        if v == n:
            ds.extend([n]*min(len(B), len(B[0])))
            break
        ds.append(v)
        r = B.pop(i)
        f = pow(r[j]//p**v, -1, m)
        t = red(sc(f, r), m)
        check(t[j] == p**v, "pivot")
        for row in B:
            u = row[j]//p**v
            row[:] = red(add(row, sc(-u, t)), m)
            check(row.pop(j) == 0, "pivot elimination")
    return tuple(ds)


def gram(B):
    return tuple(tuple(trace(mul(x, y)) for y in B) for x in B)


def std_sl(n):
    E = eye(n*n)
    return tuple(mat(v, n) for i, v in enumerate(E) if i % (n+1)) + tuple(
        mat(add(E[i*(n+1)], sc(-1, E[-1])), n) for i in range(n-1))


def slvec(A):
    n = len(A)
    return tuple(x for i, x in enumerate(blockvec(A)) if i % (n+1)) + tuple(
        A[i][i] for i in range(n-1))


def full_maps(n):
    sl = std_sl(n)
    I = eye(n)
    flatI = blockvec(I)
    def proj(x, large):
        a = trace(mat(x, n))
        v = add(sc(n if large else 1, x), sc(-a if large else -x[-1], flatI))
        return (a,) + slvec(mat(v, n))
    return (
        ('split', trans(tuple(map(blockvec, (I,)+sl))), (1,)*(n*n-1)+(n,)),
        ('wide', matrix(lambda x: proj(x, True), n*n), (1,)+(n,)*(n*n-1)),
        ('narrow', matrix(lambda x: proj(x, False), n*n), (1,)*(n*n-1)+(n,)),
        ('trace', gram(tuple(mat(v, n) for v in eye(n*n))), (1,)*(n*n)),
        ('sl trace', gram(sl), (1,)*(n*n-2)+(n,)),
        ('split trace', gram((I,)+sl), (1,)*(n*n-2)+(n,n)))


# Invariants and coinvariants from the actual tensor square.
J = ((0, 1), (-1, 0))
D = ((1,0,0),(0,2,0),(0,0,1))
N = ((2,0,0),(0,1,0),(0,0,2))
Z4 = (0,0,0,0)


def adj(A):
    return tuple(sc(-1, r) for r in mul(mul(J, trans(A)), J))


def sandwich(g, x):
    return mul(mul(g, x), adj(g))


def dp_tensor(v):
    u, t, w = v
    return ((u, t), (t, w))


def coeff(A):
    return (A[0][0], A[0][1]+A[1][0], A[1][1])


def invariant(A):
    check(A[0][1] == A[1][0], "not invariant")
    return (A[0][0], A[0][1], A[1][1])


def theta(v):
    return mul(dp_tensor(v), J)


def quotient(X):
    return coeff(mul(X, trans(J)))


def symdp(g):
    def act(A):
        return mul(mul(g, A), trans(g))
    S = matrix(lambda v: coeff(act(((v[0],v[1]), (0,v[2])))), 3)
    G = matrix(lambda v: invariant(act(dp_tensor(v))), 3)
    return S, G


def glue(x, large=False):
    v = quotient(mat(x))
    return (trace(mat(x)),) + (mv(N, v) if large else v)


def intrinsic(x):
    return (trace(mat(x)), x[1], x[0], -x[2])


def decode(z):
    return (z[2], z[1], -z[3], z[0]-z[2])


def smith_output(z):
    return (z[0], z[1], z[0]-z[2], z[3])


def split(z):
    return add(sc(z[0], blockvec(eye(2))), blockvec(theta(z[1:])))


def mixed(s, z, sign=-1):
    return s[1]*z[1] + sign*(s[0]*z[2]+s[2]*z[0])


def pair(x, y):
    return trace(mul(mat(x), mat(y)))


def embedded(x, q):
    return (x[0], x[1], q*x[2], x[3])


def order_prod(x, y, q):
    a,b,c,d = x
    e,f,h,i = y
    return (a*e+q*b*h, a*f+b*i, c*e+d*h, d*i+q*c*f)


def poly_tests(Dmap=D, Nmap=N, sign=-1, twist=1, shear_sign=1, gram_den=2):
    p = tuple(Poly({(j,): 1}) for j in range(24))
    g, h = mat(p[:4]), mat(p[4:8])
    x, y, z, q, r = p[8:12], p[12:16], p[16:19], p[19], p[20]
    S, G = symdp(g)
    sh, gh = symdp(h)
    a,b,c,d = blockvec(g)
    check(S == ((a*a,a*b,b*b),(2*a*c,a*d+b*c,2*b*d),(c*c,c*d,d*d)), 'Sym2 columns')
    check(G == ((a*a,2*a*b,b*b),(a*c,a*d+b*c,b*d),(c*c,2*c*d,d*d)), 'Gamma2 columns')
    check(matrix(lambda v: coeff(dp_tensor(v)),3) == Dmap, 'divided factor')
    check(mul(Dmap,Nmap) == tuple(sc(2,t) for t in eye(3)), 'norm factor')
    check(mul(S,Dmap) == mul(Dmap,G) and mul(Nmap,S) == mul(G,Nmap), 'norm action')
    check(symdp(mul(g,h)) == (mul(S,sh),mul(G,gh)), 'composition')
    delta = det(g)
    check(mul(g,adj(g)) == mul(adj(g),g) == tuple(sc(delta,t) for t in eye(2)), 'adjugate')
    check(det(S) == det(G) == delta*delta*delta, 'determinants')
    check(trace(S) == trace(g)*trace(g)-delta, 'Sym2 trace')
    check(sandwich(g,theta(z)) == theta(mv(G,z)), 'theta')
    check(sandwich(g,theta(mv(N,z))) == theta(mv(N,mv(S,z))), 'ordinary')
    check(quotient(theta(z)) == mv(D,z), 'quotient restriction')
    check(sandwich(g,sandwich(h, mat(x))) == sandwich(mul(g,h),mat(x)), 'Ad composition')
    gx, gy = (blockvec(sandwich(g,mat(t))) for t in (x,y))
    check(pair(gx,gy) == delta*delta*pair(x,y), 'trace invariant')
    check(pair(x,blockvec(theta(z))) == mixed(quotient(mat(x)),z,sign), 'trace sign')
    check(mixed(mv(D,z),y[:3]) == pair(blockvec(theta(z)),blockvec(theta(y[:3]))), 'Gram')
    check(glue(gx) == ((delta if twist else 1)*glue(x)[0],)+mv(S,glue(x)[1:]), 'twist')
    check(glue(gx,True) == (delta*glue(x)[0],)+mv(G,glue(x,True)[1:]), 'wide action')
    check(blockvec(sandwich(g,mat(split(x)))) == split((delta*x[0],)+mv(G,x[1:])), 'split action')
    check(gram_den*pair(x,y) == glue(x)[0]*glue(y)[0]+mixed(glue(x)[1:],glue(y,True)[1:]), 'denominator')
    check(4*pair(x,y) == 2*glue(x)[0]*glue(y)[0]+trace(mul(theta(glue(x,True)[1:]),
                                                            theta(glue(y,True)[1:]))), 'wide trace')
    check(split(glue(x,True)) == glue(split(x),True) == sc(2,x), 'composites')
    check(intrinsic(decode(x)) == decode(intrinsic(x)) == x, 'basis inverses')
    check(embedded(order_prod(x,y,q),q) == blockvec(mul(mat(embedded(x,q)),mat(embedded(y,q)))), 'order')
    check(pair(embedded(x,q),embedded(y,q)) == x[0]*y[0]+x[3]*y[3]+q*(x[1]*y[2]+x[2]*y[1]), 'order trace')
    for large, t in [(True,2),(False,1)]:
        f = lambda v: glue(embedded(v,q),large)
        check(smith_output(f(decode(x))) == (x[0],t*x[1],2*x[2],t*q*x[3]), 'order diagonal')
        check(f(add(x,sc(r,y))) == add(f(x),sc(r,f(y))), 'linearity')
    z0 = (x[3], x[1], x[3]-x[0], -x[2])
    zz = split(z0)
    check(zz[:3]+(trace(mat(zz)),) == x[:3]+(2*x[3],), 'split diagonal')
    check(intrinsic(add(y,gx)) == add(intrinsic(y),sc(shear_sign,intrinsic(gx))), 'shear')
    check(2*r*(x[0]-x[3])-(2*x[0]-2*x[3])*r == 0, 'odd cancellation')
    F = ((0,-b),(1,a))
    f = symdp(F)[0]
    check(det(tuple(add(u,sc(-c,v)) for u,v in zip(eye(3),f))) ==
          (1-b*c)*(1-(a*a-2*b)*c+b*b*c*c), 'companion factor')


def profiles():
    result = []
    for n in (2,3):
        for label, A, target in full_maps(n):
            check(smith(A) == target, f'GL{n} {label}')
            result.append((A,target))
    T = matrix(lambda z: slvec(theta(z)), 3)
    B = tuple(theta(v) for v in eye(3))
    C = tuple(theta(mv(N,v)) for v in eye(3))
    F = matrix(lambda v: tuple(mixed(v,t) for t in eye(3)), 3)
    A1 = matrix(lambda x: split((x[0],)+mv(N,x[1:])), 4)
    for A,target in [(D,(1,1,2)), (N,(1,2,2)), (T,(1,1,1)), (mul(T,N),(1,2,2)),
                     (F,(1,1,1)), (gram(B),(1,1,2)), (gram(C),(2,4,4)),
                     (A1,(1,2,2,2)), (gram((eye(2),)+C),(2,2,4,4)),
                     (matrix(intrinsic,4),(1,1,1,1)),
                     (matrix(glue,4),(1,1,1,2)),(matrix(lambda v: glue(v,True),4),(1,2,2,2))]:
        check(smith(A) == target, 'integral factors')
        result.append((A,target))
    return result


def exponent(A,p,shift):
    check(max(local_smith(A,p,10)) == shift, "largest Smith exponent")


def modular_inverse_check(p,n,extra):
    m = p**n
    b = p**(n+extra)
    # congruence classes along the worst elementary divisor
    for z in (1, m//p, -m//p, 1+3*m):
        check((2*z % b != 0) or (z % m == 0), 'precision sufficiency')


def finite_orders(p,n):
    m = p**n
    e = int(p == 2)
    for r in (0,1,2,4):
        q = p**r
        B = tuple(mat(embedded(v,q)) for v in eye(4))
        AA = [(gram(B),(1,1,q,q), (0,0,r,r))]
        for big in (False,True):
            A = matrix(lambda x: glue(embedded(x,q),big),4)
            d = math.gcd(2,q)
            AA.append((A, (1,2,2,2*q) if big else (1,1,d,2*q//d),
                       (0,e,e,r+e) if big else (0,0,min(e,r),max(e,r))))
        for A,target,depth in AA:
            check(smith(A) == target, 'order Smith')
            check(local_smith(A,p,n) == tuple(min(n,k) for k in depth), 'order local')
            exponent(A,p,max(depth))
        # conjugation on the actual order in its own basis
        g = (1,1,1,q+1)
        h = (q+1,-1,-1,1)
        for x in eye(4):
            u = order_prod(order_prod(g,x,q),h,q)
            check(order_prod(order_prod(h,u,q),g,q) == x, 'order inverse')
            check(embedded(u,q) == blockvec(sandwich(mat(embedded(g,q)),mat(embedded(x,q)))),
                  'order conjugation')
            for y in eye(4):
                check(red(order_prod(x,y,q),m) == red(order_prod(red(x,m),red(y,m),q),m),
                      'order descent')
    modular_inverse_check(p,n,e)
    if p == 2:
        x = (m//2,0,0,-m//2)
        check(all(red(glue(x,k),m) == Z4 for k in (0,1)) and red(intrinsic(x),m) != Z4,
              "sharp bit")
        check(red(sc(2,x),m) == Z4 and trace(mat(x)) == 0, "restricted radical")
    # a common trace-zero scalar if and only if p divides the dimension
    for d in (2,3):
        check((d*(m//p) % m == 0) == (d % p == 0), 'central radical')
        X = mat(tuple(5*j+3 for j in range(d*d)),d)
        # elementary conjugation I + 3 E12
        h = mat(sc(3,eye(d*d)[1]),d)
        U,V = (mat(add(blockvec(eye(d)),sc(k,blockvec(h))),d) for k in (1,-1))
        Y = mul(mul(U,X),V)
        check(trace(Y)==trace(X) and mul(U,V)==eye(d), 'higher conjugation')
        for B in std_sl(d):
            C = mul(mul(U,B),V)
            check(trace(C)==0 and trace(mul(C,Y)) == trace(mul(B,X)), 'higher dual')
        check(d*d-1-d*(d+1)//2 == (d-2)*(d+1)//2, 'dimension')


def centralizer(p,n):
    # The linear system in all nine unknowns, formed without the predicted parametrization.
    gens = (((0,1),(1,0)),((1,1),(0,1)))
    def eqs(v):
        F = mat(v,3)
        values = []
        for g in gens:
            S,G = symdp(g)
            values.extend(add(blockvec(mul(F,S)),sc(-1,blockvec(mul(G,F)))))
        return tuple(values)
    A = matrix(eqs,9)
    m = p**n
    check(local_smith(A,p,n) == (0,)*7 + (int(p == 2),n), 'intertwiner module')
    R = (1,1,0,1,0,1,0,1,1)
    check(eqs(blockvec(N)) == (0,)*18, 'free intertwiner')
    if p == 2:
        check(red(eqs(sc(m//2,R)),m) == (0,)*18, 'torsion intertwiner')
        units = 0
        for a,b in product(range(m), (0,m//2)):
            F = mat(add(sc(a,blockvec(N)),sc(b,R)),3)
            units += det(F) % 2
        check(units == int(n == 1), 'exceptional isomorphism')


def matrices(p,n,limit=160):
    m = p**n
    expected = (p*p-1)*(p*p-p)*p**(4*(n-1))
    # coprime affine permutation of the four-digit codes
    step = 37*m**3+17*m**2+7*m+1
    count = 0
    for k in range(m**4):
        j = (step*k+133*m**2+5*m+3) % (m**4)
        v = tuple(j//m**i % m for i in range(4))
        if det(mat(v)) % p:
            yield mat(v)
            count += 1
            if count == min(expected,limit):
                break
    check(count == min(expected,limit), 'GL enumeration')


def finite_transport(p,n):
    m = p**n
    def rm(A):
        return tuple(red(r,m) for r in A)
    def inv(g):
        return tuple(red(sc(pow(det(g),-1,m),r),m) for r in adj(g))
    def conjugate(g, h, x):
        return red(blockvec(mul(mul(g,mat(x)),h)),m)
    def verify_tau(x,y):
        z = red(intrinsic(x),m)
        w = red(intrinsic(y),m)
        check(red(decode(z),m) == red(x,m), 'intrinsic inverse')
        check(pair(x,y) % m == pair(decode(z),decode(w)) % m, 'functional')
        a = blockvec(mul(mat(x),mat(y)))
        b = blockvec(mul(mat(decode(z)),mat(decode(w))))
        check(red(intrinsic(a),m) == red(intrinsic(b),m), 'product on image')
    seen = set()
    for j,g in enumerate(matrices(p,n)):
        seen.add(g)
        gi = inv(g)
        check(rm(mul(g,gi)) == rm(eye(2)), 'inverse')
        S,G = symdp(g)
        delta = pow(det(g),-1,m)
        for v in eye(3):
            t = red(sc(delta,mv(G,v)),m)
            u = red(sc(delta,mv(S,v)),m)
            check(conjugate(g,gi,blockvec(theta(v))) == red(blockvec(theta(t)),m), 'mod Ad Gamma')
            check(conjugate(g,gi,blockvec(theta(mv(N,v)))) ==
                  red(blockvec(theta(mv(N,u))),m), 'mod Ad Sym')
            check(red(mv(D,t),m) == red(sc(delta,mv(S,mv(D,v))),m), 'mod divided square')
        for x in eye(4):
            y = conjugate(g,gi,x)
            for big,F in ((False,S),(True,G)):
                z = glue(x,big)
                check(red(glue(y,big),m) == red((z[0],)+sc(delta,mv(F,z[1:])),m), 'glued action')
        h = eye(2)
        for _ in range(j % 6):
            h = rm(mul(h,g))
        hi = inv(h)
        x = red(add(sc(j+1,blockvec(g)),(7,5,2,3)),m)
        y = red(add(sc(3,blockvec(gi)),(2,7,9,11)),m)
        v = conjugate(h,hi,x)
        check(conjugate(hi,h,v) == x, 'powers back')
        check(pair(v,conjugate(h,hi,y)) % m == pair(x,y) % m, 'mod pairing')
        verify_tau(x,y)
        verify_tau(v,x)
        z = red(intrinsic(x),m)
        for t in range(n+1):
            mt = p**t
            check(red(z,mt) == red(intrinsic(red(x,mt)),mt), 'down square')
            check((red(z,mt)==Z4) == (red(x,mt)==Z4), 'down kernel')
            check(red(intrinsic(add(y,v)),mt) ==
                  red(add(intrinsic(y),intrinsic(conjugate(h,hi,decode(z)))),mt), 'mod shear')
            check(red(intrinsic(sc(j,x)),mt) == red(sc(j,z),mt), 'span')
            for u in range(n+1):
                # Exact ratio used by each Bdd test, independent of the basis
                check(Q(mt,p**u) == Q(p)**(t-u), 'scale ratio')
        for big in (0,1):
            # Recover separately from M mod p^(n+e), using an inverse of 2 only for odd p.
            mm = m*math.gcd(2,p)
            s,a,b,c = red(glue(x,big),mm)
            def half(z0):
                if p == 2:
                    check(z0 % 2 == 0, "parity")
                    return z0//2
                return z0*pow(2,-1,m)
            rec = (half(s-b),half(a) if big else a,-half(c) if big else -c,half(s+b))
            check(red(rec,m) == x, 'ambient recovery')
    return len(seen)


def carries():
    count = 0
    for p in (2,3):
        for n in range(4):
            for v in range(n+1):
                for t,u,f in product(range(n+1),range(v+1),(-3,-1,0,1,2,5)):
                    A,B = p**t, p**u
                    sizes, matched = {}, set()
                    for x,y in product(range(p**n),range(p**v)):
                        i = (x//A,y//B)
                        j = (x//A,((y-f*x) % p**v)//B)
                        sizes.setdefault(i,set()).add(j)
                        matched.add((i,j))
                    check(max(map(len,sizes.values())) <= 3+abs(f)*Q(A,B), 'carry')
                    check(len(sizes) == p**(n+v-t-u) == len({j for _,j in matched}), 'high digits')
                    count += 1
    return count


def integral_image():
    I,W,T = eye(2), ((0,1),(1,0)), ((1,0),(0,-1))
    B = (I,W,T,mul(W,T))
    group = set(B) | {tuple(sc(-1,x) for x in g) for g in B}
    A = trans(tuple(blockvec(X) for X in B))
    check(len(group)==8 and smith(A)==(1,1,2,2) and gram(B)==
          ((2,0,0,0),(0,2,0,0),(0,0,2,0),(0,0,0,-2)), 'signed permutations')
    check(smith(mul(matrix(glue,4),A)) == (1,2,2,2), 'signed narrow')
    check(smith(mul(matrix(lambda v: glue(v,True),4),A)) == (2,2,2,4), 'signed wide')
    for g,h in product(group,repeat=2):
        check(mul(g,h) in group and mul(g,trans(g)) == I, 'signed closure')
        check(mul(mul(g,h),trans(g)) in {h,tuple(sc(-1,r) for r in h)}, 'finite conjugation')


def track_a():
    poly_tests()
    forms = profiles()
    total = 0
    for p,n in product((2,3,5,7,11),range(1,5)):
        for A,ds in forms:
            v = local_smith(A,p,n)
            check(v == tuple(vp(a,p,n) for a in ds), 'local factors')
            check(p**sum(v) == math.prod(math.gcd(a,p**n) for a in ds), 'kernel/cokernel')
        finite_orders(p,n)
        centralizer(p,n)
        total += finite_transport(p,n)
    check(total == 2870, 'distinct matrix count')
    carry = carries()
    integral_image()
    A = matrix(lambda x: glue(x,True),4)
    mutations = (
        ('divided factor',lambda: poly_tests(Dmap=eye(3))),
        ('norm factor',lambda: poly_tests(Nmap=D)),
        ('trace sign',lambda: poly_tests(sign=1)),
        ('twist',lambda: poly_tests(twist=0)),
        ('shear',lambda: poly_tests(shear_sign=-1)),
        ('denominator',lambda: poly_tests(gram_den=4)),
        ('largest Smith exponent',lambda: exponent(A,2,2)),
        ('largest Smith exponent',lambda: exponent(A,3,1)),
        ('precision sufficiency',lambda: modular_inverse_check(2,4,0)),
        ('largest Smith exponent',lambda: exponent(matrix(lambda x: glue(embedded(x,8),True),4),2,3))
    )
    for tag,f in mutations:
        reject(tag,f)
    print('A PASS integral profiles=%d local profiles=%d GL2 distinct=%d GL3=20 orders=80' %
          (len(forms),20*len(forms),total))
    print('A PASS polynomials=exact exceptional_GL2(F2)=1 carries=%d D8=64 rejected=%d/%d' %
          (carry,len(mutations),len(mutations)))

# Hall/Pillai, lossless normalization and two projective thresholds.
from fractions import Fraction as hall_F
from math import gcd as hall_gcd, lcm as hall_lcm, prod as hall_prod, isqrt as hall_isqrt
from math import factorial as hall_factorial


class hall_Failure(ValueError):
    pass


def hall_check(truth, tag):
    if not truth:
        raise hall_Failure(tag)


# Observations keyed by x from OEIS A078933/b078933.txt. Other columns derived
# here: signed x^3-y^2 and prime factors with multiplicity of x, y and |d|.
# Auxiliary Lucas order witnesses, including all their dependencies, follow.
hall_cases = (
    (2, -1, (2,), (3,), ()),
    (5234, -17, (2, 2617), (378661,), (17,)),
    (8158, -24, (2, 4079), (2, 2, 184211), (2, 2, 2, 3)),
    (93844, -297, (2, 2, 29, 809), (61, 471281), (3, 3, 3, 11)),
    (367806, 207, (2, 3, 59, 1039), (3, 13, 443, 12911), (3, 3, 23)),
    (421351, -618, (7, 7, 8599), (273505487,), (2, 3, 103)),
    (720114, -225, (2, 3, 257, 467), (3, 7, 29099303), (3, 3, 5, 5)),
    (939787, 307, (587, 1601), (2, 2, 2, 2, 3, 18980293), (307,)),
    (28187351, -1090, (23, 197, 6221), (3, 19, 491, 5347183), (2, 5, 109)),
    (110781386, -8569, (2, 23, 263, 9157), (3, 5, 47, 1061, 1558819), (11, 19, 41)),
    (154319269, -11492, (13, 11870713), (3, 3, 13, 5783, 2833291), (2, 2, 13, 13, 17)),
    (384242766, -14668, (2, 3, 47, 277, 4919), (2, 3765984725729), (2, 2, 19, 193)),
    (390620082, -14857, (2, 3, 29, 79, 157, 181), (5, 3877, 398259409), (83, 179)),
    (3790689201, -28024, (3, 3, 13, 32399053), (5, 5, 5, 89, 18169, 1154639), (2, 2, 2, 31, 113)),
    (65589428378, -117073, (2, 97, 338089837), (3, 5, 17, 65873477169077), (11, 29, 367)),
    (952764389446, 852135, (2, 401, 27253, 43591), (83, 11204698696201603), (3, 5, 56809)),
    (12438517260105, 2767769, (3, 3, 5, 37, 7470580937), (2, 2, 2, 2, 919, 2983440807209129), (107, 25867)),
    (35495694227489, 5190544, (2241559, 15835271), (5, 5, 5, 13, 13, 10010754112412149), (2, 2, 2, 2, 401, 809)),
    (53197086958290, -4401169, (2, 3, 3, 5, 11, 53734431271), (59, 272346643, 24146697349), (79, 55711)),
    (5853886516781223, 1641843, (3, 7211, 38791, 6975841), (2, 3, 3, 15228748819, 1633915978229), (3, 3, 3, 7, 7, 17, 73)),
    (12813608766102806, -87002345, (2, 61, 57251, 1834545773), (13, 47, 131, 1399, 2731, 4743023418739), (5, 17, 1023557)),
    (23415546067124892, 105077952, (2, 2, 3, 7211, 38791, 6975841), (2, 2, 2, 2, 3, 3, 15228748819, 1633915978229), (2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 7, 17, 73)),
    (38115991067861271, 30032270, (3, 89, 97, 319147, 4611407), (13, 73, 10939, 395141, 1814115338729), (2, 5, 3003227)),
    (322001299796379844, 548147655, (2, 2, 2399, 60659, 553187221), (17, 19, 61, 839, 109441, 555301, 181879441), (3, 3, 3, 3, 5, 11, 41, 3001)),
    (471477085999389882, -497218657, (2, 3, 3, 3230039, 8109243091), (5, 5, 17, 179, 3433, 571469369, 2169112937), (13, 19, 19, 101, 1049)),
    (810574762403977064, -193234265, (2, 2, 2, 13, 401, 51563, 376944307), (729776066875686841903714597,), (5, 7, 2311, 2389)),
    (9870884617163518770, 1651035656, (2, 3, 5, 661, 4493, 7541, 14691563), (2, 2, 2, 11, 17551, 20079346522635074960849), (2, 2, 2, 29, 7116533)),
    (42532374580189966073, 1878790553, (7, 7, 109, 3001, 2653573104053), (2, 2, 3, 3, 3, 17, 426170533, 354505804486910359), (173, 419, 25919)),
    (51698891432429706382, 4101044247, (2, 37, 54331, 224041, 57395033), (1867, 2377794077881, 83734279367957), (3, 3, 455671583)),
    (44648329463517920535, -3732472441, (3, 3, 3, 5, 53, 1601, 3897662621197), (2, 2, 2, 2, 241, 15377, 5031519749754724405733), (3732472441,)),
    (231411667627225650649, -4103440667, (7, 164839, 200552112431113), (2, 3, 17, 19, 1816452749725726515619478467), (167, 2663, 9227)),
    (601724682280310364065, 13027681441, (5, 31, 271, 1381, 10372970878873), (2, 2, 2, 328271, 2620967, 13038743, 164466312859), (71, 173, 863, 1229)),
    (4996798823245299750533, -32544033652, (7, 269, 101209, 26219379571639), (3, 3, 3, 3, 11, 23, 53, 416947883783, 779964099624719), (2, 2, 13, 625846801)),
    (5592930378182848874404, -54117311417, (2, 2, 7, 7, 11, 51637123, 50237569433), (3, 31, 59, 797, 95645785497679756092468119), (13, 173, 24062833)),
    (14038790674256691230847, 93061667259, (3, 17, 499, 204838477, 2693068739), (2, 3, 3, 3, 7, 29, 151741631793534765187141574641), (3, 3, 3, 11, 1361, 230227)),
    (77148032713960680268604, -27285673040, (2, 2, 29, 47, 47, 11071, 27194701745221), (2, 2, 271, 547, 195822619, 1985346371, 92954738699), (2, 2, 2, 2, 5, 341070913)),
    (180179004295105849668818, 75183236932, (2, 90089502147552924834409), (2, 5, 5, 31, 316719460691, 155793676624120144349), (2, 2, 2797, 6719989)),
    (372193377967238474960883, -460298021013, (3, 3, 43, 313, 37313, 5242169, 15708769), (2, 2, 2, 2, 2, 2, 3, 5, 236527548125118163413802426066073), (3, 3, 53, 964985369)),
    (664947779818324205678136, 49327446167, (2, 2, 2, 3, 37, 709, 6551, 161220676773683), (13, 343591, 6899371, 17594895014194219991131), (379, 433, 300581)),
    (2028871373185892500636155, -1246491276481, (3, 5, 101, 222247, 856391, 7036130401), (2, 2341, 38639, 1177723, 13563798443928464012129), (11, 61, 479, 3878209)),
    (10747835083471081268825856, 2428129973007, (2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 19, 19, 11171, 105159032138879), (3, 3, 25439, 1479210872719, 104042039218143832513), (3, 3, 3, 3, 503, 907, 65707)),
    (37223900078734215181946587, -3262941253473, (1767593, 21059090004731980259), (2, 7, 7, 13, 97, 151, 12170675999439941803336138697917), (3, 11, 29, 71, 139, 173, 1997)),
    (69586951610485633367491417, -6855536488571, (431, 52735930421, 3061568134267), (2, 3, 3, 3, 1590994530431, 6756616528763555082202603), (31, 221146338341)),
    (3690445383173227306376634720, -40139525700225, (2, 2, 2, 2, 2, 3, 5, 199, 1109, 2264321, 15385617385799), (3, 5, 54707499439583, 273199594187774466981718577), (3, 3, 5, 5, 7, 23, 1108061441)),
    (133545763574262054617147641349, 216531536802524, (28751, 4644908475331712101045099), (3, 5, 67, 7457, 234851, 9700275589219, 2858501877867219757), (2, 2, 23, 499, 4716640603)),
    (162921297743817207342396140787, -37882791460822, (3, 54307099247939069114132046929), (5, 877427191973705033, 14989449990553614469609211), (2, 7, 7, 7, 11, 797, 6298931)),
    (374192690896219210878121645171, -206297760551814, (83, 89, 2467, 48611, 422399598208220609), (5, 79, 1621, 11093, 733456307, 43937928659073164866512049), (2, 3, 3, 11460986697323)),
    (401844774500818781164623821177, 490038125720008, (17, 1709, 13831438216391380620404909), (5, 11, 3329, 43093, 210839, 153127547229796669759801761859), (2, 2, 2, 1493, 41027974357)),
    (500859224588646106403669009291, 667796270828467, (479, 229535700929, 4555435691137301), (2, 2, 2, 2, 2, 2, 13, 137, 3109779682290022645764686484670774840153), (11, 61, 995225440877)),
    (1114592308630995805123571151844, -1019827620252441, (2, 2, 33181, 8397820353749101934266381), (5, 61, 3001, 230686501, 5572961543154986107754107512281), (3, 3, 3, 3, 7, 11, 13, 41, 2161, 141961)),
    (39739590925054773507790363346813, 1682917776799172, (7210117, 5511643004552460592219289), (3, 3, 5, 5, 5, 2713, 82079135224085881528302570263595656958469), (2, 2, 13929737, 30203689)),
    (862611143810724763613366116643858, -26655452290421177, (2, 1787323, 241313725557922312758624523), (7, 7, 11, 19, 77513, 85837, 367007, 1013110476177526594390456316611), (17, 17, 443, 208201803451)),
    (1062521751024771376590062279975859, -32394686429925205, (3, 11, 139, 2083, 4445317, 25015954760702807287), (2, 2, 2, 2, 2, 366525833, 703595143, 4196906977698522759731714678509), (5, 43, 97, 257, 6044083603)),
    (6078673043126084065007902175846955, -75512937817147150, (3, 3, 5, 11, 67, 73, 983, 2554185321778947255460153), (5, 13, 41, 163, 1797608015080573, 606922674552735083516425623487), (2, 5, 5, 20094461, 75157963)),
)

hall_primes = {
    1009: (11, (2, 2, 2, 2, 3, 3, 7)),
    1019: (2, (2, 509)),
    1031: (14, (2, 5, 103)),
    1033: (5, (2, 2, 2, 3, 43)),
    1039: (3, (2, 3, 173)),
    1049: (3, (2, 2, 2, 131)),
    1061: (2, (2, 2, 5, 53)),
    1069: (6, (2, 2, 3, 89)),
    1087: (3, (2, 3, 181)),
    1093: (5, (2, 2, 3, 7, 13)),
    1109: (2, (2, 2, 277)),
    1117: (2, (2, 2, 3, 3, 31)),
    1123: (2, (2, 3, 11, 17)),
    1171: (2, (2, 3, 3, 5, 13)),
    1181: (7, (2, 2, 5, 59)),
    1187: (2, (2, 593)),
    1201: (11, (2, 2, 2, 2, 3, 5, 5)),
    1213: (2, (2, 2, 3, 101)),
    1229: (2, (2, 2, 307)),
    1237: (2, (2, 2, 3, 103)),
    1259: (2, (2, 17, 37)),
    1279: (3, (2, 3, 3, 71)),
    1291: (2, (2, 3, 5, 43)),
    1297: (10, (2, 2, 2, 2, 3, 3, 3, 3)),
    1301: (2, (2, 2, 5, 5, 13)),
    1361: (3, (2, 2, 2, 2, 5, 17)),
    1381: (2, (2, 2, 3, 5, 23)),
    1399: (13, (2, 3, 233)),
    1423: (3, (2, 3, 3, 79)),
    1433: (3, (2, 2, 2, 179)),
    1453: (2, (2, 2, 3, 11, 11)),
    1459: (3, (2, 3, 3, 3, 3, 3, 3)),
    1481: (3, (2, 2, 2, 5, 37)),
    1487: (5, (2, 743)),
    1493: (2, (2, 2, 373)),
    1499: (2, (2, 7, 107)),
    1543: (5, (2, 3, 257)),
    1567: (3, (2, 3, 3, 3, 29)),
    1601: (3, (2, 2, 2, 2, 2, 2, 5, 5)),
    1607: (5, (2, 11, 73)),
    1609: (7, (2, 2, 2, 3, 67)),
    1621: (2, (2, 2, 3, 3, 3, 3, 5)),
    1709: (3, (2, 2, 7, 61)),
    1777: (5, (2, 2, 2, 2, 3, 37)),
    1789: (6, (2, 2, 3, 149)),
    1811: (6, (2, 5, 181)),
    1823: (5, (2, 911)),
    1861: (2, (2, 2, 3, 5, 31)),
    1867: (2, (2, 3, 311)),
    1871: (14, (2, 5, 11, 17)),
    1879: (6, (2, 3, 313)),
    1901: (2, (2, 2, 5, 5, 19)),
    1907: (2, (2, 953)),
    1931: (2, (2, 5, 193)),
    1949: (2, (2, 2, 487)),
    1973: (2, (2, 2, 17, 29)),
    1997: (2, (2, 2, 499)),
    2039: (7, (2, 1019)),
    2053: (2, (2, 2, 3, 3, 3, 19)),
    2063: (5, (2, 1031)),
    2069: (2, (2, 2, 11, 47)),
    2083: (2, (2, 3, 347)),
    2129: (3, (2, 2, 2, 2, 7, 19)),
    2161: (23, (2, 2, 2, 2, 3, 3, 3, 5)),
    2221: (2, (2, 2, 3, 5, 37)),
    2237: (2, (2, 2, 13, 43)),
    2309: (2, (2, 2, 577)),
    2311: (3, (2, 3, 5, 7, 11)),
    2333: (2, (2, 2, 11, 53)),
    2341: (7, (2, 2, 3, 3, 5, 13)),
    2377: (5, (2, 2, 2, 3, 3, 3, 11)),
    2389: (2, (2, 2, 3, 199)),
    2399: (11, (2, 11, 109)),
    2459: (2, (2, 1229)),
    2467: (2, (2, 3, 3, 137)),
    2503: (3, (2, 3, 3, 139)),
    2539: (2, (2, 3, 3, 3, 47)),
    2617: (5, (2, 2, 2, 3, 109)),
    2663: (5, (2, 11, 11, 11)),
    2677: (2, (2, 2, 3, 223)),
    2687: (5, (2, 17, 79)),
    2713: (5, (2, 2, 2, 3, 113)),
    2731: (3, (2, 3, 5, 7, 13)),
    2741: (2, (2, 2, 5, 137)),
    2797: (2, (2, 2, 3, 233)),
    2801: (3, (2, 2, 2, 2, 5, 5, 7)),
    2887: (5, (2, 3, 13, 37)),
    2917: (5, (2, 2, 3, 3, 3, 3, 3, 3)),
    2963: (2, (2, 1481)),
    2971: (10, (2, 3, 3, 3, 5, 11)),
    3001: (14, (2, 2, 2, 3, 5, 5, 5)),
    3083: (2, (2, 23, 67)),
    3203: (2, (2, 1601)),
    3209: (3, (2, 2, 2, 401)),
    3313: (10, (2, 2, 2, 2, 3, 3, 23)),
    3323: (2, (2, 11, 151)),
    3329: (3, (2, 2, 2, 2, 2, 2, 2, 2, 13)),
    3371: (2, (2, 5, 337)),
    3433: (5, (2, 2, 2, 3, 11, 13)),
    3457: (7, (2, 2, 2, 2, 2, 2, 2, 3, 3, 3)),
    3461: (2, (2, 2, 5, 173)),
    3623: (5, (2, 1811)),
    3697: (5, (2, 2, 2, 2, 3, 7, 11)),
    3769: (7, (2, 2, 2, 3, 157)),
    3803: (2, (2, 1901)),
    3877: (2, (2, 2, 3, 17, 19)),
    3947: (2, (2, 1973)),
    4001: (3, (2, 2, 2, 2, 2, 5, 5, 5)),
    4049: (3, (2, 2, 2, 2, 11, 23)),
    4073: (3, (2, 2, 2, 509)),
    4079: (11, (2, 2039)),
    4129: (13, (2, 2, 2, 2, 2, 3, 43)),
    4139: (2, (2, 2069)),
    4217: (3, (2, 2, 2, 17, 31)),
    4493: (2, (2, 2, 1123)),
    4691: (2, (2, 5, 7, 67)),
    4783: (6, (2, 3, 797)),
    4861: (11, (2, 2, 3, 3, 3, 3, 3, 5)),
    4871: (11, (2, 5, 487)),
    4919: (13, (2, 2459)),
    4967: (5, (2, 13, 191)),
    5021: (3, (2, 2, 5, 251)),
    5167: (6, (2, 3, 3, 7, 41)),
    5233: (10, (2, 2, 2, 2, 3, 109)),
    5347: (3, (2, 3, 3, 3, 3, 3, 11)),
    5351: (11, (2, 5, 5, 107)),
    5413: (5, (2, 2, 3, 11, 41)),
    5563: (2, (2, 3, 3, 3, 103)),
    5783: (7, (2, 7, 7, 59)),
    5843: (2, (2, 23, 127)),
    5927: (5, (2, 2963)),
    5987: (2, (2, 41, 73)),
    6173: (2, (2, 2, 1543)),
    6211: (2, (2, 3, 3, 3, 5, 23)),
    6221: (3, (2, 2, 5, 311)),
    6311: (7, (2, 5, 631)),
    6323: (2, (2, 29, 109)),
    6359: (13, (2, 11, 17, 17)),
    6449: (3, (2, 2, 2, 2, 13, 31)),
    6481: (7, (2, 2, 2, 2, 3, 3, 3, 3, 5)),
    6551: (17, (2, 5, 5, 131)),
    6733: (2, (2, 2, 3, 3, 11, 17)),
    6911: (7, (2, 5, 691)),
    6917: (2, (2, 2, 7, 13, 19)),
    7039: (3, (2, 3, 3, 17, 23)),
    7109: (2, (2, 2, 1777)),
    7211: (2, (2, 5, 7, 103)),
    7351: (6, (2, 3, 5, 5, 7, 7)),
    7457: (3, (2, 2, 2, 2, 2, 233)),
    7541: (2, (2, 2, 5, 13, 29)),
    7603: (2, (2, 3, 7, 181)),
    7867: (3, (2, 3, 3, 19, 23)),
    8447: (5, (2, 41, 103)),
    8461: (6, (2, 2, 3, 3, 5, 47)),
    8539: (2, (2, 3, 1423)),
    8599: (3, (2, 3, 1433)),
    9049: (7, (2, 2, 2, 3, 13, 29)),
    9157: (6, (2, 2, 3, 7, 109)),
    9227: (2, (2, 7, 659)),
    9391: (3, (2, 3, 5, 313)),
    9629: (2, (2, 2, 29, 83)),
    9689: (3, (2, 2, 2, 7, 173)),
    10141: (2, (2, 2, 3, 5, 13, 13)),
    10223: (5, (2, 19, 269)),
    10303: (3, (2, 3, 17, 101)),
    10459: (2, (2, 3, 3, 7, 83)),
    10711: (3, (2, 3, 3, 5, 7, 17)),
    10867: (2, (2, 3, 1811)),
    10939: (3, (2, 3, 1823)),
    11071: (3, (2, 3, 3, 3, 5, 41)),
    11093: (2, (2, 2, 47, 59)),
    11117: (3, (2, 2, 7, 397)),
    11171: (2, (2, 5, 1117)),
    11321: (3, (2, 2, 2, 5, 283)),
    11447: (5, (2, 59, 97)),
    11833: (5, (2, 2, 2, 3, 17, 29)),
    12143: (10, (2, 13, 467)),
    12347: (2, (2, 6173)),
    12739: (2, (2, 3, 11, 193)),
    12841: (21, (2, 2, 2, 3, 5, 107)),
    12899: (2, (2, 6449)),
    12911: (23, (2, 5, 1291)),
    12959: (7, (2, 11, 19, 31)),
    13297: (5, (2, 2, 2, 2, 3, 277)),
    13411: (2, (2, 3, 3, 5, 149)),
    14533: (2, (2, 2, 3, 7, 173)),
    15013: (2, (2, 2, 3, 3, 3, 139)),
    15131: (2, (2, 5, 17, 89)),
    15313: (5, (2, 2, 2, 2, 3, 11, 29)),
    15361: (7, (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5)),
    15377: (3, (2, 2, 2, 2, 31, 31)),
    15619: (7, (2, 3, 19, 137)),
    15901: (10, (2, 2, 3, 5, 5, 53)),
    16057: (7, (2, 2, 2, 3, 3, 223)),
    16141: (6, (2, 2, 3, 5, 269)),
    16427: (2, (2, 43, 191)),
    16661: (10, (2, 2, 5, 7, 7, 17)),
    17291: (6, (2, 5, 7, 13, 19)),
    17489: (3, (2, 2, 2, 2, 1093)),
    17551: (3, (2, 3, 3, 3, 5, 5, 13)),
    17891: (2, (2, 5, 1789)),
    18169: (11, (2, 2, 2, 3, 757)),
    18217: (7, (2, 2, 2, 3, 3, 11, 23)),
    18251: (2, (2, 5, 5, 5, 73)),
    19267: (3, (2, 3, 13, 13, 19)),
    19309: (6, (2, 2, 3, 1609)),
    19319: (11, (2, 13, 743)),
    19463: (5, (2, 37, 263)),
    21269: (2, (2, 2, 13, 409)),
    22247: (5, (2, 7, 7, 227)),
    22343: (5, (2, 11171)),
    23053: (2, (2, 2, 3, 17, 113)),
    23081: (3, (2, 2, 2, 5, 577)),
    23561: (3, (2, 2, 2, 5, 19, 31)),
    23563: (2, (2, 3, 3, 7, 11, 17)),
    23609: (6, (2, 2, 2, 13, 227)),
    25439: (7, (2, 7, 23, 79)),
    25763: (5, (2, 11, 1171)),
    25799: (7, (2, 12899)),
    25867: (2, (2, 3, 3, 3, 479)),
    25919: (11, (2, 12959)),
    26849: (3, (2, 2, 2, 2, 2, 839)),
    27253: (2, (2, 2, 3, 3, 757)),
    27893: (2, (2, 2, 19, 367)),
    28549: (2, (2, 2, 3, 3, 13, 61)),
    28751: (14, (2, 5, 5, 5, 5, 23)),
    28867: (3, (2, 3, 17, 283)),
    31469: (2, (2, 2, 7867)),
    31481: (6, (2, 2, 2, 5, 787)),
    31963: (2, (2, 3, 7, 761)),
    32083: (2, (2, 3, 5347)),
    32299: (12, (2, 3, 7, 769)),
    33181: (6, (2, 2, 3, 5, 7, 79)),
    34327: (5, (2, 3, 3, 1907)),
    34649: (3, (2, 2, 2, 61, 71)),
    36073: (5, (2, 2, 2, 3, 3, 3, 167)),
    36901: (2, (2, 2, 3, 3, 5, 5, 41)),
    37313: (3, (2, 2, 2, 2, 2, 2, 11, 53)),
    38371: (10, (2, 3, 5, 1279)),
    38639: (29, (2, 19319)),
    38791: (6, (2, 3, 3, 5, 431)),
    41213: (2, (2, 2, 10303)),
    43093: (5, (2, 2, 3, 3, 3, 3, 7, 19)),
    43487: (5, (2, 17, 1279)),
    43591: (11, (2, 3, 5, 1453)),
    43649: (3, (2, 2, 2, 2, 2, 2, 2, 11, 31)),
    44497: (5, (2, 2, 2, 2, 3, 3, 3, 103)),
    45307: (2, (2, 3, 3, 3, 839)),
    46073: (5, (2, 2, 2, 13, 443)),
    47363: (2, (2, 7, 17, 199)),
    48611: (2, (2, 5, 4861)),
    48973: (5, (2, 2, 3, 7, 11, 53)),
    49741: (2, (2, 2, 3, 5, 829)),
    50683: (2, (2, 3, 8447)),
    50767: (5, (2, 3, 8461)),
    50909: (2, (2, 2, 11, 13, 89)),
    50957: (2, (2, 2, 12739)),
    51503: (5, (2, 11, 2341)),
    51563: (2, (2, 7, 29, 127)),
    53629: (6, (2, 2, 3, 41, 109)),
    53699: (2, (2, 26849)),
    54331: (2, (2, 3, 5, 1811)),
    55711: (3, (2, 3, 3, 5, 619)),
    56809: (17, (2, 2, 2, 3, 3, 3, 263)),
    57223: (3, (2, 3, 3, 11, 17, 17)),
    57251: (2, (2, 5, 5, 5, 229)),
    60103: (5, (2, 3, 3, 3, 3, 7, 53)),
    60637: (2, (2, 2, 3, 31, 163)),
    60659: (2, (2, 13, 2333)),
    62129: (3, (2, 2, 2, 2, 11, 353)),
    64567: (3, (2, 3, 3, 17, 211)),
    65213: (2, (2, 2, 7, 17, 137)),
    65707: (2, (2, 3, 47, 233)),
    69991: (3, (2, 3, 5, 2333)),
    70999: (11, (2, 3, 11833)),
    72883: (3, (2, 3, 3, 4049)),
    77513: (3, (2, 2, 2, 9689)),
    80611: (2, (2, 3, 5, 2687)),
    85639: (3, (2, 3, 7, 2039)),
    85837: (2, (2, 2, 3, 23, 311)),
    86923: (2, (2, 3, 3, 11, 439)),
    87299: (2, (2, 43649)),
    91733: (2, (2, 2, 17, 19, 71)),
    91867: (2, (2, 3, 61, 251)),
    94253: (2, (2, 2, 23563)),
    95527: (3, (2, 3, 3, 3, 29, 61)),
    101209: (7, (2, 2, 2, 3, 4217)),
    106451: (2, (2, 5, 5, 2129)),
    107021: (7, (2, 2, 5, 5351)),
    107243: (2, (2, 29, 43, 43)),
    109303: (3, (2, 3, 18217)),
    109441: (14, (2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 19)),
    110051: (2, (2, 5, 5, 31, 71)),
    111973: (2, (2, 2, 3, 7, 31, 43)),
    115499: (2, (2, 17, 43, 79)),
    117133: (2, (2, 2, 3, 43, 227)),
    120871: (3, (2, 3, 3, 5, 17, 79)),
    123007: (3, (2, 3, 13, 19, 83)),
    125399: (7, (2, 7, 13, 13, 53)),
    128993: (3, (2, 2, 2, 2, 2, 29, 139)),
    141961: (31, (2, 2, 2, 3, 5, 7, 13, 13)),
    147401: (3, (2, 2, 2, 5, 5, 11, 67)),
    152093: (2, (2, 2, 47, 809)),
    154067: (2, (2, 11, 47, 149)),
    154079: (7, (2, 41, 1879)),
    163633: (5, (2, 2, 2, 2, 3, 7, 487)),
    164839: (6, (2, 3, 83, 331)),
    166561: (14, (2, 2, 2, 2, 2, 3, 5, 347)),
    173839: (6, (2, 3, 7, 4139)),
    177811: (10, (2, 3, 5, 5927)),
    183503: (5, (2, 11, 19, 439)),
    184211: (2, (2, 5, 13, 13, 109)),
    190159: (3, (2, 3, 41, 773)),
    192499: (2, (2, 3, 32083)),
    195893: (2, (2, 2, 48973)),
    203051: (17, (2, 5, 5, 31, 131)),
    207511: (6, (2, 3, 5, 6917)),
    210839: (13, (2, 271, 389)),
    222247: (3, (2, 3, 3, 12347)),
    224041: (28, (2, 2, 2, 3, 5, 1867)),
    229979: (2, (2, 7, 16427)),
    230227: (7, (2, 3, 38371)),
    234851: (2, (2, 5, 5, 7, 11, 61)),
    237467: (2, (2, 37, 3209)),
    239347: (2, (2, 3, 3, 13297)),
    264997: (2, (2, 2, 3, 3, 17, 433)),
    276439: (3, (2, 3, 46073)),
    284689: (7, (2, 2, 2, 2, 3, 3, 3, 659)),
    300581: (2, (2, 2, 5, 7, 19, 113)),
    309157: (2, (2, 2, 3, 25763)),
    319147: (2, (2, 3, 43, 1237)),
    328271: (11, (2, 5, 17, 1931)),
    343591: (3, (2, 3, 5, 13, 881)),
    367007: (5, (2, 183503)),
    378661: (2, (2, 2, 3, 5, 6311)),
    382843: (5, (2, 3, 3, 21269)),
    390353: (3, (2, 2, 2, 2, 31, 787)),
    392911: (14, (2, 3, 5, 7, 1871)),
    395141: (3, (2, 2, 5, 23, 859)),
    409069: (6, (2, 2, 3, 3, 11, 1033)),
    447893: (2, (2, 2, 111973)),
    453961: (17, (2, 2, 2, 3, 3, 5, 13, 97)),
    471281: (3, (2, 2, 2, 2, 5, 43, 137)),
    490267: (2, (2, 3, 3, 3, 7, 1297)),
    492731: (2, (2, 5, 7, 7039)),
    506357: (2, (2, 2, 277, 457)),
    521539: (7, (2, 3, 86923)),
    555301: (2, (2, 2, 3, 3, 5, 5, 617)),
    565519: (3, (2, 3, 94253)),
    582541: (6, (2, 2, 3, 5, 7, 19, 73)),
    610699: (2, (2, 3, 11, 19, 487)),
    629243: (2, (2, 19, 29, 571)),
    669433: (5, (2, 2, 2, 3, 27893)),
    685177: (5, (2, 2, 2, 3, 28549)),
    701837: (2, (2, 2, 79, 2221)),
    728771: (6, (2, 5, 7, 29, 359)),
    766543: (3, (2, 3, 7, 18251)),
    796391: (7, (2, 5, 7, 31, 367)),
    856391: (7, (2, 5, 85639)),
    885359: (13, (2, 149, 2971)),
    912559: (6, (2, 3, 152093)),
    946469: (2, (2, 2, 151, 1567)),
    1004723: (2, (2, 79, 6359)),
    1014649: (7, (2, 2, 2, 3, 67, 631)),
    1023557: (2, (2, 2, 83, 3083)),
    1030061: (3, (2, 2, 5, 51503)),
    1044287: (5, (2, 179, 2917)),
    1044697: (5, (2, 2, 2, 3, 19, 29, 79)),
    1066867: (22, (2, 3, 177811)),
    1138757: (2, (2, 2, 284689)),
    1154639: (13, (2, 167, 3457)),
    1177723: (2, (2, 3, 3, 7, 13, 719)),
    1258487: (5, (2, 629243)),
    1501613: (2, (2, 2, 7, 53629)),
    1531373: (2, (2, 2, 382843)),
    1536631: (3, (2, 3, 5, 17, 23, 131)),
    1558819: (3, (2, 3, 3, 3, 28867)),
    1676281: (7, (2, 2, 2, 3, 5, 61, 229)),
    1767593: (3, (2, 2, 2, 17, 41, 317)),
    1779133: (5, (2, 2, 3, 173, 857)),
    1787323: (2, (2, 3, 37, 83, 97)),
    1842293: (2, (2, 2, 43, 10711)),
    1869169: (29, (2, 2, 2, 2, 3, 7, 5563)),
    1869947: (2, (2, 13, 23, 53, 59)),
    1894727: (5, (2, 59, 16057)),
    1930603: (2, (2, 3, 79, 4073)),
    1984057: (5, (2, 2, 2, 3, 19, 19, 229)),
    2145337: (5, (2, 2, 2, 3, 71, 1259)),
    2160463: (3, (2, 3, 17, 59, 359)),
    2190337: (5, (2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 31)),
    2241559: (6, (2, 3, 3, 11, 11321)),
    2264321: (3, (2, 2, 2, 2, 2, 2, 2, 2, 5, 29, 61)),
    2272943: (7, (2, 7, 179, 907)),
    2343527: (5, (2, 67, 17489)),
    2458601: (6, (2, 2, 2, 5, 5, 19, 647)),
    2573833: (7, (2, 2, 2, 3, 107243)),
    2580653: (2, (2, 2, 29, 22247)),
    2596991: (11, (2, 5, 11, 23609)),
    2620967: (5, (2, 41, 31963)),
    2707387: (3, (2, 3, 11, 17, 19, 127)),
    2833291: (2, (2, 3, 3, 5, 31481)),
    2870429: (3, (2, 2, 11, 89, 733)),
    3003227: (2, (2, 1501613)),
    3062747: (2, (2, 1531373)),
    3125959: (3, (2, 3, 11, 47363)),
    3230039: (7, (2, 7, 19, 12143)),
    3306529: (11, (2, 2, 2, 2, 2, 3, 3, 3, 43, 89)),
    3391987: (3, (2, 3, 13, 43487)),
    3684587: (2, (2, 1842293)),
    3722083: (5, (2, 3, 7, 13, 17, 401)),
    3878209: (14, (2, 2, 2, 2, 2, 2, 3, 3, 6733)),
    4024879: (3, (2, 3, 11, 13, 4691)),
    4445317: (2, (2, 2, 3, 3, 19, 67, 97)),
    4473289: (11, (2, 2, 2, 3, 3, 62129)),
    4611407: (5, (2, 29, 43, 43, 43)),
    4917203: (2, (2, 2458601)),
    5242169: (3, (2, 2, 2, 137, 4783)),
    5347183: (3, (2, 3, 269, 3313)),
    5542423: (5, (2, 3, 29, 53, 601)),
    5691083: (2, (2, 487, 5843)),
    6190843: (2, (2, 3, 7, 147401)),
    6298931: (2, (2, 5, 11, 173, 331)),
    6309769: (19, (2, 2, 2, 3, 283, 929)),
    6476467: (2, (2, 3, 337, 3203)),
    6719989: (2, (2, 2, 3, 11, 50909)),
    6899371: (2, (2, 3, 5, 229979)),
    6930977: (3, (2, 2, 2, 2, 2, 13, 16661)),
    6975841: (7, (2, 2, 2, 2, 2, 3, 5, 14533)),
    7116533: (2, (2, 2, 1779133)),
    7195667: (2, (2, 67, 53699)),
    7210117: (2, (2, 2, 3, 3, 37, 5413)),
    7880273: (3, (2, 2, 2, 2, 67, 7351)),
    9219787: (2, (2, 3, 1536631)),
    9778817: (3, (2, 2, 2, 2, 2, 2, 2, 241, 317)),
    10845209: (3, (2, 2, 2, 11, 251, 491)),
    11583619: (2, (2, 3, 1930603)),
    11870713: (5, (2, 2, 2, 3, 3, 3, 3, 7, 2617)),
    12714349: (2, (2, 2, 3, 367, 2887)),
    12962779: (2, (2, 3, 2160463)),
    13038743: (5, (2, 53, 123007)),
    13435379: (2, (2, 11, 610699)),
    13929737: (3, (2, 2, 2, 19, 113, 811)),
    14691563: (2, (2, 1949, 3769)),
    15708769: (7, (2, 2, 2, 2, 2, 3, 163633)),
    15835271: (11, (2, 5, 11, 11, 23, 569)),
    17069873: (3, (2, 2, 2, 2, 1066867)),
    18980293: (2, (2, 2, 3, 47, 73, 461)),
    19066363: (7, (2, 3, 7, 453961)),
    19544309: (2, (2, 2, 7, 101, 6911)),
    20094461: (2, (2, 2, 5, 1004723)),
    22107523: (3, (2, 3, 3684587)),
    24062833: (5, (2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 2063)),
    26544389: (2, (2, 2, 13, 457, 1117)),
    28766401: (14, (2, 2, 2, 2, 2, 2, 3, 5, 5, 13, 461)),
    29099303: (5, (2, 83, 307, 571)),
    30203689: (11, (2, 2, 2, 3, 1258487)),
    30511697: (3, (2, 2, 2, 2, 79, 101, 239)),
    31300463: (5, (2, 83, 157, 1201)),
    32399053: (2, (2, 2, 3, 7, 61, 6323)),
    32637103: (5, (2, 3, 337, 16141)),
    32692633: (10, (2, 2, 2, 3, 7, 17, 11447)),
    34206791: (11, (2, 5, 83, 41213)),
    38631847: (5, (2, 3, 11, 683, 857)),
    39088619: (2, (2, 19544309)),
    44502607: (5, (2, 3, 3, 67, 36901)),
    45815729: (3, (2, 2, 2, 2, 7, 409069)),
    48282161: (3, (2, 2, 2, 2, 5, 47, 12841)),
    49157711: (7, (2, 5, 7, 17, 101, 409)),
    51637123: (5, (2, 3, 3, 3, 41, 83, 281)),
    51851117: (2, (2, 2, 12962779)),
    53498057: (3, (2, 2, 2, 193, 34649)),
    57395033: (3, (2, 2, 2, 89, 80611)),
    58914029: (2, (2, 2, 331, 44497)),
    62430611: (2, (2, 5, 11, 389, 1459)),
    67210421: (2, (2, 2, 5, 349, 9629)),
    68539483: (3, (2, 3, 3, 11, 11, 31469)),
    71433671: (7, (2, 5, 7, 7, 11, 29, 457)),
    75157963: (3, (2, 3, 11, 1138757)),
    76141811: (2, (2, 5, 17, 447893)),
    88222691: (2, (2, 5, 17, 73, 7109)),
    100739339: (2, (2, 7, 7195667)),
    109373113: (5, (2, 2, 2, 3, 3, 3, 506357)),
    111807629: (2, (2, 2, 19, 293, 5021)),
    113575843: (3, (2, 3, 3, 6309769)),
    120623171: (2, (2, 5, 31, 43, 9049)),
    121933307: (2, (2, 11, 5542423)),
    137780593: (5, (2, 2, 2, 2, 3, 2870429)),
    146094061: (24, (2, 2, 3, 5, 7, 137, 2539)),
    148652081: (11, (2, 2, 2, 2, 5, 17, 109303)),
    150637651: (2, (2, 3, 5, 5, 251, 4001)),
    152283623: (5, (2, 76141811)),
    162032249: (3, (2, 2, 2, 7, 1033, 2801)),
    165417737: (3, (2, 2, 2, 11, 31, 60637)),
    172598407: (5, (2, 3, 28766401)),
    172651903: (6, (2, 3, 41, 701837)),
    181879441: (11, (2, 2, 2, 2, 3, 5, 631, 1201)),
    185203873: (10, (2, 2, 2, 2, 2, 3, 3, 7, 91867)),
    185725291: (2, (2, 3, 5, 6190843)),
    195822619: (2, (2, 3, 32637103)),
    204838477: (2, (2, 2, 3, 17069873)),
    205240747: (14, (2, 3, 34206791)),
    228667843: (20, (2, 3, 3, 13, 29, 31, 1087)),
    230686501: (7, (2, 2, 3, 5, 5, 5, 11, 11, 31, 41)),
    262035589: (2, (2, 2, 3, 439, 49741)),
    271139117: (2, (2, 2, 6481, 10459)),
    271849133: (2, (2, 2, 29, 2343527)),
    272222497: (10, (2, 2, 2, 2, 2, 3, 3, 7, 13, 13, 17, 47)),
    272346643: (2, (2, 3, 3, 131, 115499)),
    273505487: (5, (2, 17, 223, 36073)),
    286700761: (11, (2, 2, 2, 3, 3, 5, 796391)),
    298777211: (2, (2, 5, 17, 79, 22247)),
    304784437: (2, (2, 2, 3, 11, 31, 211, 353)),
    310954673: (6, (2, 2, 2, 2, 7, 43, 64567)),
    338089837: (5, (2, 2, 3, 7, 4024879)),
    341070913: (5, (2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 13, 241)),
    342322399: (6, (2, 3, 3, 11, 31, 43, 1297)),
    344620919: (11, (2, 191, 337, 2677)),
    366525833: (3, (2, 2, 2, 45815729)),
    371621447: (5, (2, 7, 26544389)),
    376944307: (2, (2, 3, 19, 3306529)),
    396829061: (3, (2, 2, 5, 19, 1044287)),
    398259409: (13, (2, 2, 2, 2, 3, 17, 449, 1087)),
    401203477: (5, (2, 2, 3, 3, 3, 277, 13411)),
    426170533: (2, (2, 2, 3, 19, 1869169)),
    455671583: (5, (2, 3209, 70999)),
    553187221: (2, (2, 2, 3, 5, 9219787)),
    571469369: (3, (2, 2, 2, 71433671)),
    625846801: (7, (2, 2, 2, 2, 3, 5, 5, 521539)),
    703595143: (3, (2, 3, 3, 39088619)),
    733456307: (2, (2, 11, 349, 95527)),
    767829943: (3, (2, 3, 3, 3, 3, 3, 11, 11, 11, 1187)),
    964985369: (3, (2, 2, 2, 120623171)),
    1108061441: (3, (2, 2, 2, 2, 2, 2, 2, 2, 5, 733, 1181)),
    1283953369: (7, (2, 2, 2, 3, 53498057)),
    1524226973: (2, (2, 2, 31, 787, 15619)),
    1763611537: (5, (2, 2, 2, 2, 3, 293, 125399)),
    1809267749: (2, (2, 2, 2309, 195893)),
    1834545773: (2, (2, 2, 73, 103, 181, 337)),
    1985346371: (6, (2, 5, 7, 37, 766543)),
    2169112937: (3, (2, 2, 2, 271139117)),
    2693068739: (2, (2, 4871, 276439)),
    3732472441: (14, (2, 2, 2, 3, 3, 3, 5, 107, 32299)),
    4716640603: (2, (2, 3, 3, 262035589)),
    5135813477: (2, (2, 2, 1283953369)),
    5556116191: (12, (2, 3, 5, 185203873)),
    6044083603: (3, (2, 3, 5233, 192499)),
    7036130401: (7, (2, 2, 2, 2, 2, 3, 5, 5, 13, 61, 3697)),
    7089458141: (2, (2, 2, 5, 1481, 239347)),
    7470580937: (5, (2, 2, 2, 7, 13, 67, 103, 1487)),
    7553609731: (2, (2, 3, 3, 5, 31, 2707387)),
    8109243091: (2, (2, 3, 3, 5, 13, 6930977)),
    9137017381: (2, (2, 2, 3, 5, 152283623)),
    10286301869: (2, (2, 2, 23, 111807629)),
    10758259907: (2, (2, 17, 167, 1894727)),
    15228748819: (2, (2, 3, 3, 3, 17, 41, 311, 1301)),
    21680362673: (3, (2, 2, 2, 2, 23, 58914029)),
    24146697349: (2, (2, 2, 3, 3, 3, 73, 3062747)),
    28375345963: (2, (2, 3, 3, 23, 68539483)),
    31355975513: (3, (2, 2, 2, 60103, 65213)),
    31558801919: (7, (2, 7, 7, 43, 107, 69991)),
    33172238731: (2, (2, 3, 5, 71, 661, 23561)),
    41027974357: (5, (2, 2, 3, 23, 148652081)),
    50237569433: (3, (2, 2, 2, 47, 61, 2190337)),
    52735930421: (2, (2, 2, 5, 23, 4967, 23081)),
    53734431271: (17, (2, 3, 5, 13, 137780593)),
    72083435563: (2, (2, 3, 3, 2389, 1676281)),
    92954738699: (2, (2, 31, 79, 131, 277, 523)),
    122483668981: (2, (2, 2, 3, 5, 2237, 912559)),
    164466312859: (2, (2, 3, 3, 9137017381)),
    208201803451: (10, (2, 3, 5, 5, 15131, 91733)),
    208473941891: (2, (2, 5, 23, 41, 22107523)),
    221146338341: (2, (2, 2, 5, 823, 13435379)),
    229535700929: (3, (2, 2, 2, 2, 2, 2, 67, 457, 117133)),
    248806360219: (7, (2, 3, 13, 857, 3722083)),
    316719460691: (6, (2, 5, 359, 88222691)),
    408478994557: (6, (2, 2, 3, 233, 146094061)),
    416947883783: (5, (2, 208473941891)),
    436686300821: (2, (2, 2, 5, 7, 11, 17, 1049, 15901)),
    510261355711: (12, (2, 3, 3, 3, 3, 3, 3, 5, 67, 1044697)),
    995225440877: (2, (2, 2, 248806360219)),
    1479210872719: (3, (2, 3, 7541, 32692633)),
    1590994530431: (11, (2, 5, 181, 15361, 57223)),
    1633915978229: (2, (2, 2, 408478994557)),
    1814115338729: (3, (2, 2, 2, 7, 11, 17, 911, 190159)),
    2377794077881: (7, (2, 2, 2, 3, 5, 13, 1524226973)),
    2586891205441: (19, (2, 2, 2, 2, 2, 2, 3, 3, 5, 5167, 173839)),
    2653573104053: (5, (2, 2, 13, 107, 463, 1030061)),
    2694640717583: (10, (2, 11, 122483668981)),
    3061568134267: (2, (2, 3, 510261355711)),
    3076634780939: (2, (2, 23, 347, 3803, 50683)),
    3765984725729: (3, (2, 2, 2, 2, 2, 23, 19309, 264997)),
    3897662621197: (6, (2, 2, 3, 43, 7553609731)),
    4088132986423: (3, (2, 3, 17, 101, 396829061)),
    4743023418739: (3, (2, 3, 3, 11, 41, 227, 2573833)),
    5840803555973: (2, (2, 2, 7, 11, 113, 1301, 128993)),
    8811803995493: (2, (2, 2, 2053, 2731, 392911)),
    9700275589219: (2, (2, 3, 3, 207511, 2596991)),
    10372970878873: (10, (2, 2, 2, 3, 7, 23, 43, 62430611)),
    10511242028113: (5, (2, 2, 2, 2, 3, 7, 154067, 203051)),
    11460986697323: (2, (2, 293, 641, 30511697)),
    14910255505463: (5, (2, 37, 43, 1499, 3125959)),
    15385617385799: (11, (2, 11, 22343, 31300463)),
    21997442064041: (3, (2, 2, 2, 5, 53, 103, 100739339)),
    23659604573027: (2, (2, 34327, 344620919)),
    26219379571639: (3, (2, 3, 11, 1069, 371621447)),
    27194701745221: (2, (2, 2, 3, 5, 37, 41, 298777211)),
    40493587083451: (3, (2, 3, 5, 5, 41, 61, 1481, 72883)),
    42422288133179: (2, (2, 47, 10141, 44502607)),
    53275728700163: (2, (2, 61, 436686300821)),
    54707499439583: (7, (2, 11, 11, 727, 310954673)),
    65873477169077: (2, (2, 2, 1601, 10286301869)),
    83734279367957: (2, (2, 2, 7, 7, 71, 19463, 309157)),
    105159032138879: (11, (2, 17, 109, 28375345963)),
    118568958463099: (2, (2, 3, 3, 11, 13, 3623, 12714349)),
    161220676773683: (2, (2, 23, 83, 859, 49157711)),
    165110298427829: (2, (2, 2, 13, 490267, 6476467)),
    200552112431113: (5, (2, 2, 2, 3, 13, 3461, 185725291)),
    389982049812359: (7, (2, 37, 17291, 304784437)),
    403130107871791: (12, (2, 3, 5, 13, 5987, 172651903)),
    530531157733337: (3, (2, 2, 2, 59, 4129, 272222497)),
    622483260900089: (3, (2, 2, 2, 7, 48611, 228667843)),
    668568322491737: (3, (2, 2, 2, 211, 390353, 1014649)),
    711547163584723: (2, (2, 3, 3, 3, 3, 107, 151, 271849133)),
    779964099624719: (7, (2, 389982049812359)),
    834229509367679: (17, (2, 29, 619, 10223, 2272943)),
    1797608015080573: (2, (2, 2, 3, 17, 8811803995493)),
    2475610425004637: (2, (2, 2, 87299, 7089458141)),
    2983440807209129: (3, (2, 2, 2, 7, 53275728700163)),
    3889785194849699: (2, (2, 103, 229, 7603, 10845209)),
    4555435691137301: (3, (2, 2, 5, 5, 83, 1871, 2741, 107021)),
    5571260339069123: (2, (2, 991, 23053, 121933307)),
    8536965009343129: (11, (2, 2, 2, 3, 3, 118568958463099)),
    10010754112412149: (6, (2, 2, 3, 834229509367679)),
    11204698696201603: (2, (2, 3, 3, 622483260900089)),
    86030150647808723: (2, (2, 1984057, 21680362673)),
    101980070156752327: (3, (2, 3, 3, 7, 7, 11, 10511242028113)),
    354505804486910359: (3, (2, 3, 172598407, 342322399)),
    379673086715076857: (3, (2, 2, 2, 13, 19, 47, 4088132986423)),
    422399598208220609: (3, (2, 2, 2, 2, 2, 2, 1481, 565519, 7880273)),
    427317914344098461: (2, (2, 2, 5, 53, 403130107871791)),
    877427191973705033: (3, (2, 2, 2, 11, 8539, 237467, 4917203)),
    1502244187822760101: (7, (2, 2, 3, 5, 5, 677, 110051, 67210421)),
    2828607080130904109: (3, (2, 2, 17, 31, 61, 21997442064041)),
    2858501877867219757: (2, (2, 2, 3, 449, 530531157733337)),
    3838229565185186071: (3, (2, 3, 5, 163, 227, 239, 691, 3371, 6211)),
    21059090004731980259: (2, (2, 23, 2377, 106451, 1809267749)),
    25015954760702807287: (7, (2, 3, 7, 11, 11, 11, 11583619, 38631847)),
    104042039218143832513: (10, (2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 7, 17, 59, 151, 3947, 685177)),
    155793676624120144349: (2, (2, 2, 17, 19, 31, 3889785194849699)),
    2097225287636797286257: (5, (2, 2, 2, 2, 3, 17, 641, 120871, 33172238731)),
    5031519749754724405733: (2, (2, 2, 7, 29, 2503, 2475610425004637)),
    5937342121150688456683: (2, (2, 3, 31355975513, 31558801919)),
    13563798443928464012129: (3, (2, 2, 2, 2, 2, 29, 166561, 582541, 150637651)),
    17594895014194219991131: (3, (2, 3, 5, 71, 767829943, 10758259907)),
    20079346522635074960849: (3, (2, 2, 2, 2, 1487, 9391, 50957, 1763611537)),
    23257601609477274936851: (2, (2, 5, 5, 1009, 10867, 42422288133179)),
    90089502147552924834409: (13, (2, 2, 2, 3, 3, 79, 669433, 23659604573027)),
    459792776846336941831519: (6, (2, 3, 3, 739, 2801, 17891, 728771, 946469)),
    662721474914739490290167: (5, (2, 7, 286700761, 165110298427829)),
    1436007142035497990082541: (2, (2, 2, 3, 5, 13, 13, 373, 379673086715076857)),
    2554185321778947255460153: (10, (2, 2, 2, 3, 3, 7, 13, 885359, 2145337, 205240747)),
    4644908475331712101045099: (3, (2, 3, 7, 165417737, 668568322491737)),
    5511643004552460592219289: (3, (2, 2, 2, 1861, 5135813477, 72083435563)),
    6756616528763555082202603: (2, (2, 3, 7, 1869947, 86030150647808723)),
    8397820353749101934266381: (2, (2, 2, 3, 5, 15313, 3391987, 2694640717583)),
    13831438216391380620404909: (2, (2, 2, 7, 7, 11, 15013, 427317914344098461)),
    14989449990553614469609211: (2, (2, 5, 11, 23, 101, 19066363, 3076634780939)),
    43937928659073164866512049: (22, (2, 2, 2, 2, 3, 3, 31, 653, 2580653, 5840803555973)),
    60814672239640570158642883: (2, (2, 3, 7, 19, 83, 1213, 50767, 14910255505463)),
    95645785497679756092468119: (11, (2, 1493, 492731, 162032249, 401203477)),
    241313725557922312758624523: (3, (2, 3, 1279, 11117, 2828607080130904109)),
    273199594187774466981718577: (3, (2, 2, 2, 2, 11, 643, 1607, 1502244187822760101)),
    729776066875686841903714597: (5, (2, 2, 3, 60814672239640570158642883)),
    880043374883888906665527367: (5, (2, 3, 11, 29, 459792776846336941831519)),
    1816452749725726515619478467: (2, (2, 3, 19267, 154079, 101980070156752327)),
    54307099247939069114132046929: (3, (2, 2, 2, 2, 151, 227, 25799, 3838229565185186071)),
    151741631793534765187141574641: (7, (2, 2, 2, 2, 3, 3, 3, 5, 19, 41, 43, 2097225287636797286257)),
    153127547229796669759801761859: (2, (2, 3, 29, 880043374883888906665527367)),
    606922674552735083516425623487: (7, (2, 3, 7, 29, 347, 1436007142035497990082541)),
    1013110476177526594390456316611: (2, (2, 3, 5, 97, 191, 307, 5937342121150688456683)),
    4196906977698522759731714678509: (2, (2, 2, 3, 17, 4473289, 113575843, 40493587083451)),
    5572961543154986107754107512281: (3, (2, 2, 2, 5, 5691083, 9778817, 48282161, 51851117)),
    12170675999439941803336138697917: (2, (2, 2, 3, 19, 29, 2586891205441, 711547163584723)),
    236527548125118163413802426066073: (3, (2, 2, 2, 13, 733, 3323, 109373113, 8536965009343129)),
    3109779682290022645764686484670774840153: (10, (2, 2, 2, 3, 5571260339069123, 23257601609477274936851)),
    82079135224085881528302570263595656958469: (2, (2, 2, 3, 41, 45307, 5556116191, 662721474914739490290167)),
}


def hall_certified():
    proven = {n for n in range(2, 1001) if all(n % j for j in range(2, hall_isqrt(n)+1))}
    for p, (w, factors) in sorted(hall_primes.items()):
        hall_check(p > 1000 and set(factors) <= proven and hall_prod(factors) == p-1,
                   'Lucas dependencies')
        hall_check(pow(w, p-1, p) == 1 and all(pow(w, (p-1)//q, p) != 1 for q in set(factors)),
                   'Lucas order')
        proven.add(p)
    return proven


def hall_observation(row, proven):
    x, d, fx, fy, fd = row
    y = (hall_isqrt(4*x**3)+1)//2
    hall_check(0 < d*d < x and x**3-y*y == d, 'record gap')
    hall_check(set(fx+fy+fd) <= proven and (hall_prod(fx), hall_prod(fy), hall_prod(fd)) ==
               (x, y, abs(d)), 'record factors')
    return x, y, set(fx+fy+fd)


def hall_small_primes(n):
    p = 2
    factors = set()
    while p*p <= n:
        if n % p == 0:
            factors.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.add(n)
    return factors


def hall_val(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def hall_ceil(a, b):
    return -(-a//b)


def hall_nth(n, k):
    # Floor kth root, integer bisection.
    lo, hi = 0, 1 << hall_ceil(n.bit_length(), k)
    while hi-lo > 1:
        z = (lo+hi)//2
        if z**k <= n:
            lo = z
        else:
            hi = z
    return lo


def hall_normal(x, y, s=3, t=2):
    u, v = x**s, y**t
    g = hall_gcd(u, v)
    return min(u, v)//g, abs(u-v)//g, max(u, v)//g


def hall_loss(x, y, s, t, m, ps, omit=''):
    X, d, g = max(x**s, y**t), abs(x**s-y**t), hall_gcd(x**s, y**t)
    a, b, c = hall_normal(x, y, s, t)
    hall_check(a+b == c and b > 0 and hall_gcd(a,b) == 1, 'normalization')
    R = hall_prod(p for p in ps if a*b*c % p == 0)
    L = hall_lcm(x,y)
    W = hall_prod(p for p in ps if L%p == 0)
    Z = hall_prod(p for p in ps if b%p == 0)
    B = hall_prod(p for p in ps if s*hall_val(x,p) == t*hall_val(y,p) > 0)
    U = hall_F(x*y*b, R)
    hall_check(R*B == W*Z and U == hall_gcd(x,y)*(L//W)*B*(b//Z) and
               U.denominator == 1 and U >= hall_gcd(x,y), 'support')
    V = hall_F(X**(s+t), (x*y)**(s*t))
    hall_check(V > 1 and V == hall_F(c,a)**(s if x**s > y**t else t), 'shape')
    N = s*t
    j = N*m-(s+t)*(m+1)
    hall_check(j >= 0, 'index')
    lossless = hall_F(c**m, R**(m+1))
    H = hall_F(X**j * g**N, d**(N*(m+1)))
    LHS = H * (1 if omit=='U' else U**(N*(m+1))) * (1 if omit=='V' else V**(m+1))
    hall_check(LHS == lossless**N, 'reversibility')
    hall_check(H*hall_gcd(x,y)**(N*(m+1)) <= H*U**(N*(m+1)) < LHS, 'gcd gain')
    # Test both directions on the boundary K^m and either side.
    for Km in (lossless/2, lossless, 2*lossless):
        hall_check((c**m <= Km * R**(m+1)) == (LHS <= Km**N), 'powered iff')
    # Coprime exponent sections and exact weighted descent.
    if hall_gcd(s,t) == 1:
        for A,C in ((a,c),(c,a)):
            # x0^s/y0^t = A/C using positive integral lifts.
            i = next(i for i in range(1,t+1) if (s*i-1)%t == 0)
            h = (s*i-1)//t
            x0, y0 = A**i*C**(t-i), A**h*C**(s-h)
            hall_check(x0**s*C == y0**t*A and hall_normal(x0,y0,s,t) == (a,b,c),
                       'two sections')
            if x**s*C == y**t*A:
                u,v = hall_F(x,x0),hall_F(y,y0)
                # i*s-h*t=1, so lambda = v^i/u^h.
                w = v**i/u**h
                hall_check(w**t == u and w**s == v, 'weighted fiber')
    return lossless, (X, d, g, R, U, V)


def hall_bound(e, s, t, m):
    if e == 0:
        return 0
    ell, gamma = hall_lcm(s,t), hall_F(m,m+1)
    theta = gamma - hall_F(s+t,s*t)
    k,r0 = divmod(e-1,ell)
    r = r0+1
    candidates = [1]
    if r == ell:
        candidates.append(theta*ell)
    elif r%s == 0 or r%t == 0:
        candidates.append(1+gamma*r-hall_ceil(r,s)-hall_ceil(r,t))
    return k*ell*theta+max(candidates)


def hall_local(e, u, v, s, t, m):
    f = min(s*u,t*v)
    if (s*u != t*v and e != f) or f > e:
        return None
    return hall_F(m*f,m+1)+int(s*u != t*v)+int(e > f)-u-v


def hall_envelopes():
    count = 0
    for s,t in ((3,2),(2,3),(5,2),(3,4),(4,6),(6,6)):
        for m in (5,6,13):
            ell = hall_lcm(s,t)
            for e in range(1,2*ell+3):
                vals = [hall_local(e,u,v,s,t,m)
                        for u in range(e//s+3) for v in range(e//t+3)]
                best = max(val for val in vals if val is not None)
                hall_check(best == hall_bound(e,s,t,m) <= e, 'Pillai local envelope')
                if s*t == 6:
                    hall_check(best == 1+hall_F((m-5)*((e-1)//6),m+1), 'sixth power')
                count += 1
    return count


def hall_mordell(x, y, ps, m, data):
    X, d, g, R, U, V = data
    v = {p: hall_val(d,p) for p in ps if d%p == 0}
    radical = hall_prod(v)
    J = hall_prod(p**((e-1)//6) for p,e in v.items())
    hall_check(d%(radical*J**6) == 0 and all(d%(radical*(J*p)**6) for p in v),
               'maximal divisor')
    exps = {p: hall_local(v.get(p,0),hall_val(x,p),hall_val(y,p),3,2,m) for p in ps}
    hall_check(all(j is not None and j <= hall_bound(v.get(p,0),3,2,m)
                   for p,j in exps.items()), 'local valuation')
    Q = g**m*hall_F(R,x*y)**(m+1)
    hall_check(Q == hall_prod(hall_F(p)**int(j*(m+1)) for p,j in exps.items()) and
               Q == hall_F(d,U)**(m+1)/g, 'gap product')
    cap = radical**(m+1)*J**(m-5)
    hall_check(Q <= cap <= d**(m+1), 'Mordell envelope')
    a,b,c = hall_normal(x,y)
    hall_check(X**(m-5)*V**(m+1) == (hall_F(c**m,R**(m+1))*Q)**6, 'height inversion')


# Independent exact enclosure of logarithms in units of 2^-80. For 1<=a/b<=2
# the odd-series tail is bounded using the ratio (a-b)^2/(a+b)^2 <= 1/9.
hall_scale = 2**80


def hall_log_base(a,b):
    hall_check(b <= a <= 2*b, 'log domain')
    y, z = a-b, a+b
    u, v = y,z
    lo = 0
    for j in range(1,41,2):
        lo += (2*hall_scale*u)//(j*v)
        u *= y*y
        v *= z*z
    return lo, lo+20+hall_ceil(9*hall_scale*u,4*41*v)


def hall_log(n):
    i = n.bit_length()-1
    lo,hi = hall_log_base(n,1<<i)
    a,b = hall_log_base(2,1)
    return i*a+lo, i*b+hi


def hall_threshold(l,r,A):
    z, D = 2**l, 3200*l+6900
    M = 2*D+11799
    B = 2*(z+1)*A*M + 2
    G = 211815584*25*(15*r+18)*(z+1)
    hall_check(l >= 6 and r >= 2 and 0 < A and r <= B-2, 'projective domain')
    # Y=ceil(sqrt(2*B^(2*z+4)+2)) >= B^4. Sufficient size/pole tests.
    hall_check(max(256*(z+1),15*r+18,A*D*r+(r+z)) <= B**4 and
               A*(D*r+(r+1)*M)+(r+z) <= B**8 and
               6464*25*(15*r+18)*(z+1) <= G and 2*hall_scale <= B**4,
               'atlas range')
    lo,hi = hall_log(B)
    a,b = hall_log_base(2,1)
    return (G-2)*((z+2)*lo + a//2), (G-2)*((z+2)*hi + hall_ceil(b,2)+1)


def hall_lines(l,r,A):
    z, D = 2**l, 3200*l+6900
    C = A*D*(r-2)+(r+z)*(r-1)
    F = 3*A*D*(r-2)-A*(2*D+11799)*r-3*(r+z)-r
    L = (3*A*D+r+z)*r
    return C,F,L


def hall_optimum(n):
    # Monotone exclusions for the two unbounded loops. For fixed l,r the
    # least admissible A minimizes Y. Every retained log interval is rigorous.
    t = n+2
    best, second, count = None, None, 0
    l = 6
    log2lo = hall_log_base(2,1)[0]
    while True:
        z,D = 2**l,3200*l+6900
        q = D-11799*t
        if q <= 0:
            l += 1
            continue
        unit = 2*(z+1)*(2*D+11799)
        lower = (z+2)*((unit+2).bit_length()-1)*log2lo
        degree = 211815584*25*(z+1)
        if best and (degree*48-2)*lower >= best[0]:
            break
        r = (2*D*(2*t+1))//q + 1
        while best is None or (degree*(15*r+18)-2)*lower < best[0]:
            denominator = q*r-2*D*(2*t+1)
            numerator = (r+z)*((t-1)*r+(2*t+1))+r*t
            A = max(hall_ceil(r,unit), numerator//denominator+1)
            C,F,L = hall_lines(l,r,A)
            hall_check(0 < t*F-(t-1)*C == A*denominator-numerator and
                       t*L <= (unit*A+2)**4, 'surplus')
            lo,hi = hall_threshold(l,r,A)
            current = hi,lo,l,r,A
            if best is None or current < best:
                current, best = best, current
            if current is not None:
                second = current[1] if second is None else min(second,current[1])
            count += 1
            r += 1
        l += 1
    hall_check(second > best[0], 'unique minimum')
    return best,count


def hall_projective(n,best,expected):
    hi,lo,l,r,A = best
    E, params, delta, intercept = expected
    t = n+2
    a,b = hall_log_base(2,1)
    hall_check((l,r,A) == params and (1<<(E-1))*b < lo <= hi < (1<<E)*a, 'Hall exponent')
    c,f,L = hall_lines(l,r,A)
    cp,fp,Lp = hall_lines(l,r,A-1)
    tau = hall_F(t-1,t)
    hall_check(hall_F(fp,cp) < tau < hall_F(f,c) and
               0 < delta == 1-hall_F(fp,cp)/tau and
               intercept == hall_F(Lp,cp)/tau, 'Hall constant')
    prior_hi = hall_threshold(l,r,A-1)[1]
    hall_check(prior_hi + 48*b < lo and lo > 48*b and
               hall_F(1,2**48) < delta and 0 < intercept < 4 and
               delta+hall_F(5,2**48) < hall_F(1,10**(8 if n==4 else 11)),
               'predecessor interpolation')
    # The affine identity in h, log R and the unit error (bound log 2 by 1).
    for h,R,w in ((1,0,0),(0,1,0),(0,0,1),(101,73,1)):
        D, z = 3200*l+6900, 2**l
        for a0 in (A,A-1):
            ci,fi,li = hall_lines(l,r,a0)
            raw = (a0*D*((r-2)*(3*h-R)-3*r*w) -
                   (r+z)*((r-1)*R+3*h+r*w) - r*(a0*(2*D+11799)+1)*h)
            hall_check(raw == fi*h-ci*R-li*w, 'affine surplus')


def hall_charts():
    total = 0
    for r in (2,3,4,5,7,13,598,2319):
        for e in range(1,4*r+8):
            j = hall_ceil(e,r)
            k,rem = divmod(e,j)
            hall_check(1 <= k <= r and 0 <= rem <= j-1 and
                       r*(e-1-(k-1)*j) <= 2*r*(j-1) <= 2*(e-1), 'finite chart')
            total += 1
    for a in range(1,16):
        for b in range(a,32):
            if hall_gcd(a,b) != 1:
                continue
            c = a+b
            ps = hall_small_primes(a*b*c)
            R = hall_prod(ps)
            for r in (2,3,4,5,11):
                P = hall_prod(p**hall_ceil(hall_val(a*b*c,p),r) for p in ps)
                j = hall_nth((P**r*c)//a,r)
                N = 1+((j-1)//R)*R
                if N**r*a < P**r*c:
                    N += R
                hall_check(hall_gcd(N,P) == 1 and (N-R)**r*a < P**r*c <= N**r*a <= (2*P)**r*c,
                           'auxiliary denominator')
                k = max(i for i in range(r+1) if a*N**i <= c*P**i)
                hall_check(a*N**k <= c*P**k and a*N**(k+1) > c*P**(k+1), 'real chart')
                hall_check(P**r <= R**(r-1)*a*b*c and N**r <= 2**r*R**(r-1)*b*c*c,
                           'chart height')
                total += 1
    return total


def hall_source(n):
    # Integer minimization in the prior projective packet.
    l, best = 6, None
    t = n+2
    while best is None or l < best[0]:
        z,D = 2**l,3200*l+6900
        if D > 11799*t:
            r = hall_ceil(8*D*t,D-11799*t)
            A = hall_ceil((20*(r+z)+1)*r,D)
            b = (2*(z+1)*A*(2*D+11799)+1).bit_length()
            cost = 211815584*25*(15*r+18)*(z+1)*(1+(z+2)*b)
            row = (cost-1).bit_length(),cost,l,r,b
            best = row if best is None else min(best,row)
        l += 1
    return best


def hall_majorant(q):
    e_lo = sum(hall_F(1,hall_factorial(i)) for i in range(33))
    bound = e_lo + hall_F(34,33*hall_factorial(33))
    hall_check(q == bound and q**128 < 2**185, 'rational majorant')


def hall_danilov():
    # A degree <= 6 identity checked at seven distinct integers.
    for u in range(-3,4):
        hall_check((u*u-6*u+4)**3-(u*u+1)*(u*u-9*u+19)**2 == 27*(2*u-11),
                   'Danilov polynomial')
    hall_check(729*(2*682+11)**2 < 3125*(682**2-6*682) and
               729*100*(2*682-11)**2 > 81*3125*(682**2+6*682+4), 'Pell bounds')
    a,b = 682**2+125*61**2, 2*682*61
    hall_check(a*a-125*b*b == 1 and a%125 == 124, 'Pell unit')
    u,v = -682,-61
    for j in range(32):
        x = (u*u-6*u+4)//5
        y = abs(v*(u*u-9*u+19))
        d = 27*(2*u-11)//125
        hall_check(u*u+1 == 125*v*v and u%125 == 68 and d == x**3-y*y and
                   81*x < 100*d*d < 100*x and (2*d)**6 > max(x**3,y*y),
                   'Pell sequence')
        if j < 3:
            hall_check(any(x == row[0] and d == row[1] for row in hall_cases),
                       'Pell corpus overlap')
        u,v = -a*u-125*b*v,-b*u-a*v


def hall_coefficients():
    for P,Q,s,t in ((2,5,3,2),(16,81,5,2),(3,7,2,3),(4,6,4,6)):
        m,N = 6,s*t
        j = N*m-(s+t)*(m+1)
        W = hall_prod(hall_small_primes(P*Q))
        for x in range(-5,6):
            for y in range(-5,6):
                S,T = P*x**s,Q*y**t
                X,d = max(abs(S),abs(T)),abs(S-T)
                if d == 0:
                    continue
                if S*T <= 0:
                    hall_check(d >= X >= 1 and d**(N*(m+1)) >= X**j, 'sign boundary')
                    continue
                g = hall_gcd(S,T)
                a,b,c = min(abs(S),abs(T))//g,d//g,X//g
                R = hall_prod(hall_small_primes(a*b*c))
                U = hall_F(W*abs(x*y)*b,R)
                V = hall_F(X**(s+t),abs(S)**t*abs(T)**s)
                C = hall_F(P**t*Q**s,W**N)
                L = hall_F(X**j*g**N,d**(N*(m+1)))*(U**N*V*C)**(m+1)
                hall_check(U.denominator == 1 and U >= hall_gcd(x,y) and V > 1 and
                           L == hall_F(c**m,R**(m+1))**N, 'Pillai coefficients')
                if hall_gcd(s,t) == 1:
                    i = next(i for i in range(1,t+1) if (s*i-1)%t == 0)
                    h = (s*i-1)//t
                    for A,B in ((a,c),(c,a)):
                        u,v = A*Q,B*P
                        x0,y0 = u**i*v**(t-i),u**h*v**(s-h)
                        hall_check(P*x0**s*B == Q*y0**t*A, 'Pillai lifted coefficients')


def hall_run():
    hall_danilov()
    hall_coefficients()
    expected = {
        4:(94,(21,598,125021),hall_F(6513,4602154690625),hall_F(5318668212,1472689501)),
        5:(102,(24,2319,4163722),hall_F(557,323008553313212),hall_F(1131469452115597,323008553313212))
    }
    q = (sum(hall_F(1,hall_factorial(i)) for i in range(34)) +
         hall_F(1,33*hall_factorial(33)))
    hall_majorant(q)
    hall_check(hall_source(4) == (95,22202300493830942919350164800,21,1076,59) and
               hall_source(5)[0] == 103 and [23*n//2+84 for n in (4,5)] == [130,141],
               'prior constants')
    opts = {n:hall_optimum(n) for n in expected}
    for n,(best,count) in opts.items():
        hall_projective(n,best,expected[n])
    proven = hall_certified()
    hall_check(len(hall_cases) == len({row[0] for row in hall_cases}) == 54 and
               sum(x < 10**18 for x,*_ in hall_cases) == 26 and
               sum(x <= 10**29 for x,*_ in hall_cases) == 44, 'corpus')
    ordered = sorted(hall_cases, key=lambda row: hall_F(row[1]**2,row[0]))
    hall_check([row[0] for row in ordered[:4]] == [
        5853886516781223,664947779818324205678136,162921297743817207342396140787,
        77148032713960680268604], 'record order')
    slack = []
    for row in hall_cases:
        x,y,ps = hall_observation(row,proven)
        for m in (5,6,11,37):
            ratio, data = hall_loss(x,y,3,2,m,ps)
            hall_mordell(x,y,ps,m,data)
            # The factor multiplying K^(6m) in the exact powered slack.
            coefficient = ratio**(-6)
            hall_check(coefficient > hall_F(1,2**(6*m*1024)) and
                       data[0].bit_length() < 1024, 'record slack')
            if m == 6:
                slack.append((coefficient,x))
                if x == 5853886516781223:
                    X,d,g,R,U,V = data
                    hall_check((y,d,g,R,U) == (447884928428402042307918,1641843,27,
                               2530684816802577035042938259636540748911502,63) and
                               hall_F(d*d,x) == hall_F(898549478883,1951295505593741),
                               'Elkies record')
    small = 0
    for s,t in ((3,2),(2,3),(4,3),(2,5),(4,6)):
        for x in range(1,14):
            for y in range(1,14):
                d = abs(x**s-y**t)
                if d:
                    ps = hall_small_primes(x*y*d)
                    hall_loss(x,y,s,t,6,ps)
                    small += 1
    for a in range(1,30):
        for b in range(1,30):
            if hall_gcd(a,b) == 1:
                c = a+b
                for y in (a*a*c,a*c*c):
                    hall_check(hall_normal(a*c,y) == (a,b,c), 'Hall section')
    for x,y,drop in ((2,3,'V'),(8,24,'U')):
        loss,(X,d,g,R,U,V) = hall_loss(x,y,3,2,5,{2,3})
        test = hall_F(g**6,d**36)*(U**36 if drop == 'V' else V**6)
        hall_check(test <= 1 < loss**6 and loss == hall_F(9**5,6**6), 'dropped losses')
    env = hall_envelopes()
    charts = hall_charts()
    E,params,delta,intercept = expected[5]
    mutations = (
        ('Hall constant',lambda: hall_projective(5,opts[5][0],(E,params,delta*2,intercept))),
        ('Hall exponent',lambda: hall_projective(5,opts[5][0],(E-1,params,delta,intercept))),
        ('rational majorant',lambda: hall_majorant(q-hall_F(1,hall_factorial(33)))),
        ('reversibility',lambda: hall_loss(2,3,3,2,5,{2,3},'V')),
        ('reversibility',lambda: hall_loss(8,24,3,2,5,{2,3},'U')),
        ('record gap',lambda: hall_observation((ordered[0][0],-ordered[0][1],*ordered[0][2:]),proven)),
        ('record factors',lambda: hall_observation((*ordered[0][:4],ordered[0][4][1:]),proven))
    )
    for tag,attack in mutations:
        try:
            attack()
        except hall_Failure as exc:
            hall_check(str(exc) == tag, 'wrong mutation rejection')
        else:
            raise hall_Failure('mutation survived: '+tag)
    hall_check(min(slack) == (hall_F(128,243)**6,2), "minimum slack")
    print('B Hall records=54 (<10^18: 26), Pell=32, Lucas nodes=%d, small pairs=%d, local envelopes=%d' %
          (len(hall_primes),small,env))
    print('B gap record x=%d, min powered slack/K^36 at x=%d, failures=0' %
          (ordered[0][0],min(slack)[1]))
    print('B charts=%d, projective candidates n=4,5: %d,%d, E=94,102; rejected=%d/%d' %
          (charts,opts[4][1],opts[5][1],len(mutations),len(mutations)))
    return len(mutations)


# Direct tables, exact ranks, Clifford and two-party certificates.
def tensor_run():
    from fractions import Fraction as Q
    from itertools import combinations, product

    class Rejected(ValueError):
        pass

    def check(test, claim):
        if not test:
            raise Rejected("tensor " + claim)

    def identity(n):
        return [[int(i == j) for j in range(n)] for i in range(n)]

    def tr(A):
        return list(map(list, zip(*A, strict=True)))

    def scale(k, A):
        return [[k * a for a in row] for row in A]

    def add(*As):
        return [[sum(c) for c in zip(*rows, strict=True)] for rows in zip(*As, strict=True)]

    def mm(A, B):
        Bt = tr(B)
        return [[sum(x*y for x, y in zip(a, b, strict=True)) for b in Bt] for a in A]

    def rank(A):
        M = [list(map(Q, row)) for row in A]
        r = 0
        for j in range(len(M[0])):
            p = next((i for i in range(r, len(M)) if M[i][j]), None)
            if p is None:
                continue
            M[r], M[p] = M[p], M[r]
            for i in range(r+1, len(M)):
                if M[i][j]:
                    lam = M[i][j] / M[r][j]
                    M[i] = [a - lam*b for a, b in zip(M[i], M[r], strict=True)]
            r += 1
        return r

    def diag(v):
        return [[a if i == j else 0 for j in range(len(v))] for i, a in enumerate(v)]

    def block(rows):
        return [sum(subrows, []) for row in rows for subrows in zip(*row, strict=True)]

    def kron(A, B):
        return block([[scale(a, B) for a in row] for row in A])

    def skew(a):
        x, y, z = a
        return [[0, z, -y], [-z, 0, x], [y, -x, 0]]

    def outer(u, v):
        return [[x*y for y in v] for x in u]

    def oct_table(t):
        # Scalar first. Each basis product is signed XOR.
        def H(i, j):
            s = 1 if not i*j or (i, j) in ((1, 2), (2, 3), (3, 1)) else -1
            return s, i ^ j

        def entry(i, j):
            p, u = divmod(i, 4)
            q, v = divmod(j, 4)
            s, w = H(v, u) if q else H(u, v)
            if p and v:
                s = -s
            if p and q:
                s *= t
            k = (p ^ q)*4 + w
            s *= (-1)**((i == 7) + (j == 7) + (k == 7))
            return [s*int(l == k) for l in range(8)]

        return [[entry(i, j) for j in range(8)] for i in range(8)]

    O, S = oct_table(-1), oct_table(1)
    F = [[e[1:] for e in row[1:]] for row in O[1:]]
    H = [[e[:4] for e in row[:4]] for row in O[:4]]
    Fref = [[[0]*7 for j in range(7)] for i in range(7)]
    for a, b, c in [(1, 2, 3), (1, 4, 5), (1, 6, 7), (2, 4, 6),
                    (2, 7, 5), (3, 7, 4), (3, 6, 5)]:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            Fref[x-1][y-1][z-1] = 1
            Fref[y-1][x-1][z-1] = -1
    check(F == Fref, "Fano orientation")

    def assoc(T, i, j, k):
        n = len(T)
        return [sum(T[i][j][a]*T[a][k][l] - T[j][k][a]*T[i][a][l]
                    for a in range(n)) for l in range(n)]

    check(all(not any(assoc(H, *ijk)) for ijk in product(range(4), repeat=3)),
          "quaternion associativity")
    check(H[1][2][3] == -H[2][1][3] == 1, "noncommutative")
    check(all(assoc(T, 1, 2, 4) == [0]*7+[-2] for T in (O, S))
          and assoc(F, 0, 1, 3) == [0]*6+[-2], "associator")

    def delta(n):
        return [[[int(i == j == k) for k in range(n)] for j in range(n)] for i in range(n)]

    def cut_test(T, width, slices):
        n = len(T)
        output = tr([v for row in T for v in row])
        party = [[a for row in T for a in row[j]] for j in range(n)]
        check(rank(output) == n <= width and rank(party) == n <= slices, "ladder cuts")
        right = [tr([row[j] for row in T]) for j in range(n)]
        U = add(*(kron(R, [e]) for R, e in zip(right, identity(n), strict=True)))
        check(mm(identity(n), U) == output and max(map(abs, sum(U, []))) == 1, "ladder")
        return [rank(R) for R in right]

    for table in (H, F, S, O):
        size = len(table)
        check(cut_test(table, size, size) == [size-int(table is F)]*size, "slice ranks")
        check(cut_test(delta(size), size, size) == [1]*size, "delta")
    swap = [[int((x, y) == (j, i)) for i, j in product(range(2), repeat=2)]
            for x, y in product(range(2), repeat=2)]
    swap_parties = [[swap[x*2+y][i*2+j] for y, j in product(range(2), repeat=2)]
                    for x, i in product(range(2), repeat=2)]
    check(rank(swap) == rank(swap_parties) == 4, "Boolean SWAP cuts")

    # Walsh transform and four correction products, reconstructed entrywise.
    W = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
    check(mm(W, tr(W)) == scale(4, identity(4)), "Walsh")
    def h8(divisor, correction):
        for i, j, k in product(range(4), repeat=3):
            v = Q((-1 if k == 0 else 1)*sum(W[i][s]*W[j][s]*W[k][s]
                                              for s in range(4)), divisor)
            if (i, j, k) == (0, 0, 0):
                v += 2
            if (i, j, k) in ((1, 3, 2), (2, 1, 3), (3, 2, 1)):
                v -= correction
            check(v == H[i][j][k], "H8 coefficient")
    h8(4, 2)

    def left(T, v):
        return tr(add(*(scale(a, M) for a, M in zip(v, T, strict=True))))

    def polar_grid(n):
        E = identity(n)
        return E + [[u+v for u, v in zip(x, y, strict=True)] for x, y in combinations(E, 2)]

    def norm_test(T, split=False):
        n = len(T)
        for v in polar_grid(n):
            L = left(T, v)
            sharp = left(T, v[:1]+[-x for x in v[1:]])
            norm = sum(a*a*(-1 if split and i >= 4 else 1) for i, a in enumerate(v))
            check(mm(L, sharp) == mm(sharp, L) == scale(norm, identity(n)), "Clifford norm")
            if not split:
                check(tr(L) == sharp, "real compact transpose")
    norm_test(S, True)
    norm_test(O)
    norm_test(H)
    for v in polar_grid(7):
        L = left(F, v)
        check(tr(L) == scale(-1, L) and mm(L, L) == add(outer(v, v),
              scale(-sum(a*a for a in v), identity(7))), "cross product pencil")
    check([3*n-2-z for n, z in ((4, 2), (7, 4), (8, 4))] == [8, 15, 18], "pencil prices")

    # The quaternion representation separates 1,B,C,BC. Compute the block
    # coefficients themselves, not merely the numerical traces.
    I, B, C, D = (tr(row) for row in H)
    Z = scale(0, I)
    check(mm(B, C) == D == scale(-1, mm(C, B)) and
          mm(B, B) == mm(C, C) == scale(-1, I) and
          rank([sum(X, []) for X in [I, B, C, D]]) == 4, "quaternion algebra")
    K = block([[Z, C, scale(-1, B)], [scale(-1, C), Z, I], [B, scale(-1, I), Z]])

    def inverse_test(s):
        R = block([[D, C, scale(-1, B)], [scale(-1, C), D, scale(s, I)], [B, I, D]])
        check(mm(R, K) == mm(K, R) == scale(2, identity(12)), "exterior inverse")
        for u, f in zip(identity(3), (I, scale(-1, B), scale(-1, C)), strict=True):
            P = mm(R, kron(skew(u), I))
            check(add(*[[row[i:i+4] for row in P[i:i+4]] for i in (0, 4, 8)])
                  == scale(2, f), "projector trace coefficient")
        return R
    R = inverse_test(-1)
    for i, j in product(range(4), repeat=2):
        f = [I[i][j], -B[i][j], -C[i][j]]
        check([[R[4*r+i][4*s+j] for s in range(3)] for r in range(3)] ==
              add(scale(D[i][j], identity(3)), scale(-1, skew(f))), "cross contraction")
    for a in polar_grid(3):
        for f in identity(3):
            check(mm(skew(a), skew(f)) == add(outer(f, a), scale(-sum(x*y for x, y in
                  zip(a, f, strict=True)), identity(3))), "skew multiplication")
    for T in (O, S):
        I8, B8, C8, D8 = (tr(row) for row in T[:4])
        volume = mm(mm(B8, C8), D8)
        check(mm(volume, volume) == I8 and
              all(rank(add(I8, scale(sign, volume))) == 4 for sign in (-1, 1)),
              "balanced chirality")
        Z8 = scale(0, I8)
        check(rank(block([[Z8, C8, scale(-1, B8)], [scale(-1, C8), Z8, I8],
                          [B8, scale(-1, I8), Z8]])) == 24, "triple flattening")

    # Projector interpolation over four directions.
    eqs = []
    for u in polar_grid(4):
        P = add(identity(4), scale(-Q(1, sum(x*x for x in u)), outer(u, u)))
        row = [P[i][j]*(1 if i == j else 2) for i in range(4) for j in range(i, 4)]
        eqs.append(row)
        check(sum(row[j]*Q(2, 3) for j in (0, 4, 7, 9)) == 2, "forbidden scalar")
    check(rank(eqs) == 10 and rank(scale(Q(2, 3), identity(4))) == 4 > 2, "quadrics")
    # X -> (X tensor I2) direct sum (X^t tensor I2), regroup first indices.
    for rev in (False, True):
        cols = []
        for i in range(2):
            blocks = []
            for j in range(2):
                X = outer(identity(2)[i], identity(2)[j])
                A = kron(X, identity(2))
                U = scale(0, A)
                L = block([[A, U], [U, tr(A)]])
                blocks.append(L if rev else tr(L))
            cols.append(blocks)
        flat = block(cols)
        check(rank(flat) == 10, "regrouped rank")
        for sign in range(2):
            rows = [r for r in range(16) if (r//4) % 2 == sign]
            check(rank([flat[r] for r in rows]) == (2 if sign != int(rev) else 8),
                  "regrouped sector")
    # Dual conic: a zero diagonal of G^{-1} means the corresponding pair is singular.
    for a, b, c in product(range(-1, 2), repeat=3):
        G = [[1, a, b], [a, 1, c], [b, c, 1]]
        adj = [[1-c*c, b*c-a, a*c-b], [b*c-a, 1-b*b, a*b-c],
               [a*c-b, a*b-c, 1-a*a]]
        check(mm(G, adj) == scale(1+2*a*b*c-a*a-b*b-c*c, identity(3)), "Gram adjugate")
    check([N for N in range(14) if 13+N >= 10+2*(2+(N >= 2))+(N == 1) and N <= 9]
          == list(range(3, 10)), "spin arithmetic sentinel")

    # For a singular 4-subset in every deletion of a nonsingular 6-set,
    # the normalized inverse Gram has diagonal 1 and off-diagonals +/-1.
    # Change signs to make the sixth column +1. Exhaust the remaining bits.
    def connected(M):
        reached = {0}
        for _ in range(len(M)):
            reached |= {j for i in reached for j, a in enumerate(M[i]) if a}
        return len(reached) == len(M)
    kept = 0
    for signs in product((-1, 1), repeat=10):
        G = [[1]*6 for _ in range(6)]
        for (i, j), x in zip(combinations(range(5), 2), signs, strict=True):
            G[i][j] = G[j][i] = x
        if rank(G) < 6:
            continue
        kept += 1
        def complement(t):
            return [[G[i][j] - G[i][t]*G[t][j] for j in range(6) if j != t]
                    for i in range(6) if i != t]
        check(any(connected(complement(t)) for t in range(6)), "connected deletion")
    check(kept == 268, "signed Gram census")

    def tariff(den):
        # log 2 divides out. A symbolic coefficient check and a finite exact grid.
        check(den == 6**2 * (Q(1, 2)+2*(2*(Q(1, 4)**2/2)+Q(1, 2)*Q(1, 4))),
              "ramp integral")
        for n, gamma in product(range(1, 8), (Q(1, 7), Q(1, 2), Q(1))):
            rho = 6 / (gamma*n)
            check(gamma**3*rho**2/den == 8*gamma/(7*n*n), "SWAP scale")
        D0 = [[10, 15, 20], [15, 16, 15], [20, 15, 10]]
        distance = block([[[[5*abs(i-j) for j in range(3)] for i in range(3)], D0],
                          [D0, [[5*abs(i-j) for j in range(3)] for i in range(3)]]])
        check(all(distance[i][j] <= distance[i][k]+distance[k][j]
                  for i, j, k in product(range(6), repeat=3)), "price triangle")
        for i, j in product(range(2), repeat=2):
            m = D0[i][j+1]+D0[i+1][j]-D0[i][j]-D0[i+1][j+1]
            check(Q(m, min(D0[i][j], D0[i+1][j+1])) == Q(2, 5), "finite price")
    tariff(Q(63, 2))

    bad = oct_table(1)
    bad[2][4][6] *= -1
    corruptions = [
        ("ladder cuts", lambda: cut_test(H, 3, 4)),
        ("ladder cuts", lambda: cut_test(H, 4, 3)),
        ("H8 coefficient", lambda: h8(2, 2)),
        ("H8 coefficient", lambda: h8(4, 1)),
        ("Clifford norm", lambda: norm_test(bad, True)),
        ("exterior inverse", lambda: inverse_test(1)),
        ("ramp integral", lambda: tariff(Q(63))),
    ]
    for expected, trial in corruptions:
        try:
            trial()
        except Rejected as error:
            check(str(error) == "tensor " + expected, "wrong rejection")
        else:
            raise RuntimeError("tensor mutation survived " + expected)
    print("C PASS cuts=(4,4),(7,7),(8,8) H8=64 Fano=343 pencils=8,15,18"
          " exterior=24 quadrics=10 spin=10,10 SWAP=63/2 rejected=7/7", "Gram=" + str(kept) + "/1024")
    return len(corruptions)


def exact_addenda():
    # Mixed sum, ramp deficit and the sharpness family in TENSOR34.
    for n,g in product(range(1,10), (Q(1,64),Q(1,5),Q(3,8))):
        R,C = range(n+1),range(n)
        f = [min(Q(i,n),Q(1,4),1-Q(i,n)) for i in R]
        base = [[Q(1,2)+x+y for y in f] for x in f]
        w = {(i,j):min(base[i][j],base[i+1][j+1]) for i,j in product(C,repeat=2)}
        Z = sum(w.values())
        def xor(i,j):
            return sum(v for (r,s),v in w.items() if (r<i) != (s<j))/Z
        A = [[(1-2*g)*abs(f[i]-f[j])+g*Q(abs(i-j),n) for j in R] for i in R]
        D0 = [[Q(1,2)+(1-2*g)*(f[i]+f[j])+g*xor(i,j)/2 for j in R] for i in R]
        check(D0[0][n]+D0[n][0]==1+g and D0[0][0]+D0[n][n]==1, 'endpoints')
        check(max(A[0][i]+A[i][n] for i in R)<=Q(1,2) and
              max(A[i][i+1] for i in C)<=Q(1,n), 'broken paths')
        check(all(A[i][j]<=A[i][k]+A[k][j] and abs(D0[i][k]-D0[j][k])<=A[i][j]
                  <=D0[i][k]+D0[j][k] for i,j,k in product(R,repeat=3)), 'projected triangles')
        t = g/((1-2*g)*Z)
        T = n*n*t
        check(T*7>=8*g and abs(Z/n**2-Q(7,8))<=Q(4,n), 'ramp')
        E = [D0[i][0]+D0[i][n]-2*D0[0][0] for i in R]
        check(sum(E[:n]+E[1:])/n <= Q(3,4)+3*T/8, 'ramp mean')
        check(g-T/4*(2-2*g+T+2*(Q(3,4)+3*T/8)) == (1+T/2)*(g-7*T/8), 'projection constant')
        if T < Q(2,3):
            check((1-T)**2/(2*(2-T)) == Q(1,4)-3*T/8+T*T/(8*(2-T)), 'deficit')
        for i,j in product(C,repeat=2):
            d = D0[i][j+1]+D0[i+1][j]-D0[i][j]-D0[i+1][j+1]
            check(d == g*w[i,j]/Z <= t*min(D0[i][j],D0[i+1][j+1]), 'xor curvature')
            area = lambda a,b: n*(a+b)-2*a*b
            check(area(i,j)+area(i+1,j+1)==n*n-1-(n-2*i-1)*(n-2*j-1) and
                  2*D0[i][j]<=1-g+E[i]+E[j]+t*area(i,j), 'rectangle')
    # Counts of digit classes before and after the projection in the threshold proof.
    for p in (2,3,5):
        for r,t,u in product(range(4),range(4),range(4)):
            m = p**(r+u)
            full = {x*p**r % m for x in range(p**t)}
            down = {x % p**u for x in full}
            check(len(full)==p**min(t,u) and len(down)==p**min(t,max(0,u-r)), 'digit threshold')
    # Sharpness of off-diagonal precision and GL2(F2) torsion tested on all units.
    exceptional = ((1,1,0),(1,1,1),(0,1,1))
    check(det(exceptional)==-1, 'exceptional unit')
    for g in matrices(2,1):
        S,G = symdp(g)
        check(red(blockvec(mul(G,exceptional)),2)==red(blockvec(mul(exceptional,S)),2),
              'exceptional action')
    for r in range(1,19):
        m = 2*r
        x = (r,0,0)
        check(red(blockvec(theta(mv(N,x))),m)==Z4 != red(blockvec(theta(x)),m),
              'ordinary kernel')
        check(mixed(mv(D,(0,r,0)),(0,1,0)) == m, 'restricted pairing')
    check(smith(((2,0,0,0),(0,0,0,-1),(0,0,2,0),(0,-1,0,0)))==(1,1,2,2),
          'cleared wide Gram')
    check(smith(((1,0,0,0),(0,0,0,-2),(0,0,1,0),(0,-2,0,0)))==(1,1,2,2),
          'cleared narrow Gram')
    for n,expected in [(4,(83899688491829576,99813916766049494400)),
                       (5,(25036131528432918254,3091964660273519589600))]:
        l,r,A = (21,598,125021) if n==4 else (24,2319,4163722)
        z,M = 2**l, 2*(3200*l+6900)+11799
        check((2*(z+1)*A*M+2,211815584*25*(15*r+18)*(z+1))==expected,'threshold constants')
    print("Extra PASS projected grids=27 digit thresholds=192 cleared trace forms=2")


def record_table():
    # slack_root^6 times K^36 is the full powered slack at n=5.
    proven = hall_certified()
    print("x\ty\tx^3-y^2\td^2/x\tg\ta\tb\tc\tR\tU\tV\trad_d\tJ\tslack_root")
    for row in sorted(hall_cases,key=lambda r: Q(r[1]*r[1],r[0])):
        x,y,ps = hall_observation(row,proven)
        ratio, (X,d,g,R,U,V) = hall_loss(x,y,3,2,6,ps)
        a,b,c = hall_normal(x,y)
        s = [p for p in ps if d%p == 0]
        Jd = math.prod(p**((hall_val(d,p)-1)//6) for p in s)
        print(x,y,row[1],Q(d*d,x),g,a,b,c,R,U,V,math.prod(s),Jd,1/ratio,sep="\t")


def main():
    nodes = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))))
    check(not any(isinstance(n, ast.Assert) for n in nodes), "assertion found")
    check(not any(isinstance(n, ast.Constant) and isinstance(n.value,(float,complex)) for n in nodes),
          "nonexact literal")
    if sys.argv[1:] == ["--hall-table"]:
        record_table()
        return
    check(len(sys.argv) == 1, "unexpected arguments")
    print("rank2 integral Hall ladder | exact integers + Fraction | assertion nodes=0")
    track_a()
    nb = hall_run()
    nc = tensor_run()
    exact_addenda()
    check(nb == 7 and nc == 7, "mutation count")
    print("PASS | 24/24 corruptions rejected | arithmetic and finite certificates")


if __name__ == "__main__":
    main()
