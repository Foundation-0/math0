"""Exact arithmetic for divisor_tower.md, including two independent genus counts."""
from fractions import Fraction
from itertools import product
from math import gcd


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def exact(n, d):
    q, r = divmod(n, d)
    check(r == 0, ("nonintegral", n, d))
    return q


def geom(q, i):
    return exact(q**i - 1, q - 1)


def mul(x, y):
    # Binary polynomial arithmetic modulo X^4 + X + 1
    v = 0
    while y:
        if y & 1:
            v ^= x
        x <<= 1
        if x & 16:
            x ^= 19
        y >>= 1
    return v


def power(x, n):
    value = 1
    for _ in range(n):
        value = mul(value, x)
    return value


def fibres():
    field = range(16)
    for x in field:
        check(power(x,16) == x and (not x or power(x,15) == 1), ("field", x))
    omega = [x for x in field if power(x,4) != x]
    check(len(omega) == 12, "trace complement")
    for x in omega:
        den = power(x,3) ^ 1
        c = mul(power(x,4),power(den,14))
        roots = [v for v in field if power(v,4) ^ v == c]
        check(den and c and power(c,4) == c and len(roots) == 4
              and set(roots) <= set(omega), ("T2 fibre",x))
    for x in field:
        h = 1
        for alpha in omega[:11]:
            h = mul(h, x ^ alpha)
        check((h == 0) == (x in omega[:11]), ("chosen zeros", x))
        for u in field:
            y0 = 1 ^ mul(power(x,16) ^ x, u)
            check(y0 == 1 and sum((power(y,16)^y) == mul(h,y0)
                                   for y in field) == (16 if h == 0 else 0), "initial fibre")
        for y in field:
            if h == 0:
                check(mul(h,y) == 0, "repeated splitting")
        z = x
        for _ in range(4):
            z = mul(z,z) ^ z
        check(z == (power(x,16) ^ x), "four quadratic steps")
    possible = {0}
    for i in range(1,7):
        possible = {x for x in field if (power(x,2)^x) in possible}
        check(len(possible) == 2**min(i,4), ("unchanged iteration",i))
    print("GF(16) PASS 12 trace fibres, 11 selected, pure iteration saturates at 16")


def tower(q, S, s, b, k):
    # Geometric inputs: sole rational pole of order S, initial order s,
    # base genus b. The recursion below uses the local different explicitly.
    check(gcd(S,q) > 1 and gcd(s,q) == 1, "initial divisibility")
    t, g, split, cumulative = s, b, S, 0
    orders = [t]
    for i in range(1,k+1):
        t += S*q**(i-1)
        orders.append(t)
        check(t == s+S*geom(q,i) and gcd(t,q)==1, ("pole", q,i))
        # q | t*e forces full ramification. The parameter is pi^A y^B.
        check([e for e in range(1,q+1) if t*e % q == 0] == [q], ("index",q,i))
        B = (-pow(t,-1,q)) % q
        A = exact(1+t*B,q)
        check(gcd(B,q)==1 and A*q-B*t==1 and A*q-(B-1)*t==1+t, "Hilbert valuation")
        different = (q-1)*(t+1)
        if q == 16:
            # Transitivity for the four quadratic steps with the same pole.
            level_diff = 0
            for _ in range(4):
                level_diff = 2*level_diff + t+1
            check(level_diff == different, "quadratic different")
        cumulative = q*cumulative + different
        g = exact(q*(2*g-2)+different+2,2)
        split *= q
        check(2*g-2 == q**i*(2*b-2)+cumulative, "global Hurwitz")
        check(2*g+S*geom(q,i) == 2*b*q**i+(q-1)*(s-1)*geom(q,i)+S*i*q**i,
              ("genus form",q,i))
    check(split == S*q**k, "split count")
    weights = [orders[i]*q**(k-i) for i in range(1,k+1)]
    # Each restricted monomial gives one residue class modulo q^k.
    # Sum the gaps, with b additional gaps from the base in each residue.
    n = q**k
    total = sum(weights)*n*(q-1)//2
    check(2*total == sum(weights)*n*(q-1), "monomial sum")
    gap_count = b*n + exact(total - n*(n-1)//2,n)
    check(gap_count == g, ("semigroup genus", q,k))
    if n <= 4096:
        residues = {sum(a*w for a,w in zip(digits,weights)) % n
                    for digits in product(range(q), repeat=k)}
        check(len(residues)==n, ("distinct residues", q,k))
    return orders, weights, split, g


def bounds(q, k, D, dim, N, g):
    H = geom(q,dim)
    L = sum(geom(q,j) for j in range(1,dim))
    check((q-1)*L+dim == H and (q-1)*H+1 == q**dim, "jet sums")
    check(N*L <= D*H and N*(dim-1) <= D*(q-1)*(dim+1), "point bounds")
    check((dim+1)*dim <= 2*H, "jet comparison")
    if dim >= 3:
        m,r = divmod(D-1,dim-2)
        C = m*(m-1)*(dim-2)+m*(2*r+1)
        check(g <= C <= m*(m+1)*(dim-2), ("Theorem 4.4",q,k,dim))
    check(N <= q+1+2*g*q and (N <= q+1 or (N-q-1)**2 <= 4*q*g*g), "Weil")
    check(D > 0 and g > 0, "degrees")


def rational(q,k):
    orders,w,Y,g = tower(q,q,1,0,k)
    D = orders[k]
    n = q**k
    check(orders == [geom(q,i+1) for i in range(k+1)], "rational pole sequence")
    check(Y == q**(k+1) == (q-1)*D+1 and 2*g+D == k*Y+1, "rational identities")
    check(n < w[0] and all(a < b for a,b in zip(w,w[1:])) and w[-1] == D < 2*n,
          "basis by weights")
    check(D-([n]+w)[-2] == 1, "infinity uniformizer")
    dim = 1+sum(weight <= D for weight in [n]+w)
    check(dim == k+2 and (k-1)*D < 2*g, "dimension and ratio")
    if k >= 3:
        check(D < g and Fraction(D,g) < Fraction(2,k-1), "small degree")
    check(Fraction((q+1)*D,Y+1) < Fraction((q+1)*D,Y) < Fraction(q+1,q-1),
          "factor bound")
    bounds(q,k,D,dim,Y+1,g)
    return D,g,dim,Y+1


def on_t2(m,a):
    R = 4**(m-1)
    b = (2**m-1)**2
    check(m >= 2 and m%2 == 0 and (4**(m//2)-1)**2 == b < 4*R, "T2 genus input")
    if m == 2:
        check(2*b-2 == 4*(-2) + 4*3*2, "T2 initial different")
    S = 11*R
    L = 17*R+1
    check(L-1 > 2*b-2 and (L+1-b)-(L-b) == 1, "Riemann-Roch jump")
    s = 16*R + L
    check(s == 3*S+1 and gcd(S,s) == 1, "base field generation")
    k,v = 2*a,16**a
    orders,w,Y,g = tower(16,S,s,b,k)
    D = v*orders[a]
    check(v>=4096 and 4*D < 3*R*v*v, "base gap")
    check(all(x-y == (484*R+15)*16**(k-i-1)
              for i,(x,y) in enumerate(zip([s*v*v]+w,w))), "order differences")
    check(all(15*weight > S*v*v for weight in w) and 2*min(w)>D, "product exclusion")
    check([i for i,t in enumerate(w,1) if t<=D] == list(range(a,k+1)), "tail basis")
    dim = 1+sum(t<=D for t in w)
    check(dim==a+2 and Y==S*v*v and 15*D == Y+(484*R+15)*v, "T2 dimension and points")
    check(1 < Fraction(15*D,Y) <= 1+Fraction(46,v), "T2 limit")
    check(k*D <= 2*g+15*D and D < g, "T2 genus ratio")
    bounds(16,k,D,dim,Y+1,g)
    return D,g,dim,Y+1


def main():
    fibres()
    fields = (2,3,4,5,7,8,9,11,13,16,25,27,32,49,64)
    for q in fields:
        for k in range(1,25):
            rational(q,k)
    sample = rational(16,3)
    check(sample == (4369,96120,5,65537), "sample")
    print("Rational base PASS",len(fields)*24,"cases. Sample D,g,dim,N",sample)
    for m in range(2,18,2):
        for a in range(3,21):
            on_t2(m,a)
    print("T2 PASS 144 cases. Sample m=4 a=3 D,g,dim,N",on_t2(4,3))


if __name__ == "__main__":
    main()
