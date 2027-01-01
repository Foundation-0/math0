"""Exact tests of the trace, commutant and eigenvalue calculations in the referee note."""
from collections import Counter
from itertools import product, combinations
from math import gcd

checks = Counter()


def check(g, ok):
    if not ok:
        raise ArithmeticError(g, checks[g])
    checks[g] += 1


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def val(x, p):
    if not x:
        raise ArithmeticError("infinite valuation")
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def pairs(p):
    for s in range(1, 5):
        h = p**s
        for t in range(s+1):
            u = p**(s-t)
            q = ((1, 0), (u, 1+h))
            basis = ((1, 0), (1, p**t))
            check("lattice", mul(basis, q) == mul(((1, 0), (0, 1+h)), basis))
            z = ((1, 0), (0, 1))
            for j in range(10):
                check("trace", z[0][0]+z[1][1] == 1+(1+h)**j)
                z = mul(q, z)
            # Diagonal residue pairs acting on the first lattice generator.
            # Only their difference matters. Count allowed differences mod p^s.
            differences = {b for b in range(h) if b % p**t == 0}
            check("order", len(differences) == u)
            for n in range(1, 4):
                mod = p**n
                sols = [(x, y) for x, y in product(range(mod), repeat=2) if (u*x+h*y) % mod == 0]
                reductions = {(x % p, y % p) for x, y in sols}
                check("fixed", len(sols) == mod*p**min(s-t, n))
                check("fixed", len(reductions) == p**(1+int(n <= s-t)))
            # Discriminant of the order basis (1,1), (0,p^t).
            d = 2*p**(2*t)-(p**t)**2
            check("trace", d*u**2 == h*h)
    print("two eigenvalues", p, "levels 1-3, separations 1-4")


def determinant3(rows):
    (a,b,c), (d,e,f), (g,h,i) = rows
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def triples(p):
    # For upper triangular Q with diagonal 1,1+a,1+b, the adjacent
    # 2x2 orders do not generally determine the full centralizer.
    hist = Counter()
    for a,b in ((p,2*p), (p,p*p), (p*p,p+p*p)):
        for x,y,z in product(range(p*p), repeat=3):
            q = ((1,x,y),(0,1+a,z),(0,0,1+b))
            sq = mul(q,q)
            rows = [(int(i == j), q[i][j], sq[i][j]) for i in range(3) for j in range(i,3)]
            # Index of R[Q] in its saturation via maximal minors.
            full = val(gcd(*(determinant3(r) for r in combinations(rows,3))),p)
            # Adj(Q-I) = (ab,-xb,xz-ay,0,...,0).
            tors = val(gcd(a*b,x*b,x*z-a*y),p)
            # Compute the projected order index separately. A diagonal
            # triple (u,v,w) is integral in the eigenbasis iff the
            # conjugated upper entries l,m,n solve the commuting equations.
            # Subtract vI and try w=p^j. The equations are
            # a*l=x*(v-u), (b-a)*m=z*(w-v), b*n=x*m+y*(w-u)-z*l.
            gap = val(b-a,p)
            def allowed(w):
                m, rem = divmod(z*w,b-a)
                if rem:
                    return False
                # u modulo ab suffices for both divisibility tests.
                for u in range(a*b):
                    l, rem = divmod(-x*u,a)
                    if not rem and (x*m+y*(w-u)-z*l) % b == 0:
                        return True
                return False
            # Clear all denominators prime to p by a common unit.
            denom = a*b*(b-a)
            unit = denom // p**val(denom,p)
            c = next(j for j in range(gap+1) if allowed(unit*p**j))
            check("adjugate", tors == full-(gap-c))
            hist[full,tors] += 1
    print("three eigenvalues", p, "order index and torsion lengths", sorted(hist.items()))


if __name__ == "__main__":
    for prime in (2,3,5,7):
        pairs(prime)
    for prime in (2,3,5):
        triples(prime)
    print("PASS", sorted(checks.items()), "total", sum(checks.values()))
