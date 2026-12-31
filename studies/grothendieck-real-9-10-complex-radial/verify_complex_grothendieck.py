"""Exact verifier for the complex and real Grothendieck constant certificates.
Run in the certificate directory with Python 3.10+.
The real-sphere routines adapt the prior finite-rank meridian proof
(Foundation-0/math0#502). See REPORT.md for the analytic reductions.
"""
from math import isqrt
import gzip
import json
from fractions import Fraction as F


def need(condition, what):
    if not condition:
        raise ValueError(what)


def no_real(_):
    raise ValueError("noninteger JSON number")


def exact(data, keys):
    need(type(data) is dict and set(data) == set(keys.split()), "schema")


def int_only(x):
    if type(x) is list:
        for v in x:
            int_only(v)
    elif type(x) is dict:
        for v in x.values():
            int_only(v)
    else:
        need(type(x) is int, "integer fields only")


def ceil(x):
    return -((-x.numerator) // x.denominator)


def frac(x):
    return [x.numerator, x.denominator]


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def choose(n, k):
    x = 1
    for i in range(k):
        x = x*(n-i)//(i+1)
    return x


def ldl(mat):
    """LDL^T including zero pivots. Reject a nonzero residual at a zero pivot."""
    n = len(mat)
    need(all(len(row) == n for row in mat), 'matrix shape')
    a = [[F(v) for v in row] for row in mat]
    need(all(a[i][j] == a[j][i] for i in range(n) for j in range(n)), 'symmetry')
    pivots = []
    for i in range(n):
        p = a[i][i]
        need(p >= 0, "negative LDL pivot")
        pivots.append(frac(p))
        if p == 0:
            need(all(a[j][i] == 0 for j in range(i+1, n)), "singular LDL")
        else:
            for j in range(i+1, n):
                for k in range(i+1, n):
                    a[j][k] -= a[j][i]*a[i][k]/p
    return pivots


# Polynomials in ascending order. Positivity via Bernstein coefficients
# on [a,b], recursively bisecting if a single expansion is insufficient.
def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return r


def add(*ps):
    r = [0]*max(map(len, ps))
    for p in ps:
        for i, x in enumerate(p):
            r[i] += x
    return r


def positive(p, a, b, depth=20):
    need(a <= b, "interval order")
    n = len(p)-1
    t = [sum(p[j]*choose(j,k)*a**(j-k) for j in range(k,n+1))*(b-a)**k
         for k in range(n+1)]
    bs = [sum(t[k]*F(choose(i,k), choose(n,k)) for k in range(i+1))
          for i in range(n+1)]
    need(bs[0] >= 0 and bs[-1] >= 0, "negative endpoint")
    if min(bs) < 0:
        need(depth > 0, "Bernstein depth")
        m = (a+b)*F(1,2)
        positive(p, a, m, depth-1)
        positive(p, m, b, depth-1)


def pi_interval():
    # Machin's identity from the tangent addition formula.
    def atan_bounds(q):
        a = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(28))
        return a, a+F(1,57*q**57)
    x, y = atan_bounds(5)
    u, v = atan_bounds(239)
    return 16*x-4*v, 16*y-4*u


def mu_bounds(d):
    if d % 2:
        x = y = F(1)
    else:
        l, h = pi_interval()
        x, y = 2/h, 2/l
    for i in range(3 if d % 2 else 4, d+1, 2):
        x *= F(i-2,i-1)
        y *= F(i-2,i-1)
    return x, y


def pole_cut(n, eps):
    # One meridian concentration and opposite-meridian square bound.
    a, b = F(n+4,3), F(1,n+2)
    need(0 < eps <= 1 and a*b <= 1, "meridian scalars")
    # d/dr of r^3 chi' = -a(n+1) r^(n+1)(1-r^2).
    need(1-a*b-a*(n+1)*b+(a-1) == 0 and
         (a-1)*(n+4) == a*(n+1), "derivative identity")
    for q in (0,b):
        need(2-3*a*(b-q)-eps*n*(b+q) >= 0, "folding inequality")
    # p(z) >= w(z) sqrt(1-z^2) for z=|e|/j.
    w = [n+2-a/2,n+2]
    p = add(w,[a-eps*n,0,-5*a/2])
    positive(p,0,1)
    positive(add(mul(p,p),mul(mul(w,w),[-1,0,1])),0,1)


def local(n, e, s, eps, slack, x0, z0, A, B, C, K, J, strips):
    pole_cut(n, eps)
    lam = K[1][1]+K[0][1]**2/(1-K[0][0])
    tau = J[1][1]+J[0][1]**2/(1+4*e-J[0][0])
    need(lam >= 0 and tau >= 0, "local multiplier")
    psd = [ldl([[1-K[0][0], -K[0][1]],[-K[0][1],lam-K[1][1]]]),
           ldl([[1+4*e-J[0][0],-J[0][1]],[-J[0][1],tau-J[1][1]]])]
    # After minimizing the nonnegative anisotropy square.
    aa = A+2*e
    bb = -(B+lam)
    cc = C+e*lam-tau-(1-e)*lam**2/(2*B)
    need(cc <= 0 and aa+eps <= 1/x0 and x0*x0 <= z0, "small Z")
    # On [1/10,x0] replace mean Y by X-eZ. It suffices to use z=X^2/(1+2eX)
    # and z=z0, by monotonicity below z and concavity above z.
    r = [slack,-2*s,4*e+s+eps]
    p = [aa,bb-2*eps*e]
    t = cc+eps*e**2
    need(t <= 0, "local concavity")
    lower = F(1,10)
    need(n in (8,9) and lower <= x0, "local domain")
    need(strips == [], "extraneous profile")
    # For Y <= cutoff the strengthened pole bound uses A instead
    # of eps. For larger Y use eps Y^2 above the tangent at mean Y.
    cutoff = 2/(11*A)
    rho = lower/cutoff
    need(2*cutoff <= 1/(1+2*e) and 0 < rho <= 1 and
         eps >= A*(2*rho-rho*rho), "meridian tangent")
    # phi(X) = X^2 + g X^3, lower bound on Z at full mass.
    g = (1-2*e)/3
    need(g >= 0 and e*(2+3*g) <= 1 and
         2-2*A*lower >= aa*(2*lower+3*g*lower**2),"concentration slope")
    r1 = [slack,-2*s,4*e+s+A]
    p1 = [aa,bb-2*A*e]
    t1 = cc+A*e**2
    need(t1 <= 0 and lower**2*(1+g*lower) <= z0, "small cap")
    for z in ([0,0,1,g],[z0]):
        positive(add(r1,mul(z,p1),mul([t1],mul(z,z))),0,lower)
    for num, den in (([0,0,1],[1,2*e]),([z0],[1])):
        positive(add(mul(r,mul(den,den)),mul(p,mul(num,den)),
                     mul([t],mul(num,num))),lower,x0)
    return psd


def middle_quad(lo,hi,zmin,r,p,v,a,b,t):
    # rX^2+pX+v+(a+bX)Z+t Z^2, Z>=zmin
    need(t > 0 and b < 0, "quadratic coefficients")
    cut = max(lo,min(hi, -(2*t*zmin+a)/b))
    if a+b*lo+2*t*zmin >= 0:
        positive([v+a*zmin+t*zmin**2,p+b*zmin,r],lo,cut)
    if a+b*hi+2*t*zmin <= 0:
        positive([v-a*a/(4*t),p-a*b/(2*t),r-b*b/(4*t)],cut,hi)


def middle(n,e,s,slack,x0,z0,split,tail,A,B,C,K,J,rows):
    # Even meridian projections via Bessel with weight tg(1+e t^2).
    g11 = 1/(1+4*e)
    g12 = 2*g11/(1+2*e)
    g22 = 4*g12
    det = g11*g22-g12*g12
    need(det > 0 and (1+4*e)*g11 == 1, "Gram")
    psd = [ldl([[g22/det-J[0][0],-g12/det-J[0][1]],
                [-g12/det-J[1][0],g11/det-J[1][1]]])]
    need(len(rows) == 2, "two regions")
    for idx,row in enumerate(rows):
        P,H,k,th,h = row
        need(P >= 1 and H >= e and 0 < k <= 1 and 0 <= th <= 1 and h >= 0,
             "meridian profile parameters")
        aa = 1+k*th**2-K[0][0]
        ab = -k*th-K[0][1]
        delta = K[1][1]-k+ab**2/aa
        need(delta >= 0, "profile multiplier")
        psd.append(ldl([[aa,ab],[ab,k+delta-K[1][1]]]))
        q = (4*e+s,2-2*s-P,slack-h,A+P*e-H,-B-delta,
             C+e*delta-(1-e)*delta**2/(2*B))
        if idx == 0:
            middle_quad(0,x0,z0,*q)
            middle_quad(x0,split,0,*q)
        else:
            middle_quad(split,tail,0,*q)
    return psd


def check_tail(d, c, tail, bound, mu_hi, xi):
    # Five consecutive vertices of a regular decagon. The alternating
    # vector annihilates frequencies 1 and 3 by the geometric sum.
    gamma = F(24,25)
    for bits in range(32):
        signs = [1-2*((bits>>i)&1) for i in range(5)]
        alt = dot(signs,[1,-1,1,-1,1])
        need(5-F(alt*alt,5) <= 5*gamma,"decagon cut")
    alpha = (1-3*c/(d+2))/d
    beta = 6*c/(d*(d+2)*(d+4))
    need(alpha >= beta >= 0 and alpha >= xi/d and
         beta*gamma+(alpha-beta)*d*mu_hi**2*(1-tail)**2 <= bound,
         "large X projection bound")


def parameters(d, dual):
    exact(dual, "s eps slack x0 z0 split tail rows strips psd")
    s,eps,slack,x0,z0,split,tail = (F(dual[k],10**9) for k in
                                     "s eps slack x0 z0 split tail".split())
    need(0 < s < F(1,2) and slack > 0 and 0 < x0 < split < tail < 1 and z0 > 0,
         "dual ranges")
    xi = F(dual["psd"],10**9)
    need(0 < xi < 1, "sign PSD weight")
    n = d-1
    e = F(1,n)
    rows = []
    for p,extra,k,th,h in dual["rows"]:
        rows.append((F(p,1000),e+F(extra,1000),F(k,1000),F(th,1000),F(h,1000)))
    scale = F(n+6,2)-s
    c = (n+2)*(n+4)/(6*scale)
    B = (1+2*e)*(1+4*e)
    A = (1+4*e)/3
    C = (1+3*e)*B/6
    # Moment blocks in units of mu^2/scale. K and J are obtained
    # directly by subtracting the first moment Gram from the third.
    V = scale*(1-xi)
    K = [[F(n+4,2)-V,-e*V],[-e*V,B/2-e**2*V]]
    J = [[n*B/2-V,-e*V],[-e*V,B/6-e**2*V]]
    need(scale*c == n*n*B/6 and scale*c*6/(n+2)/(n+4) == 1,
         "kernel normalization")
    psd = local(n,e,s,eps,slack,x0,z0,A,B,C,K,J,dual["strips"])
    psd += middle(n,e,s,slack,x0,z0,split,tail,A,B,C,K,J,rows)
    mu_lo,mu_hi = mu_bounds(d)
    factor = 1-c*F(3*d+1,(d+1)**2)+slack/scale
    bound = mu_hi**2*factor
    need(bound > 0 and 0 < mu_lo <= mu_hi,"hemisphere bound")
    check_tail(d,c,tail,mu_lo**2*factor,mu_hi,xi)
    # Finite dual identity in the two first-moment vectors. The lifted cut
    # majorizes the score by xi/4 times the squared norm of their difference.
    w = [xi/4,1-xi/2,xi/4]
    need(min(w) >= 0 and sum(w) == 1 and w[1]-2*w[0] == 1-xi,
         "cut multipliers")
    residual = [[w[0],(w[1]-1)/2],[(w[1]-1)/2,w[2]]]
    need(residual == [[xi/4,-xi/4],[-xi/4,xi/4]],"finite dual identity")
    psd.append(ldl(residual))
    return c,bound,psd,rows,[frac(mu_lo),frac(mu_hi),frac(mu_lo**2*factor),frac(bound)]

# The scalar LP on a meridian has five relevant vertices. Bound its
# integral by a trapezoid sum plus a second-derivative allowance.
PREC = 10**10
MESH = 1536


def mesh(n,row):
    P,H,k,th,h = row
    a,b,c = int(1000*P),int(1000*H*n),int(1000*th)
    need((a,b,c) == (1000*P,1000*H*n,1000*th), "mesh scaling")
    result = []
    for i in range(MESH+1):
        r = MESH*MESH-i*i
        u = 2*i*MESH
        v = MESH*MESH+i*i
        # Floor all four coefficients. support() adds a uniform error allowance.
        m = 2*n*MESH*MESH*r**(n-1)*PREC
        den = v**(n+3)*1000
        Y = (2000*m*r**3)//den
        Z = (2*m*r*(1000*n*u*u-c*r*r))//den
        cost = (m*u*(a*r*r+b*u*u))//den
        bonus = (m*1000*u*v*v)//den
        result.append((Y,Z,cost,bonus))
    return result


def support(n,row,grid,box):
    # Bound for the whole box in (y,z), via the tangent at its center.
    l,r,b,t = box
    y,z = (l+r)/2,(b+t)/2
    P,H,k,th,h = row
    den = max(y.denominator,z.denominator)
    need((den*y).denominator == (den*z).denominator == 1, "dyadic box")
    a,c = int(den*y),int(den*z)
    total = 0
    for i,(Y,Z,U,D) in enumerate(grid):
        v = abs(Y*a+Z*c)-den*U
        top = max(0,4*v,2*v+den*D)
        total += top if i == 0 or i == MESH else 2*top
    # |y|+|z| <= 3, one unit each for cost and bonus.
    trapezoid = F(total,8*den*PREC*MESH)+F(5,PREC)
    m = n+3
    deriv = 2*n*(4*m*m+2*m)*(2*abs(y-z*th)+2*n*abs(z)+P+n*H+1)
    value = trapezoid+deriv/(12*MESH**2)
    return value+n*((r-l)**2/4+(t-b)**2/(4*k)-y*y-z*z/k)


def bisect(box):
    l,r,b,t = box
    if r-l >= t-b:
        m = (l+r)/2
        return (l,m,b,t),(m,r,b,t)
    m = (b+t)/2
    return (l,r,b,m),(l,r,m,t)


RECT = (F(0),F(1),F(-2),F(2))


def check_cover(n,row,tree):
    # Prefix-coded cover of the auxiliary two-dimensional rectangle.
    # No decisions on the exponentially many sign coordinates.
    grid = mesh(n,row)
    pending = [RECT]
    leaves = 0
    for bit in tree:
        need(pending and bit in (0,1), "malformed cover")
        box = pending.pop()
        if bit:
            left,right = bisect(box)
            pending.extend([right,left])
        else:
            need(support(n,row,grid,box) <= row[4], "invalid LP support")
            leaves += 1
    need(not pending, "missing cover child")
    return leaves


# Finite integer matrix. An index consists of d signs and d-1 bins.
# The Simpson nodes within one bin all receive that bin's sign response.
def nodes(N,L):
    h = 2*N
    return [[L*(h*h-i*i)//(h*h+i*i),L*2*i*h//(h*h+i*i)] for i in range(h+1)]


def weights(N,W,j):
    h = 2*N
    return [W*h*h*(h*h-i*i)**(j-2)//(h*h+i*i)**(j-1) for i in range(h+1)]


def inspect_grid(d,grid):
    exact(grid,"N L W nodes weights")
    N,L,W = (grid[k] for k in ("N","L","W"))
    need(1 <= N <= 10**5 and L > 0 and W > 0,"grid parameters")
    for r,u in grid["nodes"]:
        need(0 <= r and 0 <= u and r*r+u*u <= L*L,"vector norm")
    need(grid["nodes"] == nodes(N,L), "node rounding")
    need(len(grid["weights"]) == d-1, "weight count")
    for j,col in enumerate(grid["weights"],2):
        need(col == weights(N,W,j), "density rounding")
    return N,L,W


def bin_moments(nodes,col,i):
    # F[p,q] = sum w r^p u^q over all three nodes, p+q<=3.
    r0,u0 = nodes[2*i]
    r1,u1 = nodes[2*i+1]
    r2,u2 = nodes[2*i+2]
    w0,w1,w2 = col[2*i],4*col[2*i+1],col[2*i+2]
    return [[w0*r0**p*u0**(h-p)+w1*r1**p*u1**(h-p)+w2*r2**p*u2**(h-p)
             for p in range(h+1)] for h in range(4)]


def entry(grid,coeff,I,J):
    """Random access decoder. Each index is (sign, (bin,sign), ...)."""
    m = [(I[0]*J[0])**h for h in range(4)]
    R = 1
    for col,(i,a),(j,b) in zip(grid["weights"],I[1:],J[1:],strict=True):
        u = bin_moments(grid["nodes"],col,i)
        v = bin_moments(grid["nodes"],col,j)
        m = [sum(choose(h,p)*m[p]*u[h][p]*v[h][p]*(a*b*R**2)**(h-p)
                 for p in range(h+1)) for h in range(4)]
        R *= grid["L"]
    return coeff[0]*m[1]+coeff[1]*m[3]


def vector(grid,I):
    x = [I[0]]
    scale = 1
    for j,sign in I[1:]:
        r,u = grid["nodes"][2*j+1]
        x = [r*v for v in x]+[sign*u*scale]
        scale *= grid["L"]
    return x


def contraction(grid,coeff):
    # Direct sums of the h-th dot power, its product with U.V, and its
    # product with the two final signs. This distributes the entry()
    # formula over disjoint Cartesian factors; no design identities.
    N,L = grid["N"],grid["L"]
    pts = grid["nodes"]
    T = [4,0,4,0]
    Q = [0,4,0,4]
    R = 1
    totals = []
    for col in grid["weights"]:
        s0 = [[0]*(h+1) for h in range(4)]
        sr = [[0]*(h+1) for h in range(4)]
        su = [[0]*(h+1) for h in range(4)]
        for i in range(N):
            r,u = pts[2*i+1]
            for h,ms in enumerate(bin_moments(pts,col,i)):
                for p,z in enumerate(ms):
                    s0[h][p] += z
                    sr[h][p] += r*z
                    su[h][p] += u*z
        totals.append(s0[0][0])
        newT,newQ,S = [0]*4,[0]*4,[0]*4
        for h in range(4):
            for p in range(h+1):
                k = 4*choose(h,p)*R**(2*(h-p))
                if (h-p) % 2:
                    S[h] += k*T[p]*s0[h][p]**2
                    newQ[h] += k*T[p]*R**2*su[h][p]**2
                else:
                    newT[h] += k*T[p]*s0[h][p]**2
                    newQ[h] += k*Q[p]*sr[h][p]**2
        T,Q = newT,newQ
        R *= L
    q = coeff[0]*Q[1]+coeff[1]*Q[3]
    witness = coeff[0]*S[1]+coeff[1]*S[3]
    return q,witness,totals


def error(d,grid,totals,c):
    # Composite three-node Simpson rule on each cell, cubic Taylor
    # remainder. Each polar variable occurs in only one of the two lists.
    N,L,W = (grid[k] for k in ("N","L","W"))
    for k in range(4):
        need(F((-1)**k+4*int(k == 0)+1,6*2**k) ==
             F(int(k%2 == 0),(k+1)*2**k), "quadrature moment")
    def D4(p):
        # 4! [z^4] ((1+z)/(1-z))^p
        return 24*sum(choose(p,i)*choose(p+3-i,4-i) for i in range(min(p,4)+1))
    def delta(h):
        err = F(0)
        for j,total in enumerate(totals,2):
            mass = F(total,6*N*W)
            need(mass > 0,"zero polar mass")
            # Both denominator and integrand errors, with the discrete
            # mass in the denominator. The continuous average is <=1.
            err += (F(D4(j-1+h)+D4(j-1),720*N**4)+F(2,W))/mass + F(2*h,L)
        need(len(totals) == d-1,"polar factors")
        return 2*err
    return delta(1)+c*delta(3)


def results(d,c,bound,grid,coeff):
    N,L,W = inspect_grid(d,grid)
    R = L**(d-1)
    need(coeff == [c.denominator*R**4,-c.numerator],"matrix coefficients")
    q,wit,totals = contraction(grid,coeff)
    mass = 2
    for total in totals:
        mass *= 2*total
    scale = c.denominator*R**6*mass**2
    err = error(d,grid,totals,c)
    B = ceil(scale*(bound+err))
    need(q > 0 and 0 < wit <= B,"score order")
    return dict(size=2*(2*N)**(d-1), R=R, Q=q, witness=wit, B=B,
                scale=scale, quadrature_error=frac(err), ratio=frac(F(q,R*R*B)))



def coordinate_check(grid,coeff,out):
    """Independent regrouping by Cartesian monomials in the ambient space.

    After the independent axis signs are summed, a linear or cubic term
    paired with coarse coordinate a has the form x_a or x_a x_b^2.
    Only a=d survives for the witness. Work with the coordinate products
    explicitly rather than recursing over powers of the dot product.
    """
    N,L,pts = grid["N"],grid["L"],grid["nodes"]
    d = len(grid["weights"])+1
    factors = []
    for j,col in enumerate(grid["weights"],2):
        # Index each one-dimensional sum by exponents of (r,u) and
        # the optional coarse multiplier 0=none, 1=r, 2=u.
        table = {}
        for node,weight in enumerate(col):
            r,u = pts[node]
            if node%2:
                mids = [(node,4)]
            else:
                mids = [(mid,1) for mid in (node-1,node+1) if 0 < mid < 2*N]
            for mid,mult in mids:
                rm,um = pts[mid]
                for p,q in ((0,0),(1,0),(0,1),(2,0),(0,2),(3,0),(2,1),(1,2),(0,3)):
                    v = weight*mult*r**p*u**q
                    for t,extra in enumerate((1,rm,um)):
                        key = (p,q,t)
                        table[key] = table.get(key,0)+v*extra
        factors.append(table)

    def monomial(a,b,coarse):
        # A coordinate h has initial factor L^max(0,h-2).
        power = max(0,a-2)*(1+int(coarse))
        if b:
            power += 2*max(0,b-2)
        total = 2**d * L**power
        for j,table in enumerate(factors,2):
            p = int(j>a)+2*int(b != 0 and j>b)
            q = int(j==a)+2*int(j==b)
            t = int(j>a)+2*int(j==a) if coarse else 0
            total *= table[p,q,t]
        return total

    def value(axes,coarse):
        first = sum(monomial(a,0,coarse)**2 for a in axes)
        third = sum((1 if a == b else 3)*monomial(a,b,coarse)**2
                    for a in axes for b in range(1,d+1))
        return coeff[0]*first+coeff[1]*third
    need(value(range(1,d+1),True) == out["Q"], "coordinate numerator")
    need(value([d],False) == out["witness"], "coordinate sign value")


def projector_check(N):
    # Reproduce products of the zonal projectors under spherical convolution.
    # Pair an occurrence of the first unit direction with another copy or
    # with the second direction. A cross-pair contributes one power of t.
    def moment(i,j):
        if (i+j)%2:
            return [0]
        if i == 0:
            return [1] if j == 0 else mul([F(j-1,N+j-2)],moment(0,j-2))
        ans = [0]
        if i > 1:
            ans = mul([F(i-1,N+i+j-2)],moment(i-2,j))
        if j:
            ans = add(ans,mul([0,F(j,N+i+j-2)],moment(i-1,j-1)))
        return ans
    p = [[1],[0,N],[F(-N-2,2),0,F(N*(N+2),2)],
         [0,F(-N*(N+4),2),0,F(N*(N+2)*(N+4),6)]]
    coeffs = [[1],[0,F(1,N)],[F(1,N),0,F(2,N*(N+2))],
              [0,F(3,N*(N+2)),0,F(6,N*(N+2)*(N+4))]]
    for i,a in enumerate(p):
        need(add(*(mul([v],p[k]) for k,v in enumerate(coeffs[i]))) == [0]*i+[1],
             "spherical basis inversion")
        for j,b in enumerate(p):
            out = add(*(mul([v*w],moment(k,l))
                        for k,v in enumerate(a) for l,w in enumerate(b)))
            need(not any(add(out,mul([-int(i == j)],a))),"projector identity")


def check_moments(n,s,xi):
    # Re-expand the common-response loss and the two difference-response
    # forms independently of the reduced inequalities.
    e = F(1,n)
    S = F(n+6,2)-s
    D = F((n+2)*(n+4),6)
    B = (1+2*e)*(1+4*e)
    for x,z in ((0,0),(1,0),(2,0),(0,1),(0,2),(1,1)):
        m = 1-x
        r = F(2,n+2)-e*z
        direct = S-D*F(3*n+4,(n+2)**2)-S*m*m+D*(r*r+3*e*(m-r)**2)
        reduced = ((2-2*s)*x+(4*e+s)*x*x+((1+4*e)/3-B*x)*z+
                   (1+3*e)*B*z*z/6)
        need(direct == reduced, "common response identity")
        V = S*(1-xi)
        linear = V*(x+e*z)**2
        need(D*(F(3,n+2)*x*x+3*e*e*z*z)-linear ==
             (F(n+4,2)-V)*x*x-2*e*V*x*z+(B/2-e*e*V)*z*z, "odd block")
        need(D*(3*e*x*x+e*e*z*z)-linear ==
             (n*B/2-V)*x*x-2*e*V*x*z+(B/6-e*e*V)*z*z, "even block")
    need(3*D*e*e == B/2 and 6*D*e/(n+2) == 1+4*e,"tensor traces")
    # Check the Gram matrix entries by the beta-integral recurrence.
    g = F(n,n+4)
    for m,target in enumerate((1/(1+4*e),2/B,8/B)):
        need(g == target,"even Gram integral")
        g *= F(2*n*(m+1),n+2-2*m)



def verify_real(p,d):
    try:
        return verify_fields(p,d)
    except (TypeError,IndexError,KeyError,ZeroDivisionError,OverflowError) as exc:
        raise ValueError("invalid certificate structure or scalar") from exc


def verify_fields(p,d):
    int_only(p)
    exact(p,"d dual pivots cover grid coeff witness_rule result tail_enclosure")
    need(d in (9,10) and p["d"] == d,"dimension")
    need(p["witness_rule"] == [d,d],"witness sign rule")
    c,bound,pivots,rows,tail = parameters(d,p["dual"])
    need(tail == p["tail_enclosure"], "tail direction")
    need(p["dual"] == real_table(d), "real parameter table")
    need(pivots == p["pivots"],"dual LDL factors")
    need(len(p["cover"]) == len(rows),"number of covers")
    projector_check(d)
    projector_check(d-1)
    check_moments(d-1,F(p["dual"]["s"],10**9),F(p["dual"]["psd"],10**9))
    out = results(d,c,bound,p["grid"],p["coeff"])
    need(p["result"] == out,"incorrect certified value")
    leaves = sum(check_cover(d-1,row,tree) for row,tree in zip(rows,p["cover"],strict=True))
    coordinate_check(p["grid"],p["coeff"],out)
    old = F(3*(d+1)*(3*d+7),4*d*(d+2)*(2*d+3))/mu_bounds(d)[0]**2
    need(F(*out["ratio"]) > old, "insufficient improvement over critical cubic")
    return leaves,old


def direct_test():
    # Independent, entry-by-entry expansion. Nontrivial radial scales,
    # unequal weights and both polynomial terms are exercised.
    N,L,W = 2,101,131
    grid = dict(N=N,L=L,W=W,nodes=nodes(N,L),weights=[weights(N,W,j) for j in (2,3)])
    coeff = [3*L**8,-5]
    signs = (-1,1)
    pairs = [(i,a) for i in range(N) for a in signs]
    indices = [(a,b,c) for a in signs for b in pairs for c in pairs]
    def expand(I):
        pts = [(1,[I[0]])]
        R = 1
        for col,(i,a) in zip(grid["weights"],I[1:],strict=True):
            nxt = []
            for j,k in enumerate((1,4,1),2*i):
                r,u = grid["nodes"][j]
                for w,x in pts:
                    nxt.append((w*k*col[j],[r*y for y in x]+[R*a*u]))
            pts = nxt
            R *= L
        return pts
    fine = {i:expand(i) for i in indices}
    q = val = 0
    for i in indices:
        x = vector(grid,i)
        need(dot(x,x) <= L**4,"direct norm")
        for j in indices:
            m = 0
            for a,u in fine[i]:
                for b,v in fine[j]:
                    g = dot(u,v)
                    m += a*b*(coeff[0]*g+coeff[1]*g**3)
            need(m == entry(grid,coeff,i,j),"individual M entry")
            q += m*dot(x,vector(grid,j))
            val += m*i[-1][1]*j[-1][1]
    need((q,val) == contraction(grid,coeff)[:2],"direct Q and witness")


def decode(raw):
    def unique(pairs):
        obj = dict(pairs)
        need(len(obj) == len(pairs),"duplicate JSON key")
        return obj
    return json.loads(raw,parse_float=no_real,parse_constant=no_real,object_pairs_hook=unique)



def real_table(d):
    s, slack, tail = {9:(790,37168,560), 10:(748,35832,600)}[d]
    return dict(psd=10000, strips=[], s=s*10**5, eps=380000000,
                slack=slack*100, tail=tail*10**6, x0=190000000,
                z0=160000000, split=270000000,
                rows=[[1740,200,900,180,43],[1640,30,900,300,90]])


def fact(n):
    v = 1
    for i in range(2,n+1):
        v *= i
    return v


def sqrt_bounds(x, units=10**35):
    need(x >= 0, "square root domain")
    v = isqrt((x*units**2)//1)
    need(v*v <= x*units**2 < (v+1)**2, "square root enclosure")
    return F(v,units), F(v+1,units)


# Complex cases. d=0 is the dimension-uniform Gaussian proof.
SCALE = 10**13
UNIT = 10**70
PIVOT = 10**32
POLAR_N = 10**40


def beta_poly(a,b):
    # x^b (1-x)^a
    return [0]*b + [(-1)**j*choose(a,j) for j in range(a+1)]


def basis(d,i,j,K):
    """Unnormalized orthogonal polynomials and squared norms for one block."""
    l = abs(1-i+j)
    m = max(i-1,j)
    a = (d-2+i+j) if d else 0
    base = beta_poly(a,l)
    if d:
        base = mul([d-1],base)
    def integral(p):
        return sum(v*(F(1,k+1) if d else fact(k)) for k,v in enumerate(mul(p,base)))
    polynomials = []
    norms = []
    for k in range(K-m+1):
        if d:
            p = add(*(mul([(-1)**(k-h)*choose(k+a,h)*choose(k+l,k-h)],
                          beta_poly(k-h,h)) for h in range(k+1)))
        else:
            p = [F((-1)**h*choose(k+l,k-h),fact(h)) for h in range(k+1)]
        norm = integral(mul(p,p))
        need(norm > 0 and all(integral(mul(p,q)) == 0 for q in polynomials),
             "radial orthogonality")
        polynomials.append(p)
        norms.append(norm)
    return m, beta_poly(i+j if d else 0,l), polynomials, norms


def gaussian_exp(num,den):
    # Fixed-point interval for exp(-x), x in [0,81]. Taylor at x/128.
    need(0 <= num <= 81*den, "Gaussian radius")
    precision = 10**135
    t = s = precision
    q = 128*den
    for k in range(1,97):
        t = t*num//(q*k)
        s += t if k%2 == 0 else -t
    need(precision < fact(97), "Taylor remainder")
    # Each term loses at most k units, and the alternating tail is <1.
    lo,hi = s-5000,s+5000
    need(0 < lo <= hi, "exponential enclosure")
    for _ in range(7):
        lo,hi = lo*lo//precision, (hi*hi+precision-1)//precision
    return lo,hi,precision


def shell_tails(d,K,node,N):
    # Enclose UNIT times the integral from x to the end of x^k d(probability).
    # All entries are integer pairs, including the Gaussian tail to infinity.
    num = (node*(1 if d else 9))**2
    den = N*N
    if node == N and not d:
        return [(0,0)]*(2*K+2)
    if d:
        # Recursion by integrating the derivative of x^j (1-x)^(d-1).
        out = []
        p,q = (den-num)**(d-1),den**(d-1)
        v = F(p,q)
        for j in range(2*K+2):
            if j:
                v = (j*v+F((d-1)*p,q))/(j+d-1)
            out.append((v*UNIT//1,ceil(v*UNIT)))
            p *= num
            q *= den
        return out
    lo,hi,prec = gaussian_exp(num,den)
    # T_j = x^j exp(-x) + j T_{j-1}.
    p,q = 1,1
    a,b = 0,0
    out = []
    for j in range(2*K+2):
        a,b = j*a+lo*p//q, j*b+(hi*p+q-1)//q
        out.append((a*UNIT//prec,(b*UNIT+prec-1)//prec))
        p *= num
        q *= den
    return out


def shell_integrals(d,K,lam,weights):
    N = len(weights)
    need(lam >= 0 and all(v>lam for v in weights), "weight minus shift")
    prev = shell_tails(d,K,0,N)
    moments = [[[0,0] for _ in prev] for _ in range(2)]
    cost = [0,0]
    for i,w in enumerate(weights,1):
        nxt = shell_tails(d,K,i,N)
        for j,((a,b),(c,e)) in enumerate(zip(prev,nxt,strict=True)):
            lo,hi = max(0,a-e),b-c
            need(lo <= hi, "shell order")
            if j == 0:
                cost[0] += w*lo
                cost[1] += w*hi
            for pair,v in ((moments[0][j],w+lam),(moments[1][j],w-lam)):
                pair[0] += lo*SCALE//v
                pair[1] += (hi*SCALE+v-1)//v
        prev = nxt
    need(not any(b for a,b in prev), "tail not included")
    return moments,cost


def positive_pivots(mat):
    pivots = ldl(mat)
    vals = [a*PIVOT//b for a,b in pivots]
    need(min(vals)>0, "strict Gram test")
    return vals


def block_check(base,polys,norms,t,moments):
    # Enclose the inverse-weight Gram from above in Loewner order.
    n = len(t)
    gram = [[0]*n for _ in range(n)]
    errors = [0]*n
    for a in range(n):
        for b in range(a+1):
            coeff = mul(base,mul(polys[a],polys[b]))
            need(len(coeff)<=len(moments),"moment count")
            z = sum(c*moments[j][0] for j,c in enumerate(coeff))
            rad = sum(abs(c)*(moments[j][1]-moments[j][0]) for j,c in enumerate(coeff))
            gram[a][b] = gram[b][a] = F(z,UNIT)
            errors[a] += rad
            if b!=a:
                errors[b] += rad
    for a in range(n):
        gram[a][a] += F(errors[a],UNIT)
    pivots = positive_pivots(gram)
    # H - H diag(t/norm) H > 0 iff H^{-1} > diag(t/norm).
    residual = [[gram[a][b]-sum(gram[a][k]*gram[b][k]*t[k]/norms[k]
                                for k in range(n)) for b in range(n)] for a in range(n)]
    return pivots + positive_pivots(residual)


def blocks(d,K,lam,coeff,moments):
    rows = []
    for i in range(K+2):
        for j in range(K+1):
            if d == 2 and i*j:
                continue
            m,base,p,norm = basis(d,i,j,K)
            vals = []
            for idx,sign in enumerate((1,-1)):
                leading = SCALE+lam if sign < 0 or (i,j)==(0,0) else 0
                t = [F(sign*x,SCALE) for x in ([leading]+[-x for x in coeff])[m:]]
                vals.append(block_check(base,p,norm,t,moments[idx]))
            rows.append([i,j,m,1-i+j,*vals])
    return rows


def complex_grid(d,K,lam,coeff,U):
    # Rational finite matrix from the charge-one zonal kernel plus a diagonal.
    _,_,p,norm = basis(d,0,0,K)
    terms = [SCALE+lam]+[-x for x in coeff]
    a = add(*(mul([F(c,SCALE)*sum(poly)/v],poly)
              for poly,v,c in zip(p,norm,terms,strict=True)))
    H = sum(abs(x) for x in a)
    L = sum((2*j+1)*abs(x) for j,x in enumerate(a))
    need(sum(c*v for c,v in zip(a,[F(1,choose(d+k,k+1)) for k in range(K+1)],strict=True))
         == F(SCALE+lam,SCALE),"zonal normalization")
    # TV in L1 convention. Bound the lost density at each level by a derivative.
    tv = sum(F(4*j*2**j,POLAR_N) for j in range(2,2*d+1))
    drift = F(4*(2*d-1),POLAR_N)
    loss = (2*H+F(lam,SCALE))*tv+L*drift
    score = 1-loss-H*drift
    need(0 < score < 1 and loss < F(1,10**20), "complex grid error")
    return dict(kernel=[frac(x) for x in a], N=POLAR_N, tv=frac(tv), drift=frac(drift),
                loss=frac(loss), ratio=frac(score/(U+loss)))

# Upper limits for this proof method only. Use homogeneous powers x^i(1-x)^(n-i).
CAP_SCALE = 10**9
CAPS = {3:1219320120,4:1251721780,5:1271720860,6:1285285390}
BARRIER_SCALE = 10**24


def homogeneous(a,b,coeff,d):
    # Jacobi expansion rounded to an integer polynomial divided by R.
    R = 10**120
    n = len(coeff)-1
    out = [0]*(n+1)
    err = 0
    for k,v in enumerate(coeff):
        norm = F((d-1)*fact(k+a)*fact(k+b),(2*k+a+b+1)*fact(k)*fact(k+a+b))
        lo,hi = sqrt_bounds(1/norm,R)
        f = v*lo*R/BARRIER_SCALE
        t = f//1
        need(abs(v) <= BARRIER_SCALE and (hi-lo)*R == 1, "Jacobi rounding")
        poly = [(-1)**(k-h)*choose(k+a,h)*choose(k+b,k-h) for h in range(k+1)]
        err += 2*sum(map(abs,poly))
        out = add(out,mul([t*c for c in poly],[choose(n-k,h) for h in range(n-k+1)]))
    return out,err,R


def bern_int(row,depth=18):
    if min(row)>=0:
        return 1
    need(depth>0 and row[0]>=0 and row[-1]>=0,"barrier polynomial")
    L,R = [],[]
    while row:
        L.append(row[0]<<(len(row)-1))
        R.append(row[-1]<<(len(row)-1))
        row = [x+y for x,y in zip(row,row[1:])]
    return bern_int(L,depth-1)+bern_int(R[::-1],depth-1)


def barrier(d,v):
    need(d in CAPS and len(v)==56,"barrier dimension")
    y,ey,R = homogeneous(d-2,1,[BARRIER_SCALE]+v,d)
    x,ex,_ = homogeneous(d+1,0,v,d)
    s = add([0]+mul(y,y),mul(x,x)+[0]*3)
    loss = (2*sum(map(abs,y))+ey)*ey + (2*sum(map(abs,x))+ex)*ex
    n = len(s)-1
    need(loss*10**15<R*R and n==113,"barrier error")
    row = [(CAPS[d]*R*R-CAP_SCALE*loss)*choose(n,i)-CAP_SCALE*c
           for i,c in enumerate(s)]
    # Multiply the ordinary Bernstein coefficients by n!.
    return bern_int([c*fact(i)*fact(n-i) for i,c in enumerate(row)])


COMPLEX_TABLE = {
    2: [179249421443, 5730588904804, -725535603722, -333943085299, -263314944330, -274237350889, -126848160473],
    3: [73473682482, 3919361646933, 729828788166, 277958750667, 118317613267, 41030040204, 7097398235],
    4: [59315154397, 4017932222633, 900350159063, 378769547355, 189899184962, 99130923316, 52716227707],
    5: [71109301483, 4065009920364, 994637960919, 431835747768, 222010825330, 119271184048, 67883570601],
    6: [80924111580, 4098435970726, 1062027411434, 472378221789, 247455973548, 137399360266, 78788582407],
    0: [113504553489, 4344210876410, 1534536023572, 844308067021, 548554902964, 377227371855, 281048495973, 205458861022, 173346400043, 144459444085, 115912480600],
}


def complex_data(d,params,weights,v):
    N = 2048 if d else 16384
    K = 6 if d else 10
    need(len(weights)==N and len(params)==K+1,"shell or multiplier count")
    lam,*coeff = params
    need(max(map(abs,coeff))<=SCALE and 0<=lam<SCALE,"multiplier range")
    moments,cost = shell_integrals(d,K,lam,weights)
    rows = blocks(d,K,lam,coeff,moments)
    U = F(cost[1],SCALE*UNIT)
    need(0<cost[0]<=cost[1] and U<1,"complex denominator")
    grid = complex_grid(d,K,lam,coeff,U) if d else {}
    ratio = grid['ratio'] if d else frac(1/U)
    if d in CAPS:
        leaves = barrier(d,v)
        need(0 < F(CAPS[d],CAP_SCALE)-F(*ratio) < F(3,10**7), "method gap")
    else:
        need(not v, "unexpected obstruction")
        leaves = 0
    if d==0:
        need(F(*ratio) > F(135584631827168,10**14), "Gaussian comparison")
    return dict(d=d,params=params,weights=weights,K=K,N=N,
                scale=SCALE,unit=UNIT,pivots=rows,moments=moments,cost=cost,
                grid=grid,ratio=ratio,barrier=v,cap=CAPS.get(d,0),leaves=leaves)


def verify_complex(p,d):
    int_only(p)
    need(p['d']==d and p['params']==COMPLEX_TABLE[d],"complex parameter table")
    need(p==complex_data(d,p['params'],p['weights'],p['barrier']),"complex certificate mismatch")
    return F(*p['ratio'])


def exp_interval(x):
    lo,hi,P = gaussian_exp(x.numerator,x.denominator)
    return F(lo,P), F(hi,P)


def real_gaussian(c):
    # Real scalar Gaussians. Disagreement budget split at s=4/3.
    exact(c,'C a b u cut small gain')
    C,a,b,u,cut,small,gain = (F(*c[k]) for k in 'C a b u cut small gain'.split())
    need(2<C<4 and 0<a<1 and 0<b<1 and 0<small<F(1,3)<cut<1 and gain>0, "Hermite ranges")
    # Odd part, dual coefficients A s + B(s^3-3s). Norm A^2 + 6B^2.
    odd = F(4,3)
    piv = [ldl([[odd-1,1],[1,6*odd-5]])]
    eta = odd/C
    need(0<eta<1, "budget split")
    near = 2/(1-eta**2/4)
    # Upper bound int_{8/9}^infty exp(-t)/(2t) dt by left steps.
    r = F(8,9)
    prev = exp_interval(r)
    low,high = prev
    U = F(0)
    for i in range(1,513):
        nex = exp_interval(r+F(i,64))
        U += (prev[1]-nex[0])/(2*(r+F(i-1,64)))
        prev = nex
    U += prev[1]/(2*(r+8))
    need(0<U<=u,"Gaussian tail")
    # Tail Gram = U(A-B)^2 + exp(-r)[2AB+2r B^2].
    for v in (low,high):
        for h in (F(-1),2*r-1):
            piv.append(ldl([[C-u-near,u-v-near*h],
                            [u-v-near*h,2*C-u-2*r*v-near*h*h]]))
    pl,ph = pi_interval()
    # All scores divided by mu^2 = 2/pi.
    D = 1-a/6
    q = [D-1+a/6,2-a*C-a,-1+3*a/2]
    positive(q,0,small)
    for poly,l,h in [(q,small,F(1,3)),([D-1,2-a*C,-1],F(1,3),cut),
                     ([D-a*ph/2-(1-a),2*(1-a),a-1],cut,F(1))]:
        positive(add(poly,[-gain-b*ph/2]),l,h)
    axial = 3-15*small-56*exp_interval(F(5))[1]
    need(axial>0 and b*(axial**2/120-sqrt_bounds(ph*small)[1])>=gain,
         "quintic gain")
    need(0<D-gain<1, "Hermite denominator")
    return dict(params=c,pivots=piv,tail=frac(U),ratio=frac(pl/(2*(D-gain))))


REAL_GAUSSIAN = dict(C=[16,5],a=[89,200],b=[1,100000],u=[27,200],
                     cut=[19,50],small=[1,2000],gain=[1,10000000])
def fish():
    pairs = [(i,j,b) for i in range(5) for j in range(i) for b in (1,-1)]
    # Signed permutations act on the 20 root lines.
    best=0
    def visit(q):
        nonlocal best
        if q == 20:
            a,b,c,d,e=x
            if a<b or b<c or c<d or d<e or e<0:return
            score=sum(abs(3*(x[i]+k*x[j])-4*t) for (i,j,k),t in zip(pairs,s,strict=True))
            best=max(score,best)
            return
        i,j,k=pairs[q]
        for t in (-1,1):
            x[i]+=t
            x[j]+=k*t
            s[q]=t
            visit(q+1)
            x[i]-=t
            x[j]-=k*t
    x=[0]*5
    s=[0]*20
    visit(0)
    need(best == 280, "Fishburn-Reeds sign maximum")
    return F(20*(3*8-4),best)


def integral_exp(x,m):
    # Integral of exp(-t^2/m) from 0 to x, used only for x<1.
    need(0<x<1 and m in (1,2),"Gaussian series")
    p = sum((-1)**j*x**(2*j+1)/(m**j*fact(j)*(2*j+1)) for j in range(26))
    return p,p+x**53/(m**26*fact(26)*53)


def shift_value(d,r):
    if d:
        A = (1-(1-r*r)**d)/(d*r*r)
        b = r*A+sum((-1)**k*choose(d-1,k)*(1-r**(2*k+1))/(2*k+1) for k in range(d))
        return A,A,b,b
    pl,ph = pi_interval()
    el,eh = exp_interval(r*r)
    al,ah = (1-eh)/r**2,(1-el)/r**2
    il,ih = integral_exp(r,1)
    return al,ah,r*al+sqrt_bounds(pl)[0]/2-ih,r*ah+sqrt_bounds(ph)[1]/2-il


def shift(d,lo,hi):
    m = d or 1
    a,_,bl,bh = shift_value(d,lo)
    _,b,cl,ch = shift_value(d,hi)
    need(0<lo<hi<1 and 0<cl<=ch<bl<=bh and m*hi*bh<1,
         "shift root range")
    need(2*a-m*bh**2>1>2*b-m*cl**2, "shift root orientation")
    return 1/(m*bh**2),1/(m*cl**2)


def reeds(lo,hi):
    pl,ph = pi_interval()
    ml,mh = sqrt_bounds(2/ph)[0],sqrt_bounds(2/pl)[1]
    def values(x):
        il,ih = integral_exp(x,2)
        el,eh = exp_interval(x*x)
        return ml*il,mh*ih,2*el/ph,2*eh/pl
    _,p,g,G = values(lo)
    q,_,h,H = values(hi)
    need(0<lo<hi<1 and 2*p+G<1<2*q+h and hi*mh<(1-hi*mh)*h and hi*mh<F(1,2),
         "Reeds root and endpoint")
    return 1/G,1/h


def phase_series(u):
    # 4 h(ut)/pi = t sum c_k t^(2k), 0 <= t <= 1.
    scale = 10**34
    n = 256
    need(0<u<F(91,100), "phase series radius")
    v = u
    raw = []
    for k in range(n):
        raw.append(v*scale//1)
        v *= u*u*F((2*k+1)**2,4*(k+1)*(k+2))
    tail = n+ceil(scale*v/(1-u*u))
    need(0<tail<scale//10**20,"phase series remainder")
    return raw,tail,scale


def haagerup(lo,hi):
    pl,ph = pi_interval()
    a,err,M = phase_series(lo)
    b,_,_ = phase_series(hi)
    need(2*F(sum(a)+err,M)<1+lo and 2*F(sum(b),M)>1+hi,"Haagerup root")
    return 8/(ph*(1+hi)),8/(pl*(1+lo))


def finite_inverse(d,u):
    # Reconstructed finite-order upper comparison. Eliminate the inverse
    # function by integrating in the opposite order.
    p,err,M = phase_series(u)
    D = sum(p)
    q = p
    s = mul(p,p)
    a = b = F(0)
    for j in range(d-1):
        power = 3+2*j
        q = mul(q,s)
        T = sum(v//(2*i+power+1) for i,v in enumerate(q))
        lo = F(T,(D+err)**power)
        hi = F(T+len(q)+(D+err)**power-D**power,D**power)
        c = F(2*d*(d-1)*(-1)**j*choose(d-2,j),power)
        a += min(c*(1-lo),c*(1-hi))
        b += max(c*(1-lo),c*(1-hi))
    return 2*u*a-u-1,2*u*b-u-1,F(D,M),F(D+err,M)


def konig_comparison(d,lo,hi):
    a = finite_inverse(d,lo)
    b = finite_inverse(d,hi)
    need(a[1]<0<b[0],"inverse comparison bracket")
    pl,ph = pi_interval()
    return 4/(ph*b[3]),4/(pl*a[2])


def order_two(lo,hi):
    pl,ph = pi_interval()
    def equation(x):
        v = (1-x)/x
        l,h = sqrt_bounds(v)
        p = sum((-v)**k/(2*k+1) for k in range(64))
        a,b = sqrt_bounds(x*(1-x))
        return pl/2-h*(p+v**64/129)-(1+2*x)*b,ph/2-l*p-(1+2*x)*a
    need(F(1,2)<lo<hi<1 and equation(lo)[1]<0<equation(hi)[0],"order two root")
    return 1/(2*sqrt_bounds(lo*(1-lo))[1]),1/(2*sqrt_bounds(hi*(1-hi))[0])


def krivine():
    pl,ph = pi_interval()
    a,b = sqrt_bounds(F(2))
    def partial(t):
        return 2*sum(t**(2*k+1)/(2*k+1) for k in range(40))
    t = b-1
    return pl/(2*(partial(t)+2*t**81/(81*(1-t*t)))),ph/(2*partial(a-1))


ROOTS = {
    'Davie':525799286277345,'Reeds':255730213166210,
    'Haagerup':812557858821472,'BV2':769136194659099,
    'inverse2':901515773289340,'inverse3':872930959045366,
    'shift2':363856878824107,'shift3':299540286326588,
    'shift4':260386777069393,'shift5':233393739108161,'shift6':213349370516470
}


def bracket(t):
    return F(t-5,10**15),F(t+5,10**15)


def benchmarks(roots):
    pl,ph = pi_interval()
    f = fish()
    vals = dict(Krivine=krivine(), Fishburn_Reeds=(f,f), projection=(4/ph,4/pl))
    for name,v in roots.items():
        lo,hi = bracket(v)
        if name.startswith('shift'):
            z = shift(int(name[-1]),lo,hi)
        elif name.startswith('inverse'):
            z = konig_comparison(int(name[-1]),lo,hi)
        elif name=='Davie':
            z = shift(0,lo,hi)
        else:
            z = {'Haagerup':haagerup,'Reeds':reeds,'BV2':order_two}[name](lo,hi)
        vals[name] = z
    for d in [9,10]:
        c = F(3*(d+1)*(3*d+7),4*d*(d+2)*(2*d+3))
        l,h = mu_bounds(d)
        vals['cubic%d'%d] = (c/h**2,c/l**2)
    enclosures = {}
    for name,(a,b) in vals.items():
        l,h = a*10**13//1,ceil(b*10**13)
        need(1<a<=b<2 and 0<h-l<=2,"benchmark width "+name)
        enclosures[name] = [l,h]
    return dict(roots=roots,scale=10**13,enclosures=enclosures)

# Independent asymmetric continuous check on complex spheres. A Gaussian
# integer pair denotes a complex scalar. Only rational operations are used.
def cmul(z,w):
    a,b = z
    x,y = w
    return a*x-b*y,a*y+b*x


def pair_dot(v,w):
    return sum(x*y for x,y in zip(v,w,strict=True))


def phase_test(d,grid,params):
    # f,g are linear combinations of 1, z, z|z|^2, z^2 at the first coordinate.
    f = [(1,1),(2,-1),(1,2),(-1,2)]
    g = [(2,-1),(-1,3),(1,-1),(1,1)]
    lam,a = (F(x,SCALE) for x in params[:2])
    def cross(v,w):
        return cmul(v,(w[0],-w[1]))
    def op(h):
        # The cubic splits at E|z|^4 / E|z|^2.
        linear = [v+F(2,d+1)*w for v,w in zip(h[1],h[2],strict=True)]
        return (pair_dot(linear,linear)*F(1,d)
                -(a+lam)*pair_dot(h[2],h[2])*(F(1,choose(d+2,3))-F(4,d*(d+1)**2))
                -lam*(pair_dot(h[0],h[0])+F(1,choose(d+1,2))*pair_dot(h[3],h[3])))
    # Expand (x.bar(y))^(k+1)(bar(x).y)^k. The first coordinate
    # survives with one extra holomorphic power. Group all others by unitary symmetry.
    direct = [F(0),F(0)]
    M = [F(1,choose(d+n-1,n)) for n in range(11)]
    for k,r in enumerate(grid['kernel']):
        for j in range(k+1):
            c = F(*r)*choose(k+1,j+1)*choose(k,j)/choose(d-2+k-j,k-j)
            for s in (0,1):
                for t in (0,1):
                    def moment(u):
                        return sum(v*M[j+1+u+b] for b,v in enumerate(beta_poly(k-j,0)))
                    z = cross(f[1+s],g[1+t])
                    for i in range(2):
                        direct[i] += c*moment(s)*moment(t)*z[i]
    for s,t,n in ((0,0,0),(1,1,1),(1,2,2),(2,1,2),(2,2,3),(3,3,2)):
        for i,v in enumerate(cross(f[s],g[t])):
            direct[i] -= lam*M[n]*v
    def combine(w,sign):
        return [[a+sign*b for a,b in zip(x,y,strict=True)] for x,y in zip(f,w,strict=True)]
    for i,w in enumerate((g,[(-y,x) for x,y in g])):
        need(4*direct[i] == op(combine(w,1))-op(combine(w,-1)) and direct[i]!=0,
             "asymmetric continuous polarization")
    # Both functions divided by 16 are disk-valued.
    need(all(sum(abs(x)+abs(y) for x,y in h)<=16 for h in (f,g)) and
         pair_dot(direct,direct) < (16**2/F(*grid['ratio']))**2,"asymmetric phase bound")


def read(name):
    with gzip.open("cert_"+name+".json.gz","rb") as f:
        p = decode(f.read())
    int_only(p)
    return p


def check_aux(name,p):
    int_only(p)
    if name=="benchmarks":
        need(p['roots']==ROOTS and benchmarks(p['roots'])==p,"benchmark table")
    else:
        need(name=="real_gaussian" and p['params']==REAL_GAUSSIAN and
             p==real_gaussian(p['params']), "real Gaussian table")


def decimal(q,places):
    scale = 10**places
    v = q*scale//1
    return "%d.%0*d"%(v//scale,places,v%scale)


PROBES = {1: [650000000000, 4076167589793], 2: [516543296507, 3943940983322, 1290242078962], 4: [279239305754, 4178815316104, 1368018496036, 694552134641, 484273413731]}


def probe(K,weights):
    params = PROBES[K]
    lam,*coeff = params
    need(len(weights)==1024 and len(coeff)==K,"probe parameters")
    moments,cost = shell_integrals(0,K,lam,weights)
    rows = blocks(0,K,lam,coeff,moments)
    return dict(K=K,weights=weights,params=params,pivots=rows,
                cost=cost,moments=moments,ratio=frac(F(SCALE*UNIT,cost[1])))


def verify_probes(q):
    int_only(q)
    exact(q,"rows")
    need(len(q["rows"])==3,"probe count")
    last = F(1338071,10**6)
    for K,row in zip((1,2,4),q["rows"],strict=True):
        need(row==probe(K,row["weights"]),"probe certificate")
        need(last<F(*row['ratio'])<F(1355846,10**6),"probe order")
        last = F(*row['ratio'])


def main():
    p = read('benchmarks')
    check_aux('benchmarks',p)
    b = p['enclosures']
    for key in sorted(b):
        print("%-16s [%s, %s]"%(key,*(decimal(F(i,p['scale']),13) for i in b[key])))
    def upper(name):
        return F(b[name][1],p['scale'])
    for d in [2,3,4,5,6,0]:
        key = str(d) if d else "gaussian"
        v = read("complex_"+key)
        value = verify_complex(v,d)
        if d:
            phase_test(d,v['grid'],v['params'])
        need(value>upper('shift'+key if d else 'Davie'),"historical comparison")
        extra = ("  radial method <= "+decimal(F(v['cap'],CAP_SCALE),9)) if v['cap'] else ""
        print("complex %-8s > %s  blocks=%d%s"%(key,decimal(value,15),len(v['pivots']),extra))
    direct_test()
    for d in [9,10]:
        v = read('real_%d'%d)
        leaves,old = verify_real(v,d)
        ratio = F(*v['result']['ratio'])
        need(ratio>upper('cubic%d'%d)>=old,"cubic benchmark")
        print("real    %-8d > %s  cover leaves=%d"%(d,decimal(ratio,15),leaves))
    v = read('real_gaussian')
    check_aux('real_gaussian',v)
    value = F(*v['ratio'])
    need(value>upper('Reeds'),"real Gaussian comparison")
    print("real    gaussian > "+decimal(value,15))
    q = read('probes')
    verify_probes(q)
    for row in q['rows']:
        print("Gaussian complex degree %2d > %s"%(2*row['K']+1,decimal(F(*row['ratio']),15)))
    print("PASS  11 certificates, exact rational arithmetic")


if __name__ == '__main__':
    main()
