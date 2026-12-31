"""Replay compressed integer cubic games and their rational dual bounds.

Only exact arithmetic. See REPORT.md for the derivation of the cut
and PSD identities implemented here.
"""
import gzip
import hashlib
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
        a = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(16))
        return a, a+F(1,33*q**33)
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
    if n == 3:
        zmin = F(11,1000)
        need(lower <= x0 and zmin <= z0, "small fourth-order region")
        for u in [zmin,z0]:
            positive(add(r,mul(p,[u]),[t*u*u]),0,lower)
        psd.extend(fine4(s,slack,lower,zmin,strips,K,J,A,B,C))
    else:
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


def check_tail(d, c, tail, bound, mu_lo, xi):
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
         beta*gamma+(alpha-beta)*d*mu_lo**2*(1-tail)**2 <= bound,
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
    # Cross-check against the exact parameter table in REPORT.md section 3.
    table = {
        4: (F(7000,5211), F(1575,10000), F(471,100000), F(51,100), F(32,100)),
        5: (F(1000,611), F(112,1000), F(46,10000), F(47,100), F(36,100)),
        6: (F(35,18), F(1,10), F(43296,10**7), F(44,100), F(41,100)),
        7: (F(40000,17727), F(91,1000), F(40786,10**7), F(42,100), F(46,100)),
        8: (F(4125,1604), F(84,1000), F(38553,10**7), F(41,100), F(51,100)),
    }[d]
    need((c,s,slack,eps,tail) == table, "parameter table mismatch")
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
    bound = mu_hi**2*(1-c*F(3*d+1,(d+1)**2)+slack/scale)
    need(bound > 0 and 0 < mu_lo <= mu_hi,"hemisphere bound")
    check_tail(d,c,tail,bound,mu_lo,xi)
    # Finite dual identity in the two first-moment vectors. The lifted cut
    # majorizes the score by xi/4 times the squared norm of their difference.
    w = [xi/4,1-xi/2,xi/4]
    need(min(w) >= 0 and sum(w) == 1 and w[1]-2*w[0] == 1-xi,
         "cut multipliers")
    residual = [[w[0],(w[1]-1)/2],[(w[1]-1)/2,w[2]]]
    need(residual == [[xi/4,-xi/4],[-xi/4,xi/4]],"finite dual identity")
    psd.append(ldl(residual))
    return c,bound,psd,rows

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



# Extra fourth-order certificate. All polynomials in the seven free
# coefficients of a harmonic cubic are compared coefficient by coefficient.
A0,A1,A2 = F(275625,46189),F(77175,3553),F(1587600,46189)
G0,G1 = F(315,143),F(63,143)


def sphere_identities():
    # Pack exponents in base 32 for x,y,z, then base 7 for the
    # coefficients (degree at most 18 and at most 6 respectively).
    X,Y,Z = 1,32,1024
    stride = 32**3
    basic = [{3*X:1,X+2*Z:-3},{3*Y:1,Y+2*Z:-3},
             {2*X+Y:1,Y+2*Z:-1},{2*Y+X:1,X+2*Z:-1},
             {2*X+Z:3,3*Z:-1},{2*Y+Z:3,3*Z:-1},{X+Y+Z:1}]
    h = {stride*7**i+p:v for i,t in enumerate(basic) for p,v in t.items()}
    def prod(p,q):
        out = {}
        for a,x in p.items():
            for b,y in q.items():
                out[a+b] = out.get(a+b,0)+x*y
        return out
    def combine(*terms):
        out = {}
        for scale,p in terms:
            for key,v in p.items():
                out[key] = out.get(key,0)+scale*v
        return {key:v for key,v in out.items() if v}
    def df(k):
        return k*df(k-2) if k > 1 else 1
    def avg(f):
        out = {}
        for key,v in f.items():
            k = key%stride
            a,b,c = k%32,k//32%32,k//1024
            if (a|b|c)&1 or not v:
                continue
            w = F(df(a-1)*df(b-1)*df(c-1),df(a+b+c+1))
            out[key-k] = out.get(key-k,0)+v*w
        return out
    def power(f,k):
        # (x.y)^k integrated in y against f(y)
        if k == 0:
            return avg(f)
        out = {}
        for i in range(k+1):
            for j in range(k-i+1):
                e = X*i+Y*j+Z*(k-i-j)
                scale = choose(k,i)*choose(k-i,j)
                for key,v in avg(prod(f,{e:1})).items():
                    out[key+e] = scale*v
        return out
    h2 = prod(h,h)
    N = avg(h2)
    h3 = prod(h,h2)
    m = combine((F(15,2),power(h2,2)),(F(-5,2),N))
    D = avg(prod(m,m))
    p = prod(h,m)
    Q = combine((F(35,2),power(p,3)),(F(-21,2),power(p,1)))
    T = avg(prod(Q,Q))
    N2 = prod(N,N)
    need(not combine((1,avg(prod(h2,h2))),(-G0,N2),(-G1,D)),"fourth moment")
    need(not combine((1,avg(prod(h3,h3))),(-A0,prod(N,N2)),
                     (-A1,prod(N,D)),(A2,T)),"sixth moment")
    need(not combine((1,avg(prod(h,Q))),(-1,D)), "mixed moment")


def bern_axis(lines,shift,scale):
    # Map each p(t) to p(shift+scale*t) in the Bernstein basis.
    n = len(lines[0])-1
    c = [[choose(i,j)*shift**(i-j) for i in range(j,n+1)] for j in range(n+1)]
    b = [[F(choose(i,j),choose(n,j))*scale**j for j in range(i+1)]
         for i in range(n+1)]
    out = []
    for line in lines:
        q = [dot(line[j:],row) for j,row in enumerate(c)]
        out.append([dot(q[:i+1],row) for i,row in enumerate(b)])
    return out


def integral_table(table):
    den = 1
    for row in table:
        for x in row:
            a,b = den,x.denominator
            while b:
                a,b = b,a%b
            den = den//a*x.denominator
    return [[x.numerator*(den//x.denominator) for x in row] for row in table]


def bern_check(table,depth=32):
    if all(min(row) >= 0 for row in table):
        return
    need(depth > 0 and min(table[i][j] for i in (0,-1) for j in (0,-1)) >= 0,
         "bivariate Bernstein")
    left,right = [],[]
    for row in zip(*table):
        a,b = [],[]
        for i in range(len(row)-1,-1,-1):
            a.append(row[0]<<i)
            b.append(row[-1]<<i)
            row = [row[j]+row[j+1] for j in range(i)]
        left.append(a)
        right.append(b[::-1])
    bern_check(left,depth-1)
    bern_check(right,depth-1)


def profile4(P,H,b,c):
    # R=h^2/Y. Show V >= 0 and V^2 >= 4R W0^2/Y.
    # Polynomials indexed by Y-power then R-power.
    a,q = F(7,9),F(7,3)
    need(P >= q*F(3,5) and H >= 0 and b > 0 and c > 0 and
         (2/P-b*b/(4*c)) >= F(1,2), "fourth-order parameters")
    def times(f,g):
        out = {}
        for (i,j),u in f.items():
            for (k,l),v in g.items():
                out[i+k,j+l] = out.get((i+k,j+l),0)+u*v
        return out
    def plus(*terms):
        out = {}
        for scale,p in terms:
            for key,v in p.items():
                out[key] = out.get(key,0)+scale*v
        return out
    D = {(0,0):1,(1,0):-a}
    D2 = times(D,D)
    V = plus((1,times(D,{(0,0):P,(0,1):2/P,(1,2):-b,(2,3):c})),(H,{(1,0):1}))
    L = times(D,{(1,0):q})
    p0 = plus((1,times(V,V)),(-4,times(D2,{(0,1):2,(1,1):-a})))
    p1 = plus((-2,times(V,L)),(1,times(D2,{(0,1):2,(1,1):a})))
    p2 = plus((1,times(L,L)),(1,times(D2,{(0,1):F(1,2),(1,1):-a/4})))
    # Bernstein control polynomials for z^2 in [0,1].
    for poly in (p0,plus((1,p0),(F(1,2),p1)),plus((1,p0),(1,p1),(1,p2))):
        table = [[poly.get((i,j),0) for i in range(7)] for j in range(7)]
        T = list(zip(*bern_axis(table,F(0),F(3,5))))
        for scale in (-P*P/2,32-P*P/2):
            bern_check(integral_table(bern_axis(T,P*P/2,scale)))


def fine4(s,slack,xmax,zmax,rows,K,J,A,B,C):
    sphere_identities()
    e = F(1,3)
    lam = K[1][1]+K[0][1]**2/(-K[0][0])
    tau = J[1][1]+J[0][1]**2/(1+4*e-J[0][0])
    need(lam >= 0 and tau >= 0, "fourth-order multipliers")
    psd = [ldl([[-K[0][0],-K[0][1]],[-K[0][1],lam-K[1][1]]])]
    cc = C+e*lam-tau-(1-e)*lam**2/(2*B)
    need(cc < 0,"fourth-order Z sign")
    lo = F(0)
    for upper,p,b0,c0 in rows:
        hi,P,b,c = F(upper,1000),F(p,1000),F(b0,10000),F(c0,10000)
        need(lo < hi <= xmax, "small box cover")
        H = A+e*P-(B+lam)*hi+cc*zmax
        profile4(P,H,b,c)
        # N <= 2X <= 2hi. Complete the square in D/N^2 >= 0.
        penalty = c*A0+max(0,c*A1-b*G1/(2*hi))**2/(4*c*A2)
        root = max(lo,min(hi,(P-2+2*s)/(2*(4*e+s))))
        v = slack+(2-2*s-P)*root+(4*e+s)*root**2
        positive([v,1-2/P,b*G0,-penalty],0,2*hi)
        lo = hi
    need(lo == xmax, "incomplete fourth-order cover")
    return psd


def verify(p,d):
    try:
        return verify_fields(p,d)
    except (TypeError,IndexError,KeyError,ZeroDivisionError,OverflowError) as exc:
        raise ValueError("invalid certificate structure or scalar") from exc


def verify_fields(p,d):
    int_only(p)
    exact(p,"d dual pivots cover grid coeff witness_rule result")
    need(d in (4,5,6,7,8) and p["d"] == d,"dimension")
    need(p["witness_rule"] == [d,d],"witness sign rule")
    c,bound,pivots,rows = parameters(d,p["dual"])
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
    if d == 4:
        old = F(9624375,63093368)*pi_interval()[1]**2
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


def mutations(raw,four):
    # Each change is replayed without a checksum gate. Low-level numerical
    # attacks at the end exercise PSD rejection even for singular forms.
    orig = decode(raw)
    grid, out = orig["grid"], orig["result"]
    N,L = grid["N"],grid["L"]
    changes = [
        (("dual","psd"),-1),(("dual","psd"),0),(("pivots",-1,1),[-1,1]),
        (("d",),4), (("d",),6),
        (("result","B"),out["B"]-1),(("result","B"),out["B"]+1),
        (("result","Q"),-out["Q"]),(("result","Q"),out["Q"]+1),
        (("result","witness"),out["B"]+1),(("result","witness"),out["witness"]-1),
        (("result","R"),out["R"]-1),(("result","size"),out["size"]//2),
        (("result","ratio",0),out["ratio"][0]+1),
        (("result","ratio",1),0),(("result","scale"),0),
        (("result","quadrature_error"),[0,1]),
        (("coeff",0),-orig["coeff"][0]),(("coeff",1),-orig["coeff"][1]),
        (("coeff",),[-x for x in orig["coeff"]]),(("coeff",1),0),
        (("grid","nodes",1,0),L+1),(("grid","nodes",2*N,1),L+1),
        (("grid","nodes",3,1),-1),(("grid","nodes",0),[0,L]),
        (("grid","nodes",N),[L,L]),(("grid","weights",0,0),0),
        (("grid","weights",-1,N),-1),(("grid","weights",1,8),grid["weights"][1][8]+1),
        (("grid","weights"),grid["weights"][:-1]),(("grid","N"),N+1),
        (("grid","L"),L-1),(("grid","W"),1),
        (("witness_rule",0),-5),(("witness_rule",1),2),
        (("dual","slack"),1),(("dual","s"),0),(("dual","eps"),999999999),
        (("dual","x0"),0),(("dual","split"),1),(("dual","tail"),300000000),
        (("dual","z0"),-1),(("dual","rows",0,2),-1),
        (("dual","rows",1,0),990),(("dual","rows",0,1),-1),
        (("dual","rows",1,3),1200),(("dual","rows",0,4),1),
        (("dual","rows",1,4),1),(("dual","rows",0,4),500),
        (("dual","s"),113000000),(("dual","eps"),480000000),
        (("dual","slack"),4700000),(("dual","tail"),350000000),
        (("pivots",0,0,0),-1),(("pivots",1,1),[1,1]),
        (("pivots",2,0,1),0),(("cover",),[]),
    ]
    for i,tree in enumerate(orig["cover"]):
        changes.extend([(("cover",i),tree[:-1]),(("cover",i),tree+[0]),
                        (("cover",i),[0]),(("cover",i,0),2)])
    killed = 0
    for path,x in changes:
        p = decode(raw)
        v = p
        for key in path[:-1]:
            v = v[key]
        need(v[path[-1]] != x,"no-op mutation")
        v[path[-1]] = x
        try:
            verify(p,5)
        except ValueError:
            killed += 1
        else:
            raise ValueError("mutation survived "+str(path))
    strips = decode(four)["dual"]["strips"]
    attacks = [strips[:-1],strips[1:2]+strips,[strips[0],strips[0]]+strips[1:]]
    for i,v in ((1,0),(2,-1),(3,0),(2,100000)):
        altered = [row[:] for row in strips]
        altered[0][i] = v
        attacks.append(altered)
    for attack in attacks:
        p = decode(four)
        p["dual"]["strips"] = attack
        try:
            verify(p,4)
        except ValueError:
            killed += 1
        else:
            raise ValueError("fourth-order mutation survived")
    matrices = ([[1,2],[2,1]],[[0,1],[1,0]],[[1,1],[0,1]],[[-1]])
    for matrix in matrices:
        try:
            ldl(matrix)
        except ValueError:
            killed += 1
        else:
            raise ValueError("bad PSD matrix accepted")
    need(killed == len(changes)+len(matrices)+len(attacks) and killed >= 40,"mutation count")
    return killed


def decimal(q,places):
    v = (q.numerator*10**places)//q.denominator
    return str(v//10**places)+"."+str(v%10**places).zfill(places)


def main():
    direct_test()
    print("Independent direct expansion passed (32 by 32)")
    for d in range(4,9):
        with open("cert_dual_%d.json.gz"%d,"rb") as f:
            data = f.read()
        raw = gzip.decompress(data)
        if d == 4:
            four = raw
        if d == 5:
            small = raw
        cert = decode(raw)
        leaves,old = verify(cert,d)
        out = cert["result"]
        q = F(*out["ratio"])
        places = 12
        need((q-old)*10**10 > ((q-old)*10**10)//1, "strict gain")
        need(q*10**places > (q*10**places)//1,"strict output truncation")
        print("d=%d size=%d leaves=%d K_G>%s gain>%s witness/B>=%s sha256=%s"%
              (d,out["size"],leaves,decimal(q,places),decimal(q-old,10),
               decimal(F(out["witness"],out["B"]),9),hashlib.sha256(data).hexdigest()))
    k = mutations(small,four)
    print("Mutations %d/%d rejected, 0 survived"%(k,k))


if __name__ == "__main__":
    main()
