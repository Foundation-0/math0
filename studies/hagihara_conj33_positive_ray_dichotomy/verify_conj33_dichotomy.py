"""Coefficient identities and exact recurrence witnesses for the dichotomy."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys


class Rejected(Exception):
    pass


class Laurent:
    """Sparse rational coefficients keyed by signed powers of named variables."""

    def __init__(self, value=0):
        if isinstance(value, dict):
            self.terms = {monomial: c for monomial, c in value.items() if c}
        elif isinstance(value, str):
            self.terms = {((value, 1),): F(1)}
        elif isinstance(value, Laurent):
            self.terms = value.terms
        else:
            self.terms = {(): F(value)} if value else {}

    def __add__(self, other):
        result = self.terms.copy()
        for key, coefficient in Laurent(other).terms.items():
            result[key] = result.get(key, 0) + coefficient
        return Laurent(result)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({key: -c for key, c in self.terms.items()})

    def __sub__(self, other):
        return self + -Laurent(other)

    def __rsub__(self, other):
        return Laurent(other) + -self

    def __mul__(self, other):
        result = {}
        for left, a in self.terms.items():
            for right, b in Laurent(other).terms.items():
                powers = dict(left)
                for name, power in right:
                    powers[name] = powers.get(name, 0) + power
                key = tuple(sorted((name, power) for name, power in powers.items() if power))
                result[key] = result.get(key, 0) + a * b
        return Laurent(result)

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            (key, coefficient), = self.terms.items()
            return Laurent({tuple((name, e * power) for name, e in key): F(coefficient)**power})
        result = Laurent(1)
        for _ in range(power):
            result *= self
        return result

    def __eq__(self, other):
        return self.terms == Laurent(other).terms

    def jet(self, variable, through):
        return Laurent({key: c for key, c in self.terms.items()
                        if dict(key).get(variable, 0) <= through})

    def order(self, variable):
        return min((dict(key).get(variable, 0) for key in self.terms), default=None)

    def coefficient(self, variable, power):
        return self.jet(variable, power) - self.jet(variable, power-1)

    def substitute(self, variable, value):
        result = Laurent()
        for key, coefficient in self.terms.items():
            power = dict(key).get(variable, 0)
            rest = tuple((name, degree) for name, degree in key if name != variable)
            result += Laurent({rest: coefficient}) * Laurent(value)**power
        return result


def step(a, b, c, p, q):
    return c + p * b + q * a


def determinant(rows):
    a, b, c = rows
    return sum(a[j] * (b[(j + 1) % 3] * c[(j + 2) % 3]
                       - b[(j + 2) % 3] * c[(j + 1) % 3]) for j in range(3))

def product(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, col)) for col in zip(*right))
                 for row in left)

def unit_root_jet(x, degree):
    return 1+x*F(1,degree)


def clean_integer(value):
    return isinstance(value, int) and not isinstance(value, bool)


def cubic_band(t, c):
    return -2 * t**3 <= c <= 2 * t**3


def refined(beta, alpha, beta_next, alpha_next, k, ki):
    mu = -beta * ki**3 + alpha * ki**4
    nu = alpha * ki
    mu_next = -beta_next * ki**3 + alpha_next * ki**4
    nu_next = alpha_next * ki
    bp = -beta * ki + alpha * ki**2
    bv = beta - alpha * ki
    first = (1, 1, -mu)
    last = ((1-k+bp)*nu+alpha-nu_next, bv-nu_next,
            1-k+bp-(bv-nu_next)*mu)
    middle = (ki*(alpha+bp*nu), 1+ki*bv, ki*bp-(1+ki*bv)*mu)
    return (first, tuple(v + mu_next*w for v, w in zip(middle, last)), last)


def certificate():
    checks = []

    def check(label, actual, expected):
        if actual != expected:
            raise Rejected("algebra " + label)
        checks.append(label)

    a, b, c, l = map(Laurent, ("a", "b", "c", "L"))
    d = step(a, b, c, 1, -l)
    e = step(b, c, d, 1, -l)
    f = step(c, d, e, 1, -l)
    check("comparison", f, -(l-3)*c-(l-2)*b-2*l*a)

    s, z, u, v, q = map(Laurent, ("s", "z", "u", "v", "q"))
    aa = (1+s)*F(1, 3)
    p = 3*aa**2-2*aa
    rr = aa**3-aa**2-p*aa
    limit_factor = (1+s)**2*s**3*(s-2)
    check("limit threshold", 27*(rr+p**3), limit_factor)
    check("limit evaluation", (-p)**3-(-p)**2-p*(-p)-q, -p**3-q)
    Z = Laurent("Z")
    u = (1-z)*F(1, 2)
    factored = (Z-z)*((Z-u)**2+v**2)
    paired_p = -factored.coefficient("Z", 1).substitute("Z", 1)
    paired_q = -factored.jet("Z", 0)
    pair_companion = ((0,1,0),(0,0,1),(paired_q,paired_p,1))
    check("paired root factorisation",
          determinant(tuple(tuple(Z*int(i==j)-entry for j,entry in enumerate(row))
                            for i,row in enumerate(pair_companion))), factored)
    check("paired root modulus gap", u*u+v*v-z*z, -paired_p-z)

    a0, a1, a2, p, q = map(Laurent, ("a0", "a1", "a2", "P", "Q"))
    companion = ((0, 1, 0), (0, 0, 1), (q, p, 1))
    check("companion determinant", determinant(companion), q)
    g, dg, ddg = a0, 3*a1-a0, 9*a2-6*a1+a0
    delta3 = 27*step(a0, a1, a2, p, q)-27*a2+9*a1-a0
    triple_A = 9*p+27*q+2
    triple_B = 9*p+3
    check("triple difference", delta3, triple_A*g+triple_B*dg)
    check("triple first differences", (3*a1, 9*a2-3*a1), (g+dg, dg+ddg))

    x, A, B, gamma, tau, t = map(Laurent, ("x", "A", "B", "gamma", "tau", "t"))
    h, hn = map(Laurent, ("scale","scale_next"))
    triple_step = (g+dg, dg+ddg, ddg+A*g+B*dg)
    for i, (first, second) in enumerate(zip(
        triple_step,
        (g+h*(dg*Laurent(h)**-1), hn*((h*Laurent(hn)**-1)*(dg*Laurent(h)**-1)+(h*h*Laurent(hn)**-1)*(ddg*Laurent(h)**-2)),
         hn**2*(A*Laurent(hn)**-2*g+B*h*Laurent(hn)**-2*(dg*Laurent(h)**-1)+h*h*Laurent(hn)**-2*(ddg*Laurent(h)**-2)))
    )):
        check(f"fractional triple scaling {i}", first, second)
    growing = ((1, x, 0), (0, 1+x, x*(1+x)),
               (x*(1+x)**2*A, x*(1+x)**2*B, (1+x)**2))
    M = ((0, 1, 0), (0, 1, 1), (A, B, 2))
    for i, row in enumerate(growing):
        for j, entry in enumerate(row):
            check(f"Euler matrix {i}{j}", Laurent(entry).jet("x", 1), int(i == j)+x*M[i][j])
    def indicial(y):
        return determinant([[y*int(i == j)-M[i][j] for j in range(3)] for i in range(3)])
    check("indicial characteristic", indicial(gamma), gamma*(gamma-1)*(gamma-2)-B*gamma-A)
    shifted = tau**3-(1+B)*tau-(A+B)
    check("indicial shift", indicial(1+tau), shifted)
    C = A+B
    # Resultant via reduction modulo the monic cubic: multiplication by its derivative.
    matrix = ((-(1+B), 3*C, 0), (0, 2*(1+B), 3*C), (3, 0, 2*(1+B)))
    disc = 4*(1+B)**3-27*C**2
    check("indicial discriminant", -determinant(matrix), disc)
    check("indicial lower factor", (tau-t)**2*(tau+2*t), tau**3-3*t*t*tau+2*t**3)
    check("indicial upper factor", (tau+t)**2*(tau-2*t), tau**3-3*t*t*tau-2*t**3)
    check("two sided cubic band",
          [cubic_band(t0, c0) for t0, c0 in ((0,0),(0,1),(1,-3),(1,-2),(1,2),(1,3))],
          [True, False, False, True, True, False])

    # The n^0, n^-1 and n^-2 coefficients before the fractional scale.
    p1, p2, p3, q1, q2, q3 = map(Laurent, ("p1","p2","p3","q1","q2","q3"))
    P = F(-1,3)+p1*x+p2*x*x+p3*x**3
    Q = F(1,27)+q1*x+q2*x*x+q3*x**3
    check("triple A series", 9*P+27*Q+2,
          (9*p1+27*q1)*x+(9*p2+27*q2)*x*x+(9*p3+27*q3)*x**3)
    check("triple B series", 9*P+3, 9*(p1*x+p2*x*x+p3*x**3))
    c_threshold = (p2+p3)*F(1,3)+2*t**3*F(1,27)
    check("indicial threshold", 27*(q3+c_threshold), 9*p2+9*p3+27*q3+2*t**3)
    check("cube root characteristic",
          determinant(((gamma,-1,0),(0,gamma,-1),(1,0,gamma))), gamma**3+1)
    check("cube root pair", (gamma+1)*(gamma*gamma-gamma+1), gamma**3+1)

    k, beta, alpha, bn, an = map(Laurent, ("k", "beta", "alpha", "bn", "an"))
    ki = Laurent(k)**-1
    a = Laurent("a")
    q0 = a*a*(1-2*a)
    p0 = a*(3*a-2)
    check("double root factor", (gamma-a)**2*(gamma-(1-2*a)),
          gamma**3-gamma**2-p0*gamma-q0)
    # k=3-1/a makes the g recurrence coefficients agree before differencing.
    ga, gb, gc = map(Laurent, ("ga", "gb", "gc"))
    K = 3-Laurent(a)**-1
    pp = p0+a*a*beta
    qq = q0+a**3*alpha-a**3*beta
    gd = gc*Laurent(a)**-1+pp*Laurent(a)**-2*gb+qq*Laurent(a)**-3*ga
    check("double difference", gd-3*gc+3*gb-ga,
          -K*(gc-2*gb+ga)+beta*(gb-ga)+alpha*ga)
    y0, y1, y2 = map(Laurent, ("y0","y1","y2"))
    mu, nu = -beta*ki**3+alpha*ki**4, alpha*ki
    U, V, H = y0, y1-mu*y2, y2+nu*y0
    dg = V-H*ki
    g = U-dg*ki
    observable = (1+nu*ki**2)*y0-ki*y1+(mu*ki+ki**2)*y2
    check("double observable", g, observable)
    third = -k*H+beta*dg+alpha*g
    up = g+dg+(dg+H)*ki
    vp = dg+H+(H+third)*ki
    hp = H+third
    hp_y = hp-an*ki*up
    vp_y = vp+(-bn*ki**3+an*ki**4)*hp_y
    for i, (row, value) in enumerate(zip(refined(beta, alpha, bn, an, k, ki), (up, vp_y, hp_y))):
        for j, basis in enumerate((y0,y1,y2)):
            isolated = Laurent({key: coefficient for key, coefficient in value.terms.items()
                                if (("y"+str(j), 1) in key)})
            check(f"refined matrix {i}{j}", Laurent(row[j])*basis, isolated)
    bp, bv = -beta*ki+alpha*ki**2, beta-alpha*ki
    mun, nun = -bn*ki**3+an*ki**4, an*ki
    check("refined pressure identity", bp*ki, k*mu)
    check("refined middle right cancellation", refined(beta,alpha,bn,an,k,ki)[1][2],
          (k-1)*(mu-mun)-bv*mu*ki+mun*bp-mun*(bv-nun)*mu)

    b1, b2, a1, a2 = map(Laurent, ("b1","b2","a1","a2"))
    beta = b1*x+b2*x*x
    beta_next = beta-b1*x*x
    for j in (1,2):
        alpha = (a1 if j == 1 else a2)*Laurent(x)**j
        N = refined(beta, alpha, beta_next, alpha-j*alpha*x, k, ki)
        bp1 = -b1*ki+(a1*ki**2 if j == 1 else 0)
        bv1 = b1-(a1*ki if j == 1 else 0)
        check(f"first row order {j}", Laurent(N[0][2]).jet("x", 0), 0)
        check(f"lower left order {j}", N[2][0].jet("x", j), 0)
        check(f"lower middle order {j}", N[2][1].jet("x", 1),
              x*(b1-(2*a1*ki if j == 1 else 0)))
        check(f"middle right order {j}", N[1][2].jet("x", 1), 0)
        check(f"middle left order {j}", N[1][0].jet("x", j), alpha*ki)
        check(f"middle diagonal order {j}", N[1][1].jet("x", 1), 1+ki*bv1*x)
        check(f"fast diagonal order {j}", N[2][2].jet("x", 1), 1-k+bp1*x)

    def refined_series(x, beta, alpha, alpha_order, k, inverse_k):
        return refined(beta, alpha, beta*(1-x), alpha*(1-alpha_order*x), k, inverse_k)

    identity = ((1,0),(0,1))
    euler = refined_series(x,b1*x,a2*x*x,2,k,ki)
    euler_block = ((euler[0][0], x*euler[0][1]),
                   ((1+x)*euler[1][0]*Laurent(x)**-1, (1+x)*euler[1][1]))
    slow = tuple(tuple(Laurent(entry).jet("x",1) for entry in row) for row in euler_block)
    correction = tuple(tuple((entry-base)*Laurent(x)**-1 for entry,base in zip(row,base_row))
                       for row,base_row in zip(slow,identity))
    (m00,m01),(m10,m11) = correction
    trace = m00+m11
    det = m00*m11-m01*m10
    check("Euler slow characteristic", (gamma-m00)*(gamma-m11)-m01*m10,
          gamma**2-(1+b1*ki)*gamma-a2*ki)
    disc_slow = trace**2-4*det
    # Clear a^4 k^2 after evaluating the same matrix with the physical coefficients.
    physical_disc = (disc_slow.substitute("b1",p1*Laurent(a)**-2)
                     .substitute("a2",(p2*a+q2)*Laurent(a)**-3))
    numerator = (a**4*k**2*physical_disc).substitute("k",s*Laurent(a)**-1)
    check("slow correction discriminant", numerator, (a*s+p1)**2+4*s*(a*p2+q2))
    check("double threshold numerator substitution", a*(3*a-1), a+p0)
    threshold_b = numerator.substitute("q2",0)*F(1,4)*Laurent(s)**-1
    check("double threshold coefficient", threshold_b, p2*a+(a*s+p1)**2*F(1,4)*Laurent(s)**-1)
    check("double threshold discriminant", physical_disc.substitute("k",s*Laurent(a)**-1),
          4*s*(q2+threshold_b)*Laurent(a)**-4*Laurent(s*Laurent(a)**-1)**-2)

    def endpoint(poly):
        return Laurent(poly).substitute("k",2).substitute("b1",p1)

    for degree in (2,4):
        # A unit-constant jet for (1+x)^(1/degree) has this unique root.
        check(f"next index root factor {degree}",
              (Laurent(unit_root_jet(x,degree))**degree).jet("x",1), 1+x)
    abs_lambda = 1+x*endpoint(trace)*F(1,2)
    abs_rho = -(unit_root_jet(x,2)*endpoint(euler[2][2])).jet("x",1)
    check("Euler endpoint plane modulus", abs_lambda, 1+(2+p1)*x*F(1,4))
    check("Euler endpoint real modulus", abs_rho, 1+(1+p1)*x*F(1,2))
    euler_gap = -p1*F(1,4)
    check("Euler endpoint gap", abs_lambda-abs_rho, x*euler_gap)

    eta = Laurent("eta")
    h = Laurent("root_x")
    square = refined_series(h*h,b1*h*h,-k*eta**2*h*h,1,k,ki)
    ratio = unit_root_jet(h*h,2)
    raw = ((Laurent(square[0][0]), eta*h*square[0][1]),
           (square[1][0]*Laurent(eta)**-1*Laurent(h)**-1*ratio, square[1][1]*ratio))
    turn = tuple(tuple(entry.jet("root_x",2) for entry in row) for row in raw)
    c = (turn[1][1]-1)*Laurent(h)**-2
    check("square root slow diagonal", c, F(1,2)+b1*ki+eta**2*ki)
    check("square root slow block", turn, ((1,eta*h),(-eta*h,1+c*h*h)))
    sh = -c*F(1,4)*Laurent(eta)**-1
    shear = ((1,sh*h),(sh*h,1))
    inverse = ((1+sh**2*h*h,-sh*h),(-sh*h,1+sh**2*h*h))
    # The next-index shear has the same jet through h^2.
    rotated = tuple(tuple(entry.jet("root_x",2) for entry in row)
                    for row in product(product(shear,turn),inverse))
    check("rotation equalisation", rotated,
          ((1+c*h*h*F(1,2),eta*h),(-eta*h,1+c*h*h*F(1,2))))
    plane_square = (rotated[0][0]**2+rotated[0][1]**2).jet("root_x",2)
    abs_lambda = 1+endpoint(plane_square-1)*F(1,2)
    abs_rho = -(unit_root_jet(h*h,4)*endpoint(square[2][2])).jet("root_x",2)
    def squared_endpoint(label, poly):
        constant = poly.jet("eta",0)
        square = poly.coefficient("eta",2)
        check("square root endpoint even "+label, poly, constant+square)
        return constant+square.substitute("eta",1)*(-a1*F(1,2))

    abs_lambda = squared_endpoint("plane jet", abs_lambda)
    abs_rho = squared_endpoint("real jet", abs_rho)
    check("square root endpoint plane modulus", abs_lambda,
          1+(F(1,4)+p1*F(1,4)-3*a1*F(1,8))*h*h)
    check("square root endpoint real modulus", abs_rho,
          1+(F(1,4)+p1*F(1,2)-a1*F(1,4))*h*h)
    square_gap = -p1*F(1,4)-a1*F(1,8)
    check("square root endpoint gap", abs_lambda-abs_rho, h*h*square_gap)

    aa, bb, cc, dd, ee, ff, gg, hh, ii, u, v = map(Laurent, "abcdefghiuv")
    L, D, E = aa+bb*u+cc*v, dd+ee*u+ff*v, gg+hh*u+ii*v
    # The updated line chart has first column (L,D,E), so both lower
    # entries vanish after clearing its leading coordinate L.
    entries = ((aa,bb,cc),(dd,ee,ff),(gg,hh,ii))
    for index, lower in enumerate((D,E), start=1):
        cleared = tuple(L*y-lower*x for x,y in zip(entries[0],entries[index]))
        check(("line below first entry","line below second entry")[index-1],
              sum(c*v0 for c,v0 in zip(cleared,(1,u,v))), 0)
    plane_det = (L*ee-D*bb)*(L*ii-E*cc)-(L*ff-D*cc)*(L*hh-E*bb)
    check("orientation determinant", plane_det,
          L*determinant(((aa,bb,cc),(dd,ee,ff),(gg,hh,ii))))
    l, d, b, shift, err, slow = map(Laurent, ("l","d","b","shift","err","slow"))
    check("cone contraction slack", (l-d*F(1,4))*(l-d*F(1,2))-l*(l-3*d*F(1,4)), d*d*F(1,8))
    check("outside growth slack", l-d*F(1,4)-(l-3*d*F(1,4)), d*F(1,2))
    check("ratio growth slack", l-(l-d)*(1+d*F(1,2)*Laurent(l)**-1),
          d*F(1,2)*(1+d*Laurent(l)**-1))
    forcing = b+(1-k)*b*ki-b*ki
    check("forcing cancellation", forcing, 0)
    check("forcing residual", k*b+(b+shift)*(1-k+err)-(1+slow)*b,
          shift*(1-k+err)+b*(err-slow))
    check("strict order type", [clean_integer(value) for value in (0, -1, False, True, "0")],
          [True, True, False, False, False])
    # Constant threshold disagreement precedes every reciprocal power.
    tail = Laurent("tail")
    difference = F(1,54)-F(1,27)+tail*x
    order = -difference.order("x")
    check("order zero witness", order, 0)
    data = witnesses(check)
    return {"checks": sorted(checks), "order": order, "witnesses": data}


def witnesses(check):
    count = 20
    p = F(-1,3)
    root = F(1,6)
    q = root**3-root**2-p*root

    def orbit(init, P, Q):
        data = list(init)
        for n in range(count):
            data.append(step(*data[-3:], P(n), Q(n)))
        return data

    positive = orbit([1,root,root*root], lambda n: p, lambda n: q)
    check("positive ray orbit", positive, [F(root)**n for n in range(count+3)])
    plane = orbit([2,1-root,(1-root)**2-F(2*q, root)], lambda n: p, lambda n: q)
    check("non-ray finite signs", {int(f > 0)-int(f < 0) for f in plane}, {-1,1})
    neg = -F(1,3)
    neg_q = neg**3-neg**2-p*neg
    negative = orbit([1,neg,neg*neg], lambda n: p, lambda n: neg_q)
    check("negative line orbit", negative, [F(neg)**n for n in range(count+3)])
    boundary = {}
    for side in (1,-1):
        def ratio(n):
            return side*F(1,6*(n+1))
        def zero_q(n):
            return ratio(n)*(ratio(n+1)*ratio(n+2)-ratio(n+1)-p)
        target = [F(1)]
        for n in range(count+2):
            target.append(target[-1]*ratio(n))
        boundary[str(side)] = orbit(target[:3], lambda n: p, zero_q)
        check(f"zero limit orbit {side}", boundary[str(side)], target)
        check(f"zero limit sign {side}", all(side*zero_q(n)>0 for n in range(count)), True)

    # Exact Laurent coefficients of (n+1)^-j via the binomial expansion.
    x = Laurent("x")
    y2 = x*x-2*x**3
    y3 = x**3
    P = F(-1,3)-y2*F(1,9)
    Q = (1+y2+y3)*F(1,27)
    p2, p3, q3 = (poly.terms.get((("x", j),), 0) for poly, j in ((P,2),(P,3),(Q,3)))
    s, C = 1+9*p2, 9*p2+9*p3+27*q3
    check("triple boundary", (s,C), (0,0))
    triple_boundary = list(map(str,(p2,p3,q3,s,C)))
    upper = 4*2**3-27*4**2
    check("upper boundary counterexample", (upper < 0, 4 > 0), (True,True))
    a = F(2,3)
    k = 3-F(1,a)
    P, Q = x-x*x, -F(4,27)-x+x*x
    beta = P*F(a)**-2
    alpha = (a*P+Q-a*a*(1-2*a))*F(a)**-3
    beta1 = beta.coefficient("x",1).substitute("x",1)
    alpha1 = alpha.coefficient("x",1).substitute("x",1)
    beta1, alpha1 = beta1.terms[()], alpha1.terms[()]
    check("coupling witness parameters", (k,beta1,alpha1), (F(3,2),F(9,4),-F(9,8)))
    matrix = refined(beta,alpha,beta.substitute("x",x-x*x),
                     alpha.substitute("x",x-x*x),k,F(1,k))
    neg_mu = F(beta1, k**3)-F(alpha1, k**4)
    lower = beta1-F(2*alpha1, k)
    check("coupling witness upper coefficient", matrix[0][2].jet("x",1), neg_mu*x)
    check("coupling witness lower coefficient", matrix[2][1].jet("x",1), lower*x)
    check("coupling witness values", (neg_mu,lower), (F(8,9),F(15,4)))
    t = Laurent("fourth_root_x")
    eta = Laurent("witness_eta")
    half_step, quarter_step = unit_root_jet(t**4,2), unit_root_jet(t**4,4)
    into_slow = (matrix[0][2].substitute("x",t**4)*t,
                 matrix[1][2].substitute("x",t**4)*half_step*Laurent(eta)**-1*Laurent(t)**-1)
    into_real = (matrix[2][0].substitute("x",t**4)*quarter_step*Laurent(t)**-1,
                 matrix[2][1].substitute("x",t**4)*quarter_step*eta*t)
    left, right = (min(entry.order("fourth_root_x") for entry in column)
                   for column in (into_slow,into_real))
    order = F(left+right,4)
    check("coupling witness order", (left,right,order), (5,5,F(5,2)))
    misindex = orbit([10,0,0], lambda n: 1, lambda n: -4)[6]
    check("comparison indexing", misindex>0, True)
    regimes = {}
    y = Laurent("y")
    for name, offset, P, Q, a, expected, eventual in (
        ("triple-1", 1, p+y, F(1,27)-y*F(1,2), F(1,3), -1, 1),
        ("triple-2", 1, p, F(1,27)-y*y*F(1,54), F(1,3), -2, 1),
        ("triple-3", 2, p, (1-y**3)*F(1,27), F(1,3), -3, 1),
        ("double-1", 1, y, -F(4,27)-y, F(2,3), -1, -1),
        ("double-2", 1, 1-3*y, -1+3*y-y*y, F(1), -2, -1),
        ("double-1-endpoint", 1, 1-3*y, -1+y*F(5,2), F(1), -1, -1),
    ):
        P, Q = Laurent(P), Laurent(Q)
        y_series = x-offset*x*x+offset**2*x**3
        p_exp, q_exp = (value.substitute("y",y_series).jet("x",3) for value in (P,Q))
        p0,p1,p2,p3 = (p_exp.terms.get((("x", i),) if i else (),0) for i in range(4))
        q0 = q_exp.terms[()]
        check("witness P range "+name,
              (p0>-F(1,3) or (p0==-F(1,3) and (p1>0 or (p1==0 and p2>=-F(1,9))))
               and (p0<1 or (p0==1 and p1<-2))), True)
        check("witness critical root "+name, p0, 3*a*a-2*a)
        if a == F(1,3):
            threshold = F(1,27)-p1*x*F(1,3)-p2*x*x*F(1,3)
            depth = 2 if p1>0 else 4
        else:
            b = p2*a+F((a+p0+p1)**2, 4*(3*a-1))
            threshold = a*a*(1-2*a)-p1*a*x-b*x*x
            depth = 3
        difference = q_exp-threshold
        degree = difference.order("x")
        leading = difference.coefficient("x",degree).substitute("x",1).terms[()]
        if a == F(1,3) and degree == 3:
            # Include the irrational term by testing C+2t^3<0 with exact squares.
            C, s = 27*leading+9*(p2+p3), 1+9*p2
            failure = C<0 and 27*C*C>4*s**3
        else:
            failure = leading<0
        check("strict failure witness "+name, (-degree,degree<depth and failure), (expected,True))

        def at(poly, n):
            value = poly.substitute("y",F(1,n+offset))
            return value.terms.get((),0)

        tail_bound = sum(abs(coef) for monomial,coef in Q.terms.items() if monomial)*F(1,28)
        check("eventual Q sign "+name, eventual*q0>tail_bound, True)
        check("nonzero witness "+name, all(at(Q, n) for n in range(27)), True)
        init = (1,F(1,3),F(1,9)) if name=="triple-1" else (1,2,1)
        terms = orbit(init,lambda n:at(P,n),lambda n:at(Q,n))
        check("finite witness signs "+name, min(terms)<0<min(terms[:3]), True)
        first_negative = next(n for n,value in enumerate(terms) if value<0)
        regimes[name] = dict(failure_exponent=-degree, eventual_Q_sign=eventual,
                             first_negative=first_negative, terms=list(map(str,terms)))
    unbounded = orbit([1,1,1], lambda n: p, lambda n: -(n+1))
    check("unbounded finite signs", (min(unbounded)<0<max(unbounded)), True)
    return {"positive": list(map(str,positive)), "plane":list(map(str,plane)),
            "negative":list(map(str,negative)), "zero_limit":{k:list(map(str,r)) for k,r in boundary.items()},
            "triple_boundary":triple_boundary, "upper_disc": upper,
            "coupling":list(map(str,(neg_mu,lower,order))), "unbounded": list(map(str,unbounded)),
            "regimes": regimes, "comparison_index_counterexample": misindex}


def main():
    parser = argparse.ArgumentParser()
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--check", action="store_true")
    flags.add_argument("--write", action="store_true")
    args = parser.parse_args()
    path = Path(__file__).absolute().with_name("CERTIFICATE.json")
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise Rejected("certificate file type")
    record = certificate()
    encoded = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
    if args.write and not path.exists():
        with path.open("xb") as file:
            file.write(encoded)
    else:
        if not path.is_file():
            raise Rejected("certificate missing")
        supplied = path.read_bytes()
        try:
            decoded = json.loads(supplied, parse_float=F, parse_constant=F)
        except (ValueError, UnicodeError) as exc:
            raise Rejected("certificate JSON") from exc
        if not isinstance(decoded, dict) or not clean_integer(decoded.get("order")):
            raise Rejected("certificate order type")
        if supplied != encoded:
            raise Rejected("certificate content")
    print(f"primary PASS ({len(record['checks'])} exact checks)")


if __name__ == "__main__":
    try:
        main()
    except Rejected as exc:
        print(f"REJECT {exc}")
        sys.exit(3)
