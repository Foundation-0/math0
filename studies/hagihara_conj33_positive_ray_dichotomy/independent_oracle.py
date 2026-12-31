"""Independent oracle using packed exponent indices and matrix composition."""
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys


class Mismatch(Exception):
    pass


class Form:
    """Group algebra on exponent vectors whose slots have radix 256.

    The calculations use fewer than 128 powers in each slot, so signed
    exponents remain uniquely decodable. Multiplication adds packed indices.
    """
    slots = {}

    def __init__(self, item):
        if isinstance(item, Form):
            self.coeff = item.coeff
        elif isinstance(item, dict):
            self.coeff = {i: v for i, v in item.items() if v}
        else:
            self.coeff = {0: Fraction(item)} if item else {}

    @classmethod
    def variable(cls, name):
        slot = cls.slots.setdefault(name, 256**len(cls.slots))
        return cls({slot: Fraction(1)})

    def __add__(self, value):
        out = self.coeff.copy()
        for index, n in Form(value).coeff.items():
            out[index] = n + out.get(index, 0)
        return Form(out)

    __radd__ = __add__

    def __mul__(self, value):
        out = {}
        for i, n in self.coeff.items():
            for j, m in Form(value).coeff.items():
                out[i+j] = out.get(i+j, 0) + n*m
        return Form(out)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, value):
        return self + Form(value)*-1

    def __rsub__(self, value):
        return self*-1 + value

    def __pow__(self, n):
        if n < 0:
            (i, v), = self.coeff.items()
            return Form({i*n: Fraction(v)**n})
        if n == 0:
            return Form(1)
        half = self.__pow__(n//2)
        return half*half*self if n%2 else half*half

    def __eq__(self, value):
        return self.coeff == Form(value).coeff

    @staticmethod
    def degree(index, slot):
        return ((index+slot//2+128*slot) % (slot*256))//slot-128

    def series(self, order, name="x"):
        slot = self.slots[name]
        return Form({idx: coef for idx, coef in self.coeff.items()
                     if self.degree(idx, slot) <= order})

    def evaluate(self, name, value):
        slot = self.slots[name]
        total = Form(0)
        for index, coefficient in self.coeff.items():
            degree = self.degree(index, slot)
            total += Form({index-degree*slot: coefficient}) * Form(value)**degree
        return total

    def order(self, name):
        return min(self.degree(index, self.slots[name]) for index in self.coeff)

    def coefficient(self, name, degree):
        return self.coeff.get(degree*self.slots[name], 0)


def dot_rows(A, B):
    return [[sum(a*b for a,b in zip(row, col)) for col in zip(*B)] for row in A]


def signed_product(A):
    total = 0
    for perm in permutations(range(len(A))):
        inversions = sum(perm[i] > perm[j] for i in range(len(A)) for j in range(i+1,len(A)))
        term = -1 if inversions % 2 else 1
        for i,j in enumerate(perm):
            term *= A[i][j]
        total += term
    return total


def characteristic(A, z):
    return signed_product([[int(i==j)*z-a for j,a in enumerate(row)] for i,row in enumerate(A)])

def unit_root_jet(x, degree):
    return Form(1)+x*Fraction(1,degree)


def int_field(value):
    return type(value) is int


def real_band(t, C):
    upper_extremum = 2*t*t*t - C
    lower_extremum = -2*t*t*t - C
    return upper_extremum >= 0 >= lower_extremum


def derive():
    labels = []

    def prove(name, left, right=0):
        if left != right:
            raise Mismatch("algebra " + name)
        labels.append(name)

    var = Form.variable
    x = var("x")
    a,b,c,L = map(var, ("a","b","c","L"))
    auxiliary = [[0,1,0],[0,0,1],[-L,1,1]]
    third = dot_rows(dot_rows(auxiliary, auxiliary), auxiliary)[2]
    prove("comparison", dot_rows([third], [[a],[b],[c]])[0][0],
          (3-L)*c+(2-L)*b-2*L*a)
    s,z,u,v,q = map(var, ("s","z","u","v","q"))
    critical = (s+1)*Fraction(1,3)
    p = (s*s-1)*Fraction(1,3)
    value = critical*critical*(1-2*critical)
    limit_product = (s-2)*s**3*(s+1)**2
    prove("limit threshold", limit_product, 27*(value+p**3))
    companion = [[0,1,0],[0,0,1],[q,p,1]]
    prove("limit evaluation", characteristic(companion, -p), -(p**3+q))
    u = (1-z)*Fraction(1,2)
    modulus = u*u+v*v
    paired_p, paired_q = -modulus-2*z*u, z*modulus
    paired = [[0,1,0],[0,0,1],[paired_q,paired_p,1]]
    Z = var("Z")
    prove("paired root factorisation", characteristic(paired,Z),
          (Z-z)*((Z-u)*(Z-u)+v*v))
    prove("paired root modulus gap", -paired_p-z, modulus-z*z)
    prove("companion determinant", signed_product(companion), q)

    # Rescale the next state by the factor 3, then use the forward-difference basis.
    diff = [[1,0,0],[-1,1,0],[1,-2,1]]
    inverse = [[1,0,0],[1,1,0],[1,2,1]]
    diag = [[1,0,0],[0,3,0],[0,0,9]]
    back = [[1,0,0],[0,Fraction(1,3),0],[0,0,Fraction(1,9)]]
    gstep = dot_rows(dot_rows(dot_rows(dot_rows(diff,diag),companion),back),inverse)
    gstep = [[3*entry for entry in row] for row in gstep]
    A0, B0 = 9*p+27*q+2,9*p+3
    prove("triple difference", gstep[2], [A0,B0,1])
    prove("triple first differences", gstep[:2], [[1,1,0],[0,1,1]])
    A,B,z,tau,t = map(var, ("A","B","gamma","tau","t"))
    h, H = var("scale"), var("scale_next")
    source = [[1,1,0],[0,1,1],[A,B,1]]
    scaled = dot_rows(dot_rows([[1,0,0],[0,Form(H)**-1,0],[0,0,Form(H)**-2]],source),
                      [[1,0,0],[0,h,0],[0,0,h*h]])
    targets = [[1,h,0],[0,h*Form(H)**-1,h*h*Form(H)**-1],[A*Form(H)**-2,B*h*Form(H)**-2,h*h*Form(H)**-2]]
    for i, row in enumerate(targets):
        prove(f"fractional triple scaling {i}", scaled[i], row)
    Euler = dot_rows(dot_rows([[1,0,0],[0,1+x,0],[0,0,(1+x)**2]],
                              [[1,1,0],[0,1,1],[x**3*A,x**2*B,1]]),
                     [[1,0,0],[0,x,0],[0,0,x*x]])
    Euler = [[v*(1 if i==0 else Form(x)**-i) for v in row] for i,row in enumerate(Euler)]
    M = [[0,1,0],[0,1,1],[A,B,2]]
    for i,row in enumerate(Euler):
        for j,v in enumerate(row):
            prove(f"Euler matrix {i}{j}", Form(v).series(1), int(i==j)+x*M[i][j])
    prove("indicial characteristic", characteristic(M,z), z*((z-1)*(z-2)-B)-A)
    S,C = 1+B,A+B
    shifted = tau*(tau*tau-S)-C
    prove("indicial shift", characteristic(M,tau+1), shifted)
    # For a cubic with critical points +/-t, the discriminant is
    # -27 times the product of the critical values. Substitute S=3t^2.
    lo,hi = 2*t**3-C,-2*t**3-C
    discriminant = -27*lo*hi
    prove("indicial discriminant", discriminant, 4*(3*t*t)**3-27*C*C)
    prove("indicial lower factor", tau*(tau*tau-3*t*t)-(-2*t**3), (tau+2*t)*(tau-t)**2)
    prove("indicial upper factor", tau*(tau*tau-3*t*t)-2*t**3, (tau-2*t)*(tau+t)**2)
    p1,p2,p3,q1,q2,q3 = map(var, ("p1","p2","p3","q1","q2","q3"))
    c = (p2+p3)*Fraction(1,3)+2*t**3*Fraction(1,27)
    prove("indicial threshold", 27*(q3+c), 9*p2+9*p3+27*q3+2*t**3)
    prove("two sided cubic band", [real_band(0,0),real_band(0,1),real_band(1,-3),
                                    real_band(1,-2),real_band(1,2),real_band(1,3)],
          [True,False,False,True,True,False])
    p_series = Fraction(-1,3)+x*(p1+x*(p2+x*p3))
    q_series = Fraction(1,27)+x*(q1+x*(q2+x*q3))
    prove("triple A series", sum((9*p+27*q)*Form(x)**i for i,(p,q) in
                                enumerate(zip((0,p1,p2,p3),(0,q1,q2,q3)))), 9*p_series+27*q_series+2)
    prove("triple B series", 9*x*(p1+x*p2+x*x*p3), 3+9*p_series)
    prove("cube root characteristic", characteristic([[0,1,0],[0,0,1],[-1,0,0]],z), 1+z**3)
    prove("cube root pair", z*(z*z)+1, (z+1)*(z*(z-1)+1))

    a,k,B,A,BN,AN = map(var, ("a","k","beta","alpha","beta_next","alpha_next"))
    ik = Form(k)**-1
    p0 = a*(3*a-2)
    q0 = a*a*(1-2*a)
    physical = [[0,1,0],[0,0,1],[q0,p0,1]]
    prove("double root factor", characteristic(physical,z), (z-a)*(z-a)*(z+2*a-1))
    phys = [[0,1,0],[0,0,1],[q0+a**3*(A-B),p0+a*a*B,1]]
    scale = [[1,0,0],[0,Form(a)**-1,0],[0,0,Form(a)**-2]]
    undo = [[1,0,0],[0,a,0],[0,0,a*a]]
    changed = dot_rows(dot_rows(dot_rows(dot_rows(diff,scale),phys),undo),inverse)
    prove("double difference", [Form(a)**-1*v for v in changed[2]], [A,B,Form(a)**-1-2])

    def block(B,A,BN,AN,k=k,ik=ik):
        # G in (u,v,phi) is obtained directly from the difference matrix.
        transform = [[1,ik,0],[0,1,ik],[0,0,1]]
        untransform = [[1,-ik,ik**2],[0,1,-ik],[0,0,1]]
        G = dot_rows(dot_rows(transform, [[1,1,0],[0,1,1],[A,B,1-k]]), untransform)
        mu = ik**3*(A*ik-B)
        nu = A*ik
        mun = ik**3*(AN*ik-BN)
        nun = AN*ik
        basis = [[1,0,0],[0,1,-mu],[nu,0,1]]
        next_inverse = [[1,0,0],[-mun*nun,1,mun],[-nun,0,1]]
        return dot_rows(dot_rows(next_inverse,G),basis), dot_rows(untransform,basis)[0]

    N, obs = block(B,A,BN,AN)
    mu, nu = -B*ik**3+A*ik**4, A*ik
    prove("double observable", obs, [1+nu*ik**2,-ik,mu*ik+ik**2])
    pressure = (A*ik-B)*ik
    velocity = B-A*ik
    row0 = [1,1,-mu]
    row2 = [(1-k+pressure)*nu+A-AN*ik,velocity-AN*ik,
            1-k+pressure-(velocity-AN*ik)*mu]
    local = [(A+pressure*nu)*ik,1+velocity*ik,pressure*ik-(1+velocity*ik)*mu]
    row1 = [v+(AN*ik-BN)*ik**3*w for v,w in zip(local,row2)]
    for i,row in enumerate((row0,row1,row2)):
        for j,value in enumerate(row):
            prove(f"refined matrix {i}{j}", N[i][j], value)
    mun, nun = (AN*ik-BN)*ik**3, AN*ik
    prove("refined pressure identity", pressure*ik, k*mu)
    prove("refined middle right cancellation", N[1][2],
          (k-1)*(mu-mun)-velocity*mu*ik+mun*pressure-mun*(velocity-nun)*mu)

    b1,b2,a1,a2 = map(var, ("b1","b2","a1","a2"))
    for j, alpha in ((1,a1*x),(2,a2*x*x)):
        beta = x*(b1+x*b2)
        state,_ = block(beta,alpha,beta-b1*x*x,alpha*(1-j*x))
        V = b1-((a1*ik) if j==1 else 0)
        prove(f"first row order {j}", state[0][2].series(0))
        prove(f"lower left order {j}", state[2][0].series(j))
        prove(f"lower middle order {j}", state[2][1].series(1),
              (V-(a1*ik if j==1 else 0))*x)
        prove(f"middle right order {j}", state[1][2].series(1))
        prove(f"middle left order {j}", state[1][0].series(j), alpha*ik)
        prove(f"middle diagonal order {j}", state[1][1].series(1), 1+V*ik*x)
        prove(f"fast diagonal order {j}", state[2][2].series(1), 1-k-V*ik*x)

    two = Fraction(1,2)
    def diagonal(a,b):
        return [[a,0],[0,b]]

    def scale_slow(matrix, scaling, next_scaling):
        return dot_rows(dot_rows(next_scaling,[row[:2] for row in matrix[:2]]),scaling)

    euler,_ = block(b1*x,a2*x*x,b1*x*(1-x),a2*x*x*(1-2*x))
    slow = scale_slow(euler,diagonal(1,x),diagonal(1,1+x))
    slow[1] = [entry*Form(x)**-1 for entry in slow[1]]
    slow_matrix = [[(Form(entry).series(1)-int(i==j))*Form(x)**-1
                    for j,entry in enumerate(row)] for i,row in enumerate(slow)]
    char = characteristic(slow_matrix,z)
    prove("Euler slow characteristic", char, z*z-(1+b1*ik)*z-a2*ik)
    linear = (char.series(1,"gamma")-char.series(0,"gamma")).evaluate("gamma",1)
    disc = linear**2-4*char.series(0,"gamma")
    physical = disc.evaluate("b1",p1*Form(a)**-2).evaluate("a2",(a*p2+q2)*Form(a)**-3)
    numerator = (a**4*k**2*physical).evaluate("k",s*Form(a)**-1)
    prove("slow correction discriminant", numerator, (p1+a*s)**2+4*s*(q2+a*p2))
    prove("double threshold numerator substitution", a+p0, a*(3*a-1))
    threshold_b = (numerator.evaluate("q2",0)*Form(s)**-1)*Fraction(1,4)
    prove("double threshold coefficient", threshold_b, a*p2+(a*s+p1)**2*Form(s)**-1*Fraction(1,4))
    requested_disc = 4*s*(q2+threshold_b)*Form(a)**-4*ik**2
    prove("double threshold discriminant", physical.evaluate("k",s*Form(a)**-1),
          requested_disc.evaluate("k",s*Form(a)**-1))

    def end(poly):
        return poly.evaluate("b1",p1).evaluate("k",2)

    for degree in (2,4):
        jet = unit_root_jet(x,degree)
        repeated = Form(1)
        for _ in range(degree):
            repeated = (repeated*jet).series(1)
        prove(f"next index root factor {degree}", repeated, 1+x)
    abs_lambda = 1-x*end(linear)*two
    abs_rho = -(unit_root_jet(x,2)*end(euler[2][2])).series(1)
    prove("Euler endpoint plane modulus", abs_lambda, 1+(p1+2)*x*Fraction(1,4))
    prove("Euler endpoint real modulus", abs_rho, 1+(p1+1)*x*two)
    euler_gap = abs_lambda-abs_rho
    prove("Euler endpoint gap", euler_gap, -x*p1*Fraction(1,4))

    eta,h = map(var, ("eta","root_x"))
    beta,alpha = b1*h*h,-k*eta*eta*h*h
    square,_ = block(beta,alpha,beta*(1-h*h),alpha*(1-h*h))
    turn = scale_slow(square,diagonal(1,eta*h),
                      diagonal(1,unit_root_jet(h*h,2)*Form(eta)**-1*Form(h)**-1))
    turn = [[Form(entry).series(2,"root_x") for entry in row] for row in turn]
    c = (turn[1][1]-1)*Form(h)**-2
    prove("square root slow diagonal", c, two+(b1+eta*eta)*ik)
    prove("square root slow block", turn, [[1,eta*h],[-eta*h,1+c*h*h]])
    shear = -c*Form(eta)**-1*Fraction(1,4)
    K = [[1,shear*h],[shear*h,1]]
    adjugate = [[1,-shear*h],[-shear*h,1]]
    scaled = dot_rows(dot_rows(K,turn),adjugate)
    rotated = [[(entry*(1+shear**2*h*h)).series(2,"root_x") for entry in row]
               for row in scaled]
    center = 1+c*h*h*two
    prove("rotation equalisation", rotated, [[center,eta*h],[-eta*h,center]])

    def square_end(label, poly):
        poly = end(poly)
        constant = poly.series(0,"eta")
        quadratic = poly.series(2,"eta")-poly.series(1,"eta")
        prove("square root endpoint even "+label, poly, constant+quadratic)
        return constant-quadratic.evaluate("eta",1)*a1*two

    norm_sq = signed_product(rotated).series(2,"root_x")
    abs_lambda = square_end("plane jet",1+(norm_sq-1)*two)
    abs_rho = square_end("real jet",-(square[2][2]*unit_root_jet(h*h,4)).series(2,"root_x"))
    prove("square root endpoint plane modulus", abs_lambda,
          1+(1+p1)*Fraction(1,4)*h*h-3*a1*Fraction(1,8)*h*h)
    prove("square root endpoint real modulus", abs_rho,
          1+(1+2*p1-a1)*Fraction(1,4)*h*h)
    square_gap = abs_lambda-abs_rho
    prove("square root endpoint gap", square_gap, -(2*p1+a1)*Fraction(1,8)*h*h)

    entries = [list(map(var,names)) for names in ("abc","def","ghi")]
    u,v = var("u"), var("v")
    P = [[1,0,0],[u,1,0],[v,0,1]]
    U = dot_rows(entries,P)
    L,D,E = (row[0] for row in U)
    left = [[L,0,0],[-D,L,0],[-E,0,L]]
    T = dot_rows(left,U)
    prove("line below first entry", T[1][0])
    prove("line below second entry", T[2][0])
    prove("orientation determinant", signed_product([row[1:] for row in T[1:]]),
          L*signed_product(entries))
    l,d,b,change,fast_error,slow_error = map(var, ("l","d","b","change","fast_error","slow_error"))
    quarter = d*Fraction(1,4)
    prove("cone contraction slack", (l-quarter)*(l-2*quarter)-l*(l-3*quarter), 2*quarter*quarter)
    prove("outside growth slack", l-quarter-(l-3*quarter), 2*quarter)
    prove("ratio growth slack", l-(l-d)*(1+2*quarter*Form(l)**-1),
          2*quarter*(l+d)*Form(l)**-1)
    basis = [[k,-b],[0,k]]
    inv_next = [[k,b+change],[0,k]]
    shift = dot_rows(dot_rows(inv_next,[[1+slow_error,b],[0,1-k+fast_error]]),basis)[0][1]
    correction = change*(1-k+fast_error)+b*(fast_error-slow_error)
    cancelled = k*b-(k-1)*b-b
    prove("forcing cancellation", cancelled)
    prove("forcing residual", shift, k*correction)
    prove("strict order type", tuple(map(int_field,(0,-1,False,True,"0"))),
          (True,True,False,False,False))
    perturbation = Fraction(1,54)-Fraction(1,27)+var("tail")*x
    first_nonzero = next(i for i in range(2) if perturbation.series(i) != 0)
    order = -first_nonzero
    prove("order zero witness", order)
    data = examples(prove, block)
    return dict(checks=sorted(labels), order=order, witnesses=data)


def examples(prove, block):
    N = 23
    p = Fraction(-1,3)

    def time_series(f, q, P=lambda _: p):
        column = [[u] for u in f]
        result = [column[0][0]]
        for n in range(N-1):
            column = dot_rows([[0,1,0],[0,0,1],[q(n),P(n),1]],column)
            result.append(column[0][0])
        return result

    r = Fraction(1,6)
    q = (r-Fraction(1,3))**3+Fraction(1,27)
    positive = time_series((1,r,r*r),lambda _:q)
    prove("positive ray orbit", positive, [Fraction(r)**i for i in range(N)])
    plane = time_series((2,1-r,(1-r)**2-Fraction(2*q, r)),lambda _:q)
    prove("non-ray finite signs", min(plane)<0<max(plane), True)
    r = Fraction(-1,3)
    q = (r-Fraction(1,3))**3+Fraction(1,27)
    negative = time_series((1,r,r*r),lambda _:q)
    prove("negative line orbit", negative, [Fraction(r)**i for i in range(N)])
    boundary = {}
    for sign in (1,-1):
        d = Fraction(sign,6)
        def qn(i):
            a,b,c = i+1,i+2,i+3
            return Fraction(d*(d*d-c*d-p*b*c), a*b*c)
        terms = time_series((1,d,Fraction(d*d, 2)),qn)
        factorial = 1
        exact = []
        for i in range(N):
            exact.append(Fraction(Fraction(d)**i, factorial))
            factorial *= i+1
        prove(f"zero limit orbit {sign}", terms, exact)
        prove(f"zero limit sign {sign}", min(sign*qn(i) for i in range(N-3))>0, True)
        boundary[str(sign)] = [str(v) for v in terms]

    x = Form.variable("x")
    P = -Fraction(1,3)-Fraction(1,9)*x*x*(1-x)**2
    Q = Fraction(1,27)*(1+x*x*(1-x)**2+x**3*(1-x)**3)
    p2,p3,q3 = P.coefficient("x",2),P.coefficient("x",3),Q.coefficient("x",3)
    s,C = 9*p2+1,9*(p2+p3+3*q3)
    prove("triple boundary", [s,C],[0,0])
    triple_boundary = [str(v) for v in (p2,p3,q3,s,C)]
    # Same resultant, evaluated by the determinant permutation formula.
    upper = -signed_product([[-2,12,0],[0,4,12],[3,0,4]])
    prove("upper boundary counterexample", (upper<0 and 4>=0), True)
    a = Fraction(2,3)
    k = 3-Fraction(1,a)
    P, P_next = x*(1-x), x*(1-2*x)
    Q, Q_next = -Fraction(4,27)-P, -Fraction(4,27)-P_next
    r0 = a*a*(1-2*a)
    beta, beta_next = P*Fraction(a)**-2, P_next*Fraction(a)**-2
    alpha, alpha_next = (P*a+Q-r0)*Fraction(a)**-3, (P_next*a+Q_next-r0)*Fraction(a)**-3
    matrix,_ = block(beta,alpha,beta_next,alpha_next,k,Fraction(1,k))
    beta1, alpha1 = beta.coefficient("x",1), alpha.coefficient("x",1)
    prove("coupling witness parameters", (k,beta1,alpha1),
          (Fraction(3,2),Fraction(9,4),-Fraction(9,8)))
    neg_mu = Fraction(beta1*k-alpha1, k**4)
    lower = Fraction(beta1*k-2*alpha1, k)
    prove("coupling witness upper coefficient", matrix[0][2].series(1), neg_mu*x)
    prove("coupling witness lower coefficient", matrix[2][1].series(1), lower*x)
    prove("coupling witness values", (neg_mu,lower), (Fraction(8,9),Fraction(15,4)))
    h = Form.variable("fourth_power")
    eta = Form.variable("witness_eta")
    curr = [[1,0,0],[0,eta*h*h,0],[0,0,h]]
    future = [[1,0,0],[0,unit_root_jet(h**4,2)*Form(eta)**-1*Form(h)**-2,0],
              [0,0,unit_root_jet(h**4,4)*Form(h)**-1]]
    refined = [[Form(entry).evaluate("x",h**4) for entry in row] for row in matrix]
    scaled = dot_rows(dot_rows(future,refined),curr)
    left = min(scaled[i][2].order("fourth_power") for i in range(2))
    right = min(scaled[2][i].order("fourth_power") for i in range(2))
    order = Fraction(left+right,4)
    prove("coupling witness order", (left,right,order), (5,5,Fraction(5,2)))
    misindex = time_series((10,0,0), lambda _: -4, lambda _: 1)[6]
    prove("comparison indexing", misindex>0, True)
    R = Fraction
    regimes = {}
    for name, shift, P, Q, s, expected, eventual in (
        ("triple-1", 1, (p,1,0,0), (R(1,27),-R(1,2),0,0), 0, -1, 1),
        ("triple-2", 1, (p,0,0,0), (R(1,27),0,-R(1,54),0), 0, -2, 1),
        ("triple-3", 2, (p,0,0,0), (R(1,27),0,0,-R(1,27)), 0, -3, 1),
        ("double-1", 1, (0,1,0,0), (-R(4,27),-1,0,0), 1, -1, -1),
        ("double-2", 1, (1,-3,0,0), (-1,3,-1,0), 2, -2, -1),
        ("double-1-endpoint", 1, (1,-3,0,0), (-1,R(5,2),0,0), 2, -1, -1),
    ):
        def expand(coefs):
            c0,c1,c2,c3 = coefs
            return c0,c1,c2-shift*c1,c3-2*shift*c2+shift**2*c1

        p0,p1,p2,p3 = expand(P)
        q0,q1,q2,q3 = expand(Q)
        valid_lower = (p0,p1,p2) >= (p,0,-R(1,9))
        valid_upper = (p0,p1) < (1,-2)
        prove("witness P range "+name, valid_lower and valid_upper, True)
        prove("witness critical root "+name, s*s, 1+3*p0)
        a = R(1+s,3)
        if s:
            b = a*p2+(p1+a+p0)**2*R(1,4*s)
            differences = (q0-a*a*(1-2*a),q1+a*p1,q2+b)
            depth = 3
        else:
            differences = (q0-R(1,27),q1+p1*R(1,3),q2+p2*R(1,3),q3)
            depth = 2 if p1>0 else 4
        degree, leading = next((i,c0) for i,c0 in enumerate(differences) if c0)
        if degree==3:
            C = 9*(p2+p3)+27*leading
            # The negative branch of the cubic discriminant gives strict failure.
            failure = C<0 and 4*(1+9*p2)**3-27*C*C<0
        else:
            failure = leading<0
        prove("strict failure witness "+name, (-degree,degree<depth and failure), (expected,True))

        def at(coefs,n):
            y = R(1,n+shift)
            c0,c1,c2,c3 = coefs
            return c0+y*(c1+y*(c2+y*c3))

        prove("eventual Q sign "+name, 28*eventual*q0>sum(map(abs,Q[1:])), True)
        prove("nonzero witness "+name, all(at(Q,n)!=0 for n in range(27)), True)
        init = (1,R(1,3),R(1,9)) if name=="triple-1" else (1,2,1)
        terms = time_series(init,lambda n:at(Q,n),lambda n:at(P,n))
        prove("finite witness signs "+name, min(terms)<0<min(terms[:3]), True)
        first_negative = next(i for i,term in enumerate(terms) if term<0)
        regimes[name] = dict(failure_exponent=-degree, eventual_Q_sign=eventual,
                             first_negative=first_negative, terms=list(map(str,terms)))
    unbounded = time_series((1,1,1), lambda n:-1-n)
    prove("unbounded finite signs", min(unbounded)<0<max(unbounded), True)
    return dict(positive=[str(v) for v in positive], plane=[str(v) for v in plane],
                negative=[str(v) for v in negative], zero_limit=boundary,
                triple_boundary=triple_boundary, upper_disc=upper,
                coupling=[str(v) for v in (neg_mu,lower,order)], unbounded=[str(v) for v in unbounded],
                regimes=regimes, comparison_index_counterexample=misindex)


def verify():
    cert = Path(__file__).absolute().with_name("CERTIFICATE.json")
    if cert.is_symlink() or not cert.is_file():
        raise Mismatch("certificate file type")
    raw = cert.read_bytes()
    try:
        given = json.loads(raw, parse_float=Fraction, parse_constant=Fraction)
    except (UnicodeError, ValueError) as exc:
        raise Mismatch("certificate JSON") from exc
    if type(given) is not dict or not int_field(given.get("order")):
        raise Mismatch("certificate order type")
    result = derive()
    canonical = json.dumps(result, indent=2, sort_keys=True).encode() + b"\n"
    if canonical != raw:
        raise Mismatch("certificate content")
    print("oracle PASS ({} exact checks)".format(len(result["checks"])))


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit("usage: independent_oracle.py [--check]")
    try:
        verify()
    except Mismatch as error:
        print("REJECT " + str(error))
        sys.exit(3)
