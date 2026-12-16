"""Standalone rational and symbolic checks. No local modules, datasets or certificates read."""
import ast
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import comb, gcd
from pathlib import Path

import sympy as s

R = s.Rational
I = s.I


def need(condition, name):
    if not condition:
        raise ValueError(name)


def zero(expr, name):
    z = s.sympify(expr)
    need(not z.has(s.Float) and s.cancel(z) == 0, name)


def inertia(matrix):
    """Exact symmetric congruence including hyperbolic and null pivots."""
    a = s.Matrix(matrix)
    need(a == a.T and all(v.is_Rational for v in a), "symmetric over Q")
    pos = neg = 0
    while a.rows:
        i = next((i for i, v in enumerate(a.diagonal()) if v), None)
        if i is None:
            if a.is_zero_matrix:
                break
            i, j = next((i, j) for i, j in combinations(range(a.rows), 2) if a[i, j])
            a[i, :] += a[j, :]
            a[:, i] += a[:, j]
        a.row_swap(0, i)
        a.col_swap(0, i)
        u = a[0, 0]
        pos += int(bool(u > 0))
        neg += int(bool(u < 0))
        a = a[1:, 1:] - a[1:, :1]*a[:1, 1:]/u
    return [pos, neg, a.rows]


def circle():
    a, b, m, n, c, e, h = s.symbols("Z Zbar m mbar c3 c3bar h")
    C = s.Matrix([[1, m], [n, 1]])
    v = s.Matrix([[m, a]])
    T = s.Matrix([[1, m, a, c], [n, 1, m, a], [b, n, 1, m], [e, b, n, 1]])
    delta = (1-m*n)**2 - (a-m**2)*(b-n**2)
    zero(T[:3, :3].det()-delta, "general T2")
    red = T.extract([0, 3], [0, 3])-T[[0, 3], 1:3]*C.inv()*T[1:3, [0, 3]]
    for j in (0, 1):
        zero(red[j, j]-delta/(1-m*n), "two equal residuals")
    zero(red[0, 1]-c+(v*C.inv()*s.Matrix([a, m]))[0], "complex center")
    zero(T.det().subs({m: 0, n: 0}) - (1-a*b)**2+c*e, "T3 disk")
    zero(s.det(s.Matrix([[h, a], [b, h]]))-(h*h-a*b), "Hessian minor")
    root, w = s.symbols("positive_root w")
    # Here root is the positive constant of the degree-two spectral factor.
    factor = (root+b*w**2/(2*root))*(root+a/(2*root*w**2))
    zero(factor-root**2-a*b/(4*root**2)-(b*w**2+a/w**2)/2, "directional factor")
    need(1-R(3, 4)**2 > 0 > 1-4*R(3, 4)**2, "T2 PD with negative curvature determinant")
    need(T[:3, :3].subs({m: 0, n: 0, a: 1, b: 1}).rank() == 2, "antipodes rank")
    need(T[:3, :3].subs({m: 0, n: 0, a: 0, b: 0}).rank() == 3, "interior rank")

    # An isometry on span(1,z) extended to a unitary on polynomials through degree two.
    G = T[:3, :3].subs({m: 0, n: 0})
    z, phase = s.symbols("z phase")
    U = s.Matrix([[0, 0, phase], [1, 0, a], [0, 1, -phase*b]])
    Ustar = U.T.xreplace({phase: 1/phase, a: b, b: a})
    for val in Ustar*G*U-G:
        zero(val, "isometry")
    zero(U.charpoly(z).as_expr()-z*(z*z-a)+phase*(1-b*z*z), "phase polynomial")
    for j, target in enumerate([1, 0, a, phase*(1-a*b), a*a-phase**2*b*(1-a*b)]):
        zero((G*U**j)[0, 0]-target, "phase moment")
    # Force counterexample. At inverse square, q_i=mu_i |z_i|^4.
    dirs = [1, I, (-3-4*I)/5]
    lengths = [3, 4, 5]
    moment = lambda j, k: s.expand(sum(u**j*R(L)**k for u, L in zip(dirs, lengths))/3)
    zero(moment(1, 1), "force")
    zero(moment(1, 0)-(2+I)/15, "nonzero bare c1")
    need(moment(2, 0) != moment(2, 1)/4, "changing weights changes c2")
    # A pair of phase choices on a prescribed real slice, H null along x.
    for f in (1, I):
        M = U.subs({phase: f, a: -R(1, 2), b: -R(1, 2)})
        k = (G.subs({a: -R(1, 2), b: -R(1, 2)})*M**3)[0, 0]
        zero(k-3*f/4, "two phases")
    return dict(nonzero_c1=str(moment(1, 0)), Z=str(moment(2, 0)),
                force_reweighted_Z=str(moment(2, 1)/4), minimum_atoms=[2, 3],
                T3_det="(1-|Z|^2)^2-|c3|^2 on c1=0",
                example_phases_c3=["3/4", "3i/4"])


def jet_polynomials():
    # Differentiate the differential equation of the unit-distance generating function.
    S, x, z = s.symbols("s x z")
    jets = [s.Integer(1), (S-2)*x]
    for k in range(1, 6):
        jets.append(s.expand((2*k+S-2)*x*jets[-1]-k*(k+S-3)*jets[-2]))
    out = {}
    for k in range(2, 7):
        f = s.cancel(jets[k]/s.prod(S-2+2*i for i in range((k+1)//2)))
        out[k] = s.Poly(f, x)
        t = s.Symbol("t")
        direct = s.diff((1-2*x*t+t*t)**(-1), t, k).subs(t, 0)
        zero(jets[k].subs(S, 4)-direct, "inverse-square derivative")
    zero(4*out[3].as_expr()-3*(S-2)*x-(S+2)*s.chebyshevt(3, x), "cubic harmonics")
    coeff = [(S+2)*(S+4), 4*(S+2)*(S-2), 3*S*(S-2)]
    zero(8*out[4].as_expr()-sum(v*s.chebyshevt(4-2*j, x)
                                for j, v in enumerate(coeff)), "quartic harmonics")
    # Eliminate a stiff coordinate to order six in a generic Taylor polynomial.
    A, B, C, D, E, H, J = s.symbols("A B C D E H J")
    u = -B/(2*A)
    v = -(C*u+D/6)/A
    stiff = u*z**2+v*z**3
    F0 = A*x*x/2 + B*x*z**2/2 + C*x*x*z/2 + D*x*z**3/6
    F0 += E*x**3/6 + H*x*x*z*z/4 + J*x*z**4/24
    stat = s.Poly(F0.diff(x).subs(x, stiff), z)
    need(all(s.cancel(stat.nth(k)) == 0 for k in range(4)), "implicit jet")
    soft = s.Poly(F0.subs(x, stiff), z)
    zero(24*soft.nth(4)+3*B**2/A, "quartic correction")
    zero(120*soft.nth(5)-60*C*u**2-20*D*u, "quintic correction")
    zero(720*soft.nth(6)+360*A*v**2-120*E*u**3-180*H*u**2-30*J*u, "sextic correction")
    return S, x, out


def sixth():
    S, x, jet = jet_polynomials()
    # Reflection in each axis. T=x^2 in [0,1].
    z = s.Symbol("z")
    f = {k: sum(v*z**(j//2) for (j,), v in jet[k].terms()) for k in (2, 4, 6)}
    q = 3/(S*(S+2))
    zero(f[4].coeff(z, 2)*q+f[4].coeff(z)/S+f[4].subs(z, 0), "critical second moment")
    records = []
    for name, a, b, target in (
            ("lower", s.Integer(0), 3/(S+2), -6*(S-1)*(S+6)*(S+8)/(S*(S+2)**2)),
            ("upper", 1/(S+2), s.Integer(1), 2*(S-1)*(S+1)*(S+6)*(S+8)/(S*(S+2)**2))):
        w = s.factor((1/S-a)/(b-a))
        def mean(poly):
            return s.factor((1-w)*poly.subs(z, a)+w*poly.subs(z, b))
        zero(mean(z**2)-q, "fourth constraint")
        for k in [2, 4]:
            zero(mean(f[k]), "vanishing jet")
        zero(mean(f[6])-target, "sixth sign")
        records.append(dict(branch=name, support=[str(a), str(b)], weight_right=str(w),
                            reduced_D6_normalized=str(target)))
    # Two independent even controls with total mass fixed, two odd controls.
    # A fixed four-angle orbit has just one even variation. Allow its abscissa to move.
    a, w = s.symbols("a w")
    evens = s.Matrix([w+(1-w)*a, w+(1-w)*a**2])
    zero(evens.jacobian((w, a)).det()+(1-w)*(1-a)**2, "even controls")
    zero(s.det(s.Matrix([[1, x], [1, x**3]]))-x*(x*x-1), "odd controls")
    # Alternative fixed eight sites: KMS M=2 lift + axes.
    def mix(poly, g):
        return (1-g)*poly.subs(z, 1/S)+g*(poly.subs(z, 1)/S+(1-1/S)*poly.subs(z, 0))
    zero(mix(f[4], 0)+2*(S-1)*(S+4)/S**2, "KMS lower quartic")
    zero(mix(f[4], 2/(S+2)), "mixture critical")
    zero(mix(f[6], 2/(S+2))-2*(S-2)*(S-1)*(S+6)*(S+8)/(S**2*(S+2)), "positive sixth")
    zero(s.det(s.Matrix([[1, 1/S], [1, 1/S**2]]))-(1-S)/S**2, "fixed angles even controls")
    # Four or more angular moments cannot detect a radial change.
    # Upper extremizer, alpha=69/25, diagonal x=5/13.
    a = R(5, 13)
    val = 1/a**2-2
    w = 2/(val*(val+1))
    cases = []
    for shift, scale in [(0, 1), (0, 2), (R(1, 2), 1)]:
        tilt = -w*shift/((1-w)*a)
        atoms = []
        for sign in [-1, 1]:
            atoms.append((sign, w/2, scale+sign*shift))
            for side in [-1, 1]:
                atoms.append((sign*a+side*I*R(12, 13), (1-w)/4, 1+sign*tilt))
        need(all(m > 0 and r > 0 for _, m, r in atoms), "positive data")
        zero(sum(u*m*r for u, m, r in atoms), "six-site balance")
        moments = [s.expand(sum(m*u**k for u, m, _ in atoms)) for k in range(7)]
        if cases:
            need(cases[0]["moments"] == list(map(str, moments)), "identical angular data")
        values = [s.cancel(sum(m*jet[k].as_expr().subs({S: val, x: s.re(u)})/r**(k-2)
                               for u, m, r in atoms)) for k in range(2, 7)]
        need(values[0] == 0 and moments[1] == 0, "same null")
        cases.append(dict(moments=list(map(str, moments)), D2_to_6=list(map(str, values)),
                          horizontal_shift=str(shift), horizontal_scale=scale, tilt=str(tilt)))
    need(cases[0]["D2_to_6"][:4] == ["0"]*4 and R(cases[0]["D2_to_6"][4]) > 0,
         "A5 example")
    need(cases[1]["D2_to_6"][1] == "0" and R(cases[1]["D2_to_6"][2]) < 0, "A3 example")
    need(cases[2]["D2_to_6"][1] != "0", "A2 example")
    # KMS 2 target at h=7/25, epsilon^2=1/rho.
    h = s.Symbol("h")
    tau = h/(1-2*h**2)
    zero(tau*(z**2+2*h*z+1)*(z**2-z/h+1) - (tau*z**4-z**3-z+tau), "M2 factor")
    zero(8*q-8/S+1-(S-2)*(S-4)/(S*(S+2)), "quartic wall Fourier coefficient")
    zero(mix(f[4], 1)-(S-1)*(S+4)/S, "upper quartic")
    # The unfolded limiting derivative has five simple critical points.
    limit = z*(z*z-1)*(z*z-4)
    need([s.sign(limit.diff(z).subs(z, j)) for j in range(-2, 3)] == [1, -1, 1, -1, 1],
         "three stable roots")
    h = R(7, 25)
    rho = 1/h-2*h
    W = 2*rho/h
    H = s.Matrix(3, 3, lambda j, k: W if j == k else -2*rho**abs(j-k))
    need(H*s.Matrix([1, 2*h, 1]) == s.zeros(3, 1) and inertia(H) == [2, 0, 1], "KMS optimum")
    for j in (1, 2):
        zero(W*s.re(((3+4*I)/5)**(2*j))+2*rho**j, "lifted KMS moments")
    zero(2*(s.chebyshevu(2, 1/(2*h))-1)-W, "Chebyshev")
    return dict(jets={k: str(v.as_expr()) for k, v in jet.items()}, extremizers=records,
                matched_radii=cases, KMS_M2=dict(h=str(h), rho=str(rho), W=str(W)),
                critical_axis_mass="2/(s+2)")


def companion(poly):
    a = poly.monic().all_coeffs()[1:]
    k = len(a)
    mat = s.zeros(k)
    for j in range(k-1):
        mat[j+1, j] = 1
    mat[:, -1] = -s.Matrix(a[::-1])
    need(mat.charpoly().all_coeffs() == [1]+a, "monic realization")
    return mat


def real_count(poly, left, right):
    """Distinct open-interval roots of a nonzero polynomial, via two trace forms."""
    f = poly.sqf_part()
    for u in (left, right):
        if f.eval(u) == 0:
            f = f.exquo(s.Poly(f.gen-u, f.gen, domain=s.QQ))
    if f.degree() == 0:
        return 0, []
    C = companion(f)
    k = C.rows
    P = s.eye(k)
    moments = []
    for _ in range(2*k+1):
        moments.append(P.trace())
        P = P*C
    H = s.Matrix(k, k, lambda i, j: moments[i+j])
    L = H*(C-left*s.eye(k))*(right*s.eye(k)-C)
    signs = [inertia(B) for B in [H, L]]
    need(all(t[2] == 0 for t in signs), "endpoint-free nonsingular forms")
    q, rem = divmod(sum(p-n for p, n, _ in signs), 2)
    need(rem == 0 and q == f.count_roots(left, right), "independent Sturm comparison")
    return q, signs


def schur(poly):
    co = poly.all_coeffs()
    n = poly.degree()
    a = s.Matrix(n, n, lambda i, j: co[i-j] if i >= j else 0)
    b = s.Matrix(n, n, lambda i, j: co[n-i+j] if i >= j else 0)
    return inertia(a*a.T-b*b.T)


def rays():
    x, z, c = s.symbols("x z c")
    out = []
    for D, m, a, b, expected in [(4, 2, 7, 4, 0), (4, 2, 3, 2, 0), (4, 2, 2, 1, 1), (6, 2, 5, 2, 2),
                                 (4, 1, 3, 2, 1), (4, 3, 2, 1, 0), (7, 2, 3, 1, 2)]:
        l = D+1-m
        A = D-2*l*x+m*l*x*x
        B = D+2*m*x+m*l*x*x
        raw = B**a*(1-m*x)**b-A**a*(1+l*x)**b
        f = s.Poly(raw, x, domain=s.QQ)
        n, signatures = real_count(f, 0, R(1, m))
        mult, _ = real_count(f.gcd(f.diff()), 0, R(1, m))
        need(n == expected and not mult, "ray counts")
        g = f.sqf_part()
        for t in (0, R(1, m)):
            if g.eval(t) == 0:
                g = g.exquo(s.Poly(x-t, x, domain=s.QQ))
        disc = f.discriminant()
        disk = schur(s.Poly(g.as_expr().subs(x, (1-z)/(2*m)), z))
        out.append(dict(D=D, m=m, exponent_d=str(F(a, b)), open_count=n,
                        inertia=signatures, raw_disc=str(disc), interior_repeats=mult,
                        affine_Schur=disk))
        if (D, m, a, b) == (4, 2, 2, 1):
            cubic = 9*x**3-6*x**2+13*x-3
            zero(raw+20*x*x*cubic, "central double")
            need(disc == 0 and s.discriminant(cubic, x) == -57375, "false fold")
            C = companion(g)
            need(g.eval(R(31, 125))*g.eval(R(249, 1000)) < 0, "isolating bracket")
            # Same characteristic polynomial under diagonal similarity.
            T = s.diag(10, 1, 1)
            U = T.inv()*C*T
            need(U.charpoly() == C.charpoly() and inertia(9*s.eye(3)-C.T*C)[0] == 3
                 and inertia(9*s.eye(3)-U.T*U)[1] > 0, "norm changes")
            out[-1]["companion"] = [[str(v) for v in row] for row in C.tolist()]
            # Vary relative high-group charge c. Interior stationary point of c(x).
            F1 = B**a*(1-m*x)
            F2 = A**a*(1+l*x)
            family = c*F1-F2
            resultant = s.factor(s.discriminant(family, x))
            der = s.Poly(s.expand(F2.diff(x)*F1-F1.diff(x)*F2), x)
            need(real_count(der, 0, R(1, m))[0] == 1 and
                 real_count(der.gcd(der.diff()), 0, R(1, m))[0] == 0, "charge fold")
            minimal = 64*c**3+272*c**2-223*c-96
            zero(resultant-7464960000000000*c**2*(c-1)*minimal, "charge discriminant")
            need(real_count(s.Poly(resultant, c), 0, 1)[0] == 1, "unique interior weight")
            out[-1]["charge_discriminant"] = str(resultant)
    need(any(h["affine_Schur"][2] == 0 and h["affine_Schur"][0] > h["open_count"]
             for h in out), "nonreal disk intrusion")
    need(real_count(s.Poly(x**2*(x-1)**2*(2*x-1)**2, x), 0, 1)[0] == 1, "double control")
    # Joukowski lift and reciprocal-pair singularity.
    P = 9*x**3-6*x**2+13*x-3
    W = s.Poly(s.cancel(z**3*P.subs(x, (2-z-1/z)/8)), z)
    need(W.all_coeffs() == W.all_coeffs()[::-1],
         "self reciprocal")
    need(schur(W) == [0, 0, 6] and W.sqf_part().degree() == 6, "vanishing Schur form")
    return out


def fold_sieve(maxD):
    y, m, l, d = s.symbols("y m l d")
    A = m*(m-1)*y**2+2*l*(m-1)*y+l*(l+1)
    B = m*(m+1)*y**2+2*m*(l-1)*y+l*(l-1)
    x = (y-1)/(m*y+l)
    zero(A-(l+m*y)**2*(l+m-1-2*l*x+m*l*x*x)/(l+m), "A odds")
    zero(B-A-2*(m*y+l)*(y-1), "B odds")
    P = d*y*(A*B.diff(y)-B*A.diff(y))-A*B
    zero(P.subs(y, -l/m)-(2*d-1)*(l*(l+m)/m)**2, "negative midpoint")
    zero(P.subs(y, 0)+l*l*(l*l-1), "norm divisor")
    u = s.Symbol("u")
    n = m+l
    coeffs = s.Poly(P.subs(y, 1+n*u)/n**2, u)
    comparisons = [(n-1)*(2*m+n)*(2*d-2*n*(2*m-1)/(2*m+n)),
                   2*m*n*((m+2*n-3)*d-(3*m*n-m-2*n)),
                   2*m*n**2*(m-1)*(d-2*m-1)]
    for j, target in enumerate(comparisons, 1):
        zero(coeffs.nth(j)-target, "shifted derivative")
    t = 2
    while 2**t <= t*maxD**4:
        t += 1
    ledger = []
    total = pairs = 0
    for L in range(3, maxD):
        support = L**2*(L**2-1)
        candidates = []
        for b in range(1, t):
            limit = max(s.factorint(b*support).values())
            candidates.extend((a, b) for a in range(b+1, min(t, limit+1)) if gcd(a, b) == 1)
        for M in range(2, min(L, maxD+2-L)):
            N = L+M
            pairs += 1
            G = s.Poly.from_list([M*(M-1), 2*L*(M-1), L*(L+1)], y, domain=s.ZZ)
            H = s.Poly.from_list([M*(M+1), 2*M*(L-1), L*(L-1)], y, domain=s.ZZ)
            V = s.Poly(y, y, domain=s.ZZ)
            for a, b in candidates:
                if 2*a >= (N-1)*b:
                    continue
                total += 1
                if (a*(2*M+N) <= b*N*(2*M-1) and
                    a*(M+2*N-3) <= b*(3*M*N-M-2*N) and a <= b*(2*M+1)):
                    continue
                P0 = a*V*(H.diff()*G-G.diff()*H)-b*G*H
                Q0 = H**a-V**b*G**a
                need(P0.gcd(Q0).degree() == 0, "possible rational fold")
                ledger.append([N-1, M, a, b])
    need(pairs == sum(D//2-1 for D in range(4, maxD+1)) and len(ledger) > 0, "sieve scope")
    return dict(D_range=[4, maxD], eligible_pairs=pairs, a_excluded_from=t,
                valuation_survivors=total, coprime_gcd_checks=len(ledger),
                gcd_inputs_digest=sha256(json.dumps(ledger).encode("ascii")).hexdigest(),
                rational_folds=0)



def all_dimensions():
    """Polynomial identities and the complete finite denominator elimination."""
    m, L, y = s.symbols("m L y")
    n = m+L
    A = (m*y+L)**2-m*y*y+L*(1-2*y)
    B = A+2*(m*y+L)*(y-1)
    H = y*(A*B.diff(y)-B*A.diff(y))
    zero(s.discriminant(A, y)+4*L*(m-1)*n, "first positive quadratic")
    zero(s.discriminant(B, y)+4*m*(L-1)*n, "second positive quadratic")
    zero(3*m*n-m-2*n-(m-R(1, 2))*(m+2*n-3)-(m-1)*(2*L+3)/2,
         "middle coefficient lower bound")
    zero(s.Poly(H, y).nth(4), "leading derivative cancellation")
    zero(s.Poly(A*B, y).nth(4)-m**2*(m**2-1), "leading denominator")
    zero(B*A.subs(y, -y)-A*B.subs(y, -y)
         -4*n*y*(L*(L-1)-m*(m-1)*y*y), "opposite argument")
    zero(s.discriminant(4*A-B, y)+4*n*(9*L*m-16*L-m), "upper ratio bound")
    zero((m+1)*A-(m-1)*B-2*n*((m-1)*y+L), "positive ratio bound")
    p = m*y/(m*y+L)
    G = 2*B/(B-A)
    zero(G-m-(n-1)/(y-1)-p, "integer branch")
    zero(y*G.diff(y)+(n-1)*y/(y-1)**2-p*(1-p), "elasticity")
    zero(y*G.diff(y)+2*H/(B-A)**2, "log derivative")
    need(2**18 > 2*18**4 and 19**4 < 2*18**4, "exponential bound")
    survivors = []
    for a in range(2, 18):
        for M in range(2, a+1):
            for b in range(1, a):
                if gcd(a, b) != 1 or 2*a <= (2*M-1)*b:
                    continue
                divisor = b*M*M*(M*M-1)
                k = 2
                while k**a <= divisor:
                    if divisor % k**a == 0:
                        survivors.append([M, a, b, k])
                    k += 1
    need(survivors == [[i, i, 1, 2] for i in [2, 3, 4]], "all denominators")
    cases = [(2, a, s.Integer(2)) for a in range(2, 6)]
    for M, a, b, k in survivors:
        for j in range(k+1, 3*k):
            if gcd(j, k) == 1 and j*(M-1) < k*(M+1):
                cases.append((M, a, R(j, k)))
    checks = []
    for M, a, v in cases:
        point = {m: M, y: v**a}
        first = (B-v*A).subs(point)
        second = (a*H-A*B).subs(point)
        val = s.resultant(first, second, L)
        need(val.is_Rational and val != 0, "denominator resultant")
        checks.append([M, a, str(v), str(val)])
    need(len(checks) == 8, "branch count")
    return dict(a_exclusion_from=18, nontrivial_denominators=survivors,
                resultant_rows_M_a_v_value=checks,
                scope="Identities and finite cases. See proof for conjugates and Gelfond-Schneider.")


def curvature():
    r, m, V, b, c = s.symbols("r m V B C")
    central = [1, 0, V, b, c]
    moment = [sum(comb(k, j)*m**(k-j)*central[j] for j in range(k+1)) for k in range(5)]
    # If M/M(0) has coefficients f_n, compare M' G with M G'/r.
    # No division by r in H, so this includes the geometric case.
    H = [s.prod(r-i for i in range(1, k))*moment[k]/s.factorial(k) for k in range(1, 5)]
    f = [s.Integer(1)]
    for k in range(1, 5):
        f.append(s.expand(sum((j-(k-j)*r)*H[j-1]*f[k-j] for j in range(1, k+1))/k))
    zero(2*f[2]-(r-1)*V, "second derivative")
    first = s.cancel(3*f[3]/f[2])
    second = s.cancel(12*f[4]/f[2]-first**2)
    slack = c-V**2-b**2/V
    zero(first+3*m+(2-r)*b/V, "log slope")
    zero(second-(1+r)*(m*m+(3-2*r)*V)-(2-r)*(3-r)*slack/V
         -(2-r)*(m+b/V)**2, "log curvature")
    sos = (1+r)*(3-2*r)*V+(2-r)*(3-r)*slack/V+(1+r)*(2-r)*b*b/(3*V**2)
    zero(second-first**2/3-sos, "inverse third")
    need(f[2].subs(r, 1) == 0 and second.subs({r: R(5, 4), m: 0, V: 1, b: 0, c: 1})
         == R(9, 8), "exception and scalar-bound failure")
    zero(sos.subs({r: R(3, 2), b: 0, c: V**2}), "endpoint wall")
    return str(sos)


def spectral_data(Y):
    K = Y.T*Y
    N = Y.cols
    S, P = K.trace(), K.det()
    need(S > 0 and P >= 0, "nonnegative Gram data")
    mean = S/N
    cent = K-mean*s.eye(N)
    V, B, C = [(cent**j).trace()/N for j in [2, 3, 4]]
    need(V > 0 and (C-V**2)*V >= B**2, "Hankel slack")
    # x(t) = 1 + t(lambda-1) at t=0.
    tested = {}
    for r in [0, R(1, 2), R(5, 4), R(3, 2)]:
        value = (1+r)*(3-2*r)*V+(2-r)*(3-r)*(C-V*V-B*B/V)/V+(1+r)*(2-r)*B*B/(3*V*V)
        need(value > 0 or (r == R(3, 2) and value == 0), "spectral SOS")
        tested[str(r)] = str(value)
    lo = S/N
    hi = S/(N-1)
    # A real-algebraic optimum enclosed by rational bisection.
    for _ in range(22):
        x = (lo+hi)/2
        if x**(N-1)*(S-(N-1)*x) > P:
            lo = x
        else:
            hi = x
    need(lo > S/N and inertia(hi*s.eye(N)-K)[1] > 0, "bound and non-sharp example")
    return dict(N=N, trace=str(S), product=str(P), L_bracket=[str(lo), str(hi)],
                variance=str(V), SOS_at_zero=tested)


def spectrum():
    sos = curvature()
    A = s.Matrix(3, 3, lambda i, j: 0 if i == j else 2*R(7, 3)**abs(i-j))
    need(inertia(14*s.eye(3)-A) == [2, 0, 1], "KMS cap")
    companion4 = s.Matrix([[0, 0, 0, -R(11, 25)], [R(1, 2), 0, 0, 0],
                           [0, R(1, 2), 0, -R(1, 5)], [0, 0, R(1, 2), 0]])
    need(inertia(s.eye(4)-companion4.T*companion4) == [4, 0, 0], "quartic cap")
    z = s.Symbol("z")
    g = 1+z**2/10+11*z**4/200
    zero(s.det(s.eye(4)-z*companion4)-g, "quartic block")
    need(s.Poly((1-z*z)*g**10-1, z).rem(s.Poly(z**6, z)).is_zero, "ten-block congruence")
    # Finite overlap example after deleting the zero row and column.
    J = s.zeros(6)
    for j in range(5):
        J[j+1, j] = 1
    N = 12
    H = s.zeros(N)
    for j in range(2, N):
        H[j-2, j] = 1
    Z = s.kronecker_product(H, J**2)
    E = s.eye(N*6)/2-Z/5-16*Z**2/25
    need(Z**3 == s.zeros(72) and inertia(s.eye(72)-E.T*E) == [72, 0, 0], "finite norm")
    # Direct scalar determinant of the 11 middle slots.
    Q = s.eye(11)
    for i in range(10):
        Q[i+1, i] = -z/2
        Q[i, i+1] = z/5
    for i in range(8):
        Q[i, i+3] = 16*z/25
    need(s.Poly((1-z*z)*Q.det(method="domain-ge")-1, z).rem(s.Poly(z**6, z)).is_zero,
         "overlap inverse series")
    for a, b, c in [(1, 10, 12), (2, 4, 15)]:
        need(a*b*c == 120 and a*a+b*b+c*c == 245, "matched singular data")
    # The identical power-sum constraints with the smaller root radius require W>35.
    raw = s.Matrix(3, 3, lambda i, j: 35 if i == j else -2*4**abs(i-j))
    need(inertia(raw)[1] == 1 and inertia(raw+s.eye(3)) == [3, 0, 0], "disk bracket")
    return dict(SOS=sos, KMS_A=spectral_data(A), quartic=spectral_data(companion4),
                compressed_E=spectral_data(E), D13="strict at B=1, d=6, half links",
                W_root_disk="35<W<36", matched_singular_values=[[1, 10, 12], [2, 4, 15]])


def fiber():
    x, p, q = s.symbols("x p q")
    D = x*x-p*x+q
    # Two one-sided cubic interpolants. Their weighted errors are nonnegative.
    for f, h in [(x**5, x+2*p), (1/x**2, (q+2*p*x)/(q**3*x**2))]:
        need(s.Poly(s.cancel(f-h*D**2), x).degree() <= 3, "cubic dual")
    A, B, C = s.symbols("A B C")
    sol = {p: (A*B-C)/(B*C-1), q: (A-C*C)/(B*C-1)}
    zero((C-p+q*B).subs(sol), "monic orthogonality")
    zero((A-p*C+q).subs(sol), "linear orthogonality")
    # Rebuild both anchored points from a vertical field linear in the pole mass.
    y = R(5, 12)
    points = s.Matrix([[-1, 0], [1, 0], [0, 1], [0, -1]])
    t = s.Symbol("weight")

    def positions(h):
        return points-s.ones(4, 1)*s.Matrix([[0, h]])

    def eff(h):
        X = positions(h)
        return s.Matrix([v/X.row(i).dot(X.row(i))**2 for i, v in enumerate((1, 1, t, t))])

    pole = s.solve((positions(y).T*eff(y))[1], t)[0]
    states = []
    for h in [y, -y]:
        mass = eff(h).subs(t, pole)
        mass /= sum(mass)
        X = positions(h)
        need(X.T*mass == s.zeros(2, 1) and min(mass) > 0, "equilibrium")
        radii = s.Matrix([v.dot(v) for v in [X.row(i) for i in range(4)]])
        states.append((mass, X, radii))
    delta = states[1][0]-states[0][0]
    step = points.T*delta
    loss, horizontal = 0, 0
    readouts = []
    for lam, X, L in states:
        J = lam.dot(L)
        S = X.T*s.diag(*(a/b for a, b in zip(lam, L)))*X
        need(inertia(4*S-s.eye(2)) == [2, 0, 0], "actual minimum")
        W = s.diag(*(a/b for a, b in zip(L, lam)))
        projected = W.inv()*X*S.inv()*step
        residual = delta-lam*delta.dot(L)/J-projected
        need(X.T*residual == s.zeros(2, 1) and residual.dot(L) == 0, "orthogonal projection")
        readouts.append(readout(lam, X, L, residual))
        loss += residual.dot(W*residual)/(2*J)
        horizontal += (2*step.dot(step)-step.dot(S.inv()*step)/2)/J
    lam, _, L = states[0]
    w = lam.multiply_elementwise(L)/lam.dot(L)
    # The reflected points have the same normalizer, hence sqrt(k_i)=R0/R1.
    xs = [u/v for u, v in zip(L, states[1][2])]
    need(all(lam[i]*xs[i]**2 == states[1][0][i] for i in range(4)), "ratio square")
    def moment(k):
        return sum(v*z**k for z, v in zip(xs, w))
    A, B, C = moment(2), moment(-1), moment(1)
    rho = C*(1+A)/(B+C)
    old = horizontal+2*(A*B-C)**2/(C*(1+A)*(B+C))
    fixed = horizontal-2*(A-rho)*(1+1/rho)-(A*A+B**2/C**2)/2
    need(loss == fixed+(moment(4)+moment(-3)/C)/2, "chord equality")
    p, q = (A*B-C)/(B*C-1), (A-C*C)/(B*C-1)
    def error(x):
        return (x*x-p*x+q)**2*(x+2*p+(q+2*p*x)/(C*q**3*x**2))
    gain = sum(v*error(u)/u for v, u in zip(w, xs))/2
    bound = loss-gain
    need(C == rho == 1 and A == B == R(219, 119), "square inputs")
    need(bound == horizontal+(A-1)**2*(A+3) and loss > bound > old, "strict improvement")
    need(old == R(2687100000, 847691621) and loss == R(45775893482730000, 1428495164352739),
         "square benchmark")
    return dict(pole=str(pole), moments=list(map(str, (A, B, C))), original=str(old),
                two_node_floor=str(bound), exact=str(loss), remainder=str(gain),
                horizontal=str(horizontal), readout=readouts)


def readout(lam, X, L, residual):
    """Complex numbers represented by two real columns in a weighted least-squares fit."""
    z = X[:, 0]+I*X[:, 1]
    e = s.Matrix([s.expand(u**2/r) for u, r in zip(z, L)])
    Z = (lam.T*e)[0]
    Y = e-s.ones(X.rows, 1)*Z
    weights = s.diag(*(a/b for a, b in zip(lam, L)))
    K = X.T*weights*X
    err = Y-X*K.inv()*X.T*weights*Y
    T = s.expand((lam.T*err)[0])
    zero(T, "weighted intercept")
    cap = s.expand((err.H*weights*err)[0])
    ans = s.expand((residual.T*Y)[0])
    cost = residual.dot(weights.inv()*residual)
    zero(cap*cost-s.expand(ans*s.conjugate(ans)), "one-dimensional equality")
    need(cap > 0 and cost > 0, "nonzero innovation")
    return dict(capacity=str(cap), amplitude=str(ans), deficit=str(cost))


def geometric():
    # Independent triangle slope test from a general centered sample.
    a, b, c, h, k, t = s.symbols("a b c h k t", real=True)
    z = s.Matrix([a+I*b, c+I*h, k+I*t])
    D = s.Matrix.hstack(s.ones(3, 1), z, z.conjugate())
    Y = s.Matrix.hstack(s.ones(3, 1), z.applyfunc(lambda v: v**2),
                         z.conjugate().applyfunc(lambda v: v**2))
    for j in range(3):
        Y[j, 0] = z[j]*s.conjugate(z[j])
    area = lambda u, v: s.im(s.expand(s.conjugate(u)*v))
    cross = [area(z[j-2], z[j-1]) for j in range(3)]
    zero(Y.det()-8*I*s.prod(cross), "oriented doubled directions")
    zero(D.det()+2*I*sum(cross), "area basis")
    # Verify weighted cancellation and differentiated modulus with formal conjugates.
    u, U, B, C, V, W, Z, G = s.symbols("u U b c bbar cbar Z Zbar")
    grad = G*(B-u)+Z*(2*W+G*(U+V))
    zero(grad.subs(u, Z*U+B+C*G)-(2*Z*W+G*Z*V-C*G**2), "triangle gradient")
    # Four oriented sites. Strong convexity on a small Euclidean ball
    # suffices, with neither root approximation nor a fixed point iteration.
    sites = [(1, 0), (0, 7), (-1, 0), (0, -9)]
    weights = [1, 10**14, 1, 10**19]
    centers = [(0, -339229261305754), (174859114896447, 1153675267284341),
               (-174859114896447, 1153675267284341)]
    eps = F(1, 10**10)
    need(all(max(abs(i-k), abs(j-l)) > 2*eps*10**15
             for (i, j), (k, l) in combinations(centers, 2)), "disjoint balls")
    margins = []
    for X, Y in centers:
        x, y = F(X, 10**15), F(Y, 10**15)
        Gx = Gy = A = B = C = lip = F(0)
        for j, ((u, v), q) in enumerate(zip(sites, weights)):
            r, t = sites[j-1]
            need((u-r)*(y-t)-(v-t)*(x-r) > eps*(abs(u-r)+abs(v-t)), "open hull")
            dx, dy = u-x, v-y
            L = dx**2+dy**2
            lower = L-2*eps*(abs(dx)+abs(dy))
            need(lower > 0, "pole outside ball")
            w = q/L**11
            Gx += w*dx
            Gy += w*dy
            A += w*(22*dx*dx/L-1)
            B += w*22*dx*dy/L
            C += w*(22*dy*dy/L-1)
            lip += 22*23*q*max(1, 1/lower)/lower**11
        need(A > 0 and A*C > B**2, "PD at center")
        bound = (A*C-B**2)/(A+C)-eps*lip
        need(bound > 0 and (abs(Gx)+abs(Gy)) < eps*bound, "strict outward derivative")
        margins.append(dict(center=[str(x), str(y)], curvature_floor=str(F((bound*10**10)//1, 10**10)),
                            outward_ratio_ceiling=str(F(-((-(abs(Gx)+abs(Gy))*10**9)//(eps*bound)), 10**9))))
    return dict(sites=sites, weights=weights, alpha=20, radius=str(eps), balls=margins)


def obstructions():
    z, g, h = s.symbols("z g gbar")
    tests = []
    for M in range(1, 17):
        n = 2*M+1
        P = sum(z**j for j in range(0, n, 2))-g*z**n
        Q = s.Poly(s.cancel(P.subs({z: 1/z, g: h})*z**n), z)
        S = s.Poly(P, z)+g*Q.as_expr()
        S = s.Poly(S, z)
        need(S.degree() == n-1 and S.LC() == 1 and S.nth(0) == 1-g*h, "odd Schur wall")
        if M > 1:
            need((M*M < 2*(M-1)**2) == (M >= 4), "coefficient boundary")
    for M in (3, 4):
        rho = 16
        def cost(mu):
            return sum((s.rf(R(1, mu), k)*rho**k/s.factorial(k))**2 for k in range(1, M+1))
        lo, hi = 0, 2*rho**M
        while hi-lo > 1:
            mid = (lo+hi)//2
            if cost(mid) <= 1:
                hi = mid
            else:
                lo = mid
        need(cost(lo) > 1 >= cost(hi), "discrete column threshold")
        n = 2*M*hi
        gap = s.Matrix(M+1, M+1, lambda i, j: n if i == j else -2*rho**abs(i-j))
        inv = inertia(gap)
        need(inv[1] == int(M >= 4) and inv[2] == 0, "column comparison")
        tests.append(dict(M=M, rho=rho, n=n, inertia=inv))
    # Dimension of infinitesimal edge deformations at uniform parameters.
    for D in range(2, 11):
        E = list(combinations(range(D+1), 2))
        incidence = s.Matrix([[int(k in pair) for k in range(D+1)] for pair in E])
        need(len(E)-incidence.rank() == (D-2)*(D+1)//2, "local metric codimension")
    for D in range(2, 129):
        j = D//2
        signed = sum(comb(D+1, m)*(-1)**(D+1-m) for m in range(2, j+1))
        need(signed+(-1)**(D+j)*comb(D, j) == (-1)**D*(-D), "flat degree")
    return dict(Schur_M=[1, 16], column_threshold=tests, incidence_D=[2, 10],
                degree_D=[2, 128], degree_first=[(-1)**(D+D//2)*comb(D, D//2) for D in range(2, 8)])


def main():
    source = Path(__file__).resolve()
    data = source.read_bytes()
    for node in ast.walk(ast.parse(data)):
        need(not isinstance(node, ast.Assert), "optimization-sensitive code")
        if isinstance(node, ast.Constant):
            need(type(node.value) not in (float, complex), "inexact literal")
    need(inertia([[0, 1, 0], [1, 0, 0], [0, 0, 0]]) == [1, 1, 1], "null and exchange pivots")
    cert = dict(schema="braid_riesz_x_tao.v1", source_sha256=sha256(data).hexdigest(),
                scope="Exact identities and finite tests. Analytic implications are proved in the report.",
                circle=circle(), geometry=geometric(), sixth_order=sixth(), spectral=spectrum(),
                fiber=fiber(), rays=rays(), fold_sieve=fold_sieve(128), universal_fold=all_dimensions(),
                obstructions=obstructions())
    raw = (json.dumps(cert, indent=2, sort_keys=True, allow_nan=False)+"\n").encode("ascii")
    source.with_name("BRAID_RIESZ_X_TAO_CERT.json").write_bytes(raw)
    print("PASS | exact algebra, three convex wells, norm and fiber controls, ray and fold tests")
    print("CERT_SHA256="+sha256(raw).hexdigest())


if __name__ == "__main__":
    main()
