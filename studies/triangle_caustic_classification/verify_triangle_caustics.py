"""Exact cusp chart, Jacobian sign and elimination checks. Python 3.10+."""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, gcd, prod
from pathlib import Path
import json
import sys


def check(condition, name):
    if not condition:
        raise ValueError(name)


class Poly:
    """Sparse Z[X,Y,T], with differentiation and exact division."""

    def __init__(self, terms):
        self.terms = {k: v for k, v in terms.items() if v}

    def __add__(self, other):
        out = self.terms.copy()
        for k, v in poly(other).terms.items():
            out[k] = out.get(k, 0) + v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        rhs = poly(other).terms
        out = {}
        for (a, b, c), u in self.terms.items():
            for (i, j, k), v in rhs.items():
                key = a+i, b+j, c+k
                out[key] = out.get(key, 0) + u*v
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(type(n) is int and n >= 0, "power")
        return prod([self]*n, start=poly(1))

    def diff(self, axis):
        out = {}
        for key, v in self.terms.items():
            k = list(key)
            v *= k[axis]
            k[axis] -= 1
            if v:
                out[tuple(k)] = v
        return Poly(out)

    def divide(self, denominator):
        """Lexicographic long division, requiring zero remainder."""
        rem, out = self.terms.copy(), {}
        lead = max(denominator.terms)
        while rem:
            top = max(rem)
            k = tuple(a-b for a, b in zip(top, lead))
            q, r = divmod(rem[top], denominator.terms[lead])
            check(min(k) >= 0 and not r, "inexact polynomial division")
            out[k] = q
            for (a, b, c), v in denominator.terms.items():
                pos = a+k[0], b+k[1], c+k[2]
                rem[pos] = rem.get(pos, 0) - q*v
                if not rem[pos]:
                    del rem[pos]
        return Poly(out)

    def value(self, x, y, t=0):
        return sum(v*x**i*y**j*t**k for (i, j, k), v in self.terms.items())

    def at_x(self, x, degree):
        out = [0]*(degree+1)
        for (i, j, k), v in self.terms.items():
            check(k == 0, "unexpected parameter")
            out[j] += v*x**i
        return out


def poly(v):
    if type(v) is int:
        return Poly({(0, 0, 0): v})
    check(isinstance(v, Poly), "integer coefficients")
    return v


X, Y, T = (Poly({k: 1}) for k in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
I = range(3)


def digest(obj):
    return sha256(json.dumps(obj, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def negative(f):
    check(f.terms and max(f.terms.values()) < 0, "Jacobian sign")


def chart():
    # h = H/u, variance D = a/B, weights w_i = N_i/W_i.
    B, a, u = 1+Y, X*Y, 4+3*Y
    H = [-u, Y*(X-1), X*u]
    N = [a*u*u+B*H[i-1]*H[i-2] for i in I]
    W = [B*(H[i]-H[i-1])*(H[i]-H[i-2]) for i in I]
    check(all(min((N[i]*W[i]).terms.values()) > 0 for i in I), "positive weights")
    for power, moment in enumerate([B, 0, a*u*u]):
        residual = sum(B*N[i]*W[i-1]*W[i-2]*H[i]**power for i in I) - moment*prod(W)
        check(not residual.terms, "moment interpolation")
    check(not (a*u**2*sum(H)+4*B*prod(H)).terms, "contact equation")

    # Clear the Gram matrix by a common scalar B u^2 prod(N).
    def gram(i, j):
        diag = W[i]*N[i-1]*N[i-2] if i == j else 0
        return (1-T)*B*H[i]*H[j]*prod(N) + T*a*u*u*(diag-prod(N))

    G = [[gram(i, j) for j in I] for i in I]
    common = X**4*Y**4*B*u**10*(X*Y+X+2*Y+3)*(2*X*Y+3*X+Y+1)
    check(min(common.terms.values()) > 0, "common factor")
    F = []
    for i in I:
        j, k = i-1, i-2
        raw = G[i][i]*(G[j][j]+G[k][k]-2*G[j][k])
        F.append(raw.divide(common))
    degrees = [tuple(map(max, zip(*f.terms))) for f in F]
    check(degrees == [(4, 6, 2), (6, 6, 2), (6, 6, 2)], "squared side degrees")
    dx = [f.diff(0) for f in F]
    dy = [f.diff(1) for f in F]
    jac = sum(F[i]*(dx[i-2]*dy[i-1]-dy[i-2]*dx[i-1]) for i in I)
    negative(jac)
    data = sorted((*k, c) for k, c in jac.terms.items())
    stats = dict(side_degrees=degrees, terms=len(data), degrees=list(map(max, zip(*jac.terms))),
                 least=min(jac.terms.values()), greatest=max(jac.terms.values()),
                 coefficients_sha256=digest(data))
    check(stats["terms"] == 919 and stats["degrees"] == [14, 16, 5], "Jacobian support")
    return F, jac, stats


def mixed_derivative():
    # The bracket in the transverse derivative, with X positive and 0 < Y = m < 1.
    a = 3-Y
    den = (a+X)*(a*X+1)
    gap = 2*den - (a+1)*(a*X+1+X*(a+X))
    check(not (gap-(a-1)*(X-1)**2).terms, "mixed derivative")


def incenter():
    # Side lengths, perimeter, and perimeter times the squared distances.
    sides = X, Y, T
    p = sum(sides)
    area4 = p*prod(p-2*a for a in sides)
    r = [sides[i-1]*sides[i-2]*(p-2*sides[i]) for i in I]
    check(not (sum(sides[i]*r[i] for i in I)-p*prod(sides)).terms, "incenter J")
    check(not (area4*prod(sides)**2-p*prod(r)).terms, "isotropic determinant")


def cubic_at_infinity():
    # P,Q,M are the two squared incident lengths and their dot product.
    # Clear Q^2 from (z-1)|A+rB|^2 - 3(z A-rB).(A+rB), r=zP/Q.
    P, Q2, M = X, Y, T
    for z in range(4):  # degree at most three
        dot = (z-1)*(P*Q2**2+2*z*P*M*Q2+z*z*P**2*Q2)
        dot -= 3*(z*(P*Q2**2+z*P*M*Q2)-z*P*(M*Q2+z*P*Q2))
        rhs = P*Q2*(P*z**3+(2*P-M)*z*z+(M-2*Q2)*z-Q2)
        check(not (dot-rhs).terms, "vertex cubic")


def equations(sides, alpha):
    """Sextic and the two wedges of dE with cleared log charge rows."""
    a, b, c = sides
    area4 = 2*(a*b+b*c+c*a)-a*a-b*b-c*c  # four times double-area squared
    check(min(sides) > 0 and area4 > 0 and alpha > 0, "triangle and exponent")
    l = X, Y, 1-X-Y
    J = a*Y*l[2]+b*X*l[2]+c*X*Y
    R = c*Y+b*l[2]-J, c*X+a*l[2]-J, b*X+a*Y-J
    m, n = (alpha+1).as_integer_ratio()
    E = m*m*area4*prod(l)*J - n*(2*m-n)*prod(R)
    check(E.terms.get((0, 6, 0)) == -n*(2*m-n)*a**3, "constant leading coefficient")

    def row(i, j):
        return (n*R[i]*R[2]*(l[i].diff(j)*l[2]-l[2].diff(j)*l[i])
                + m*l[i]*l[2]*(R[i].diff(j)*R[2]-R[2].diff(j)*R[i]))

    rows = [[row(i, j) for j in range(2)] for i in range(2)]
    det = rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0]
    check(not (det-l[2]*R[2]*E).terms, "log Jacobian")
    wedges = [p*E.diff(1)-q*E.diff(0) for p, q in rows]
    return E, wedges


def resultant(f, g):
    """Sylvester determinant by fraction-free elimination, degrees fixed."""
    m, n = len(f)-1, len(g)-1
    rows = [[0]*i + h[::-1] + [0]*(k-1-i) for h, k in [(f, n), (g, m)] for i in range(k)]
    size = m+n
    last, sign = 1, 1
    for i in range(size-1):
        if not rows[i][i]:
            j = next((j for j in range(i+1, size) if rows[j][i]), None)
            if j is None:
                return 0
            rows[i], rows[j] = rows[j], rows[i]
            sign *= -1
        pivot = rows[i]
        for row in rows[i+1:]:
            for k in range(i+1, size):
                v, r = divmod(pivot[i]*row[k]-row[i]*pivot[k], last)
                check(not r, "Bareiss division")
                row[k] = v
        last = pivot[i]
    return sign*rows[-1][-1]


def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    content = gcd(*p)*(1 if p[-1] > 0 else -1)
    return [z//content for z in p]


def gcd_poly(a, b):
    while b:
        while len(a) >= len(b):
            shift = len(a)-len(b)
            a = primitive([v*b[-1] for v in a[:shift]] +
                          [u*b[-1]-v*a[-1] for u, v in zip(a[shift:], b)])
        a, b = b, a
    return a


def projection(E, C):
    # Res_Y(f,g) has X-degree at most deg(f)*deg(g) for total degrees.
    m, n = [max(j for i, j, k in h.terms) for h in (E, C)]
    bound = prod(max(i+j for i, j, k in h.terms) for h in (E, C))
    values = [resultant(E.at_x(i, m), C.at_x(i, n)) for i in range(bound+1)]
    base, out = [1], [0]*(bound+1)
    for i in range(bound+1):
        c, r = divmod(values[0], factorial(i))
        check(not r, "integral interpolation")
        for j, v in enumerate(base):
            out[j] += v*c
        values = [b-a for a, b in zip(values, values[1:])]
        base = [a-i*b for a, b in zip([0]+base, base+[0])]
    return primitive(out)


def scan():
    cases = {
        "3-4-5": (25, 9, 16), "5-12-13": (169, 144, 25), "13-14-15": (225, 169, 196),
        "equilateral": (1, 1, 1), "isosceles": (5, 5, 4), "right isosceles": (2, 2, 4),
        "obtuse scalene": (17, 2, 25), "thin scalene": (966290, 290, 1000000),
        "tall": (10001, 10001, 4), "flat": (10001, 10001, 40000)
    }
    exponents = list(map(Q, ["1/100", "1/2", "1", "3/2", "2", "3", "4", "19", "100"]))
    records = []
    for name, sides in cases.items():
        hashes, degrees = [], []
        a, b, c = sides
        discard = X**16*(X-1)**6*(c*X**2-(a+c-b)*X+a)
        # Remove integer content so exact division works for nonprimitive shapes.
        discard = Poly({k: v//gcd(*discard.terms.values()) for k, v in discard.terms.items()})
        for alpha in exponents:
            E, C = equations(sides, alpha)
            U = [projection(E, c) for c in C]
            check(all(U), "nonzero resultant")
            common = gcd_poly(*U)
            residual = Poly({(j, 0, 0): v for j, v in enumerate(common)}).divide(discard)
            excess = name == "isosceles" and alpha == 1
            check(max(residual.terms)[0] == (14 if excess else 12), "residual degree")
            if excess:
                residual.divide((4*X-5)**2)
            hashes.append(digest([U, common]))
            degrees.append(len(common)-1)
        records.append(dict(shape=name, squared_sides=sides, gcd_of_projections_degrees=degrees,
                            projections_sha256=digest(hashes)))
    return dict(exponents=list(map(str, exponents)), records=records, cases=len(cases)*len(exponents),
                residual_degrees={"12": 89, "14": 1},
                common_curve_components=0)


# Centres in units 10^-14. The three entries rotate the side labels cyclically.
CENTRES = {
    ((25, 9, 16), 2): [
        (58877463864399, 100662947325407),
        (244533224259207, 179457618400439),
        (69396983618422, 536039308787654),
    ],
    ((25, 9, 16), 3): [
        (59464187294400, 112606932568056),
        (241913794065545, 202544549270067),
        (69496357599680, 621179533267131),
    ],
    ((25, 9, 16), 5): [
        (60706870806555, 138183201719546),
        (236564820370250, 253023805524355),
        (69694714388922, 810650226828704),
    ],
    ((169, 144, 25), 2): [
        (25108297291921, 283504872290000),
        (133957230084629, 52478360747048),
        (297874659683220, 548276531784820),
    ],
    ((169, 144, 25), 3): [
        (25359476272100, 321799456628692),
        (132975495234156, 58145400811938),
        (296743609938914, 633035938911594),
    ],
    ((169, 144, 25), 5): [
        (25884237711219, 406577957405434),
        (130957261036557, 69986715967980),
        (294495191883286, 821911024111410),
    ],
    ((225, 169, 196), 2): [
        (88268840614082, 176376436149606),
        (126857500175896, 215515476412253),
        (89303480532006, 273292746961579),
    ],
    ((225, 169, 196), 3): [
        (88415687289594, 200054463890106),
        (126520899061604, 245429228846495),
        (89393554818829, 312888827360869),
    ],
    ((225, 169, 196), 5): [
        (88720125659194, 251585876619415),
        (125830860409274, 310915613257286),
        (89577845201245, 400054512746291),
    ],
}


def certify_box(F, sides, t, centre):
    """Integer Taylor coefficients on the unit bidisc about the proposed solution."""
    a, b, c = sides
    scale, radius = 10**14, 100
    x, y = centre
    check(min(x, y) > radius, "positive box")
    def shift(f):
        out = {}
        for (i, j, k), v in f.terms.items():
            check(i+j <= 12, "Taylor degree")
            base = v*t**k*scale**(12-i-j)
            for r in range(i+1):
                u = base*comb(i, r)*x**(i-r)*radius**r
                for s in range(j+1):
                    z = u*comb(j, s)*y**(j-s)*radius**s
                    out[r, s] = out.get((r, s), 0) + z
        return out

    g, h = [shift(f) for f in (b*F[0]-a*F[1], b*F[2]-c*F[1])]
    det = g[1, 0]*h[0, 1]-g[0, 1]*h[1, 0]
    check(det != 0, "singular centre")
    bounds = []
    for u, v in [(h[0, 1], -g[0, 1]), (-h[1, 0], g[1, 0])]:
        norm = sum(max(1, i+j)*abs(u*g.get((i, j), 0)+v*h.get((i, j), 0))
                   for i, j in g.keys() | h.keys() if i+j != 1)
        check(10*norm < abs(det), "contraction")
        bounds.append(Q(norm, abs(det)))
    return max(bounds)


def boxes(F):
    expected = {(s, t) for s in [(25, 9, 16), (169, 144, 25), (225, 169, 196)]
                for t in (2, 3, 5)}
    check(set(CENTRES) == expected, "box coverage")
    bounds, records = [], []
    for (sides, t), centres in CENTRES.items():
        check(len(centres) == 3, "label coverage")
        for i, centre in enumerate(centres):
            bounds.append(certify_box(F, sides[i:]+sides[:i], t, centre))
        records.append(dict(squared_sides=sides, alpha=str(Q(t-1, 2)), centres=centres))
    # Round the largest bound upwards, exactly.
    bound = -((-max(bounds)*10**9)//1)
    return dict(count=len(bounds), scale=10**14, radius_units=100, records=records,
                contraction_bound=str(Q(bound, 10**9)))


def witness(F, charges=(2197, 1690, 10)):
    sites = [(-13, 26), (5, -25), (5, 5)]
    R = [x*x+y*y for x, y in sites]
    eff = [Q(q, r*r) for q, r in zip(charges, R)]
    l = [v/sum(eff) for v in eff]
    check(all(sum(l[i]*sites[i][j] for i in I) == 0 for j in range(2)), "balance")
    H = [[4*sum(l[i]*sites[i][j]*sites[i][k]/R[i] for i in I) - int(j == k)
          for k in range(2)] for j in range(2)]
    check(H == [[0, 0], [0, 2]], "null line")
    check(sum(l[i]*(6*Q(x**3, R[i]**2)-3*Q(x, R[i]))
              for i, (x, y) in enumerate(sites)) == 0, "null cubic")
    a, b, c = sides = tuple(sum((sites[i-1][j]-sites[i-2][j])**2 for j in range(2)) for i in I)
    A, B, C = [f.value(Q(13, 2), Q(1, 2), 3) for f in F]
    check(b*A == a*B and b*C == c*B and B > 0, "inverse chart")
    E, wedges = equations(sides, Q(1))
    check(all(f.value(*l[:2]) == 0 for f in [E, *wedges]), "contact")
    dx, dy = (E.diff(j).value(*l[:2]) for j in range(2))
    # Columns (-18,21),(0,-30) convert barycentric displacements to Cartesian.
    check(dx != 0 and (dx+21*dy/30) == 0 and dy == -30*11830000, "gradient coordinates")
    U = [projection(E, f) for f in wedges]
    check(all(U) and all(sum(v*l[0]**i for i, v in enumerate(p)) == 0 for p in U),
          "isolated common zero")
    # Not a stored claim. E has a nonzero constant leading coefficient in t
    # (checked in equations), so a common factor of E and a wedge has t-degree
    # zero and would divide both resultants. Both resultants U are nonzero
    # (checked above), so the bivariate gcd is a unit. THEOREMS_AND_PEEL.md section 7.
    check(E.terms.get((0, 6, 0)) and all(U), "unit bivariate gcd")
    bivariate_gcd = 1
    return dict(alpha=1, sites=sites, charges=charges, barycentric=list(map(str, l)),
                normalized_hessian=[[0, 0], [0, 2]], sextic_gradient=[0, 11830000],
                bivariate_gcd=bivariate_gcd, chart=["13/2", "1/2"])


def mutations(F, jac):
    def reject(call, message):
        try:
            call()
        except ValueError as exc:
            check(str(exc) == message, "wrong rejection")
            return message
        raise ValueError("accepted mutation")
    return [
        reject(lambda: negative(jac+1), "Jacobian sign"),
        reject(lambda: witness(F, (2197, 1691, 10)), "balance"),
        reject(lambda: certify_box(F, (25, 9, 16), 3, (10**14, 10**14)), "contraction"),
        reject(lambda: equations((1, 1, 4), Q(1)), "triangle and exponent"),
        reject(lambda: equations((1, 1, 1), Q(0)), "triangle and exponent"),
    ]


def main():
    check(sys.argv[1:] in ([], ["--write"]), "usage")
    F, jac, stats = chart()
    cubic_at_infinity()
    incenter()
    mixed_derivative()
    result = dict(incenter_determinant="1/4", jacobian=stats, witness=witness(F), enclosures=boxes(F),
                  elimination=scan(), vertex_cubic="identity", rejected=mutations(F, jac))
    data = (json.dumps(result, sort_keys=True, indent=2)+"\n").encode()
    path = Path(__file__).resolve()
    cert = path.with_name(path.stem.removeprefix("verify_").upper()+"_CERT.json")
    if sys.argv[1:]:
        cert.write_bytes(data)
    check(cert.read_bytes() == data, "certificate differs")
    print("PASS 919 Jacobian coefficients, 27 enclosures, 90 eliminations, 5 rejections")
    print("SHA256", sha256(data).hexdigest())


if __name__ == "__main__":
    main()
