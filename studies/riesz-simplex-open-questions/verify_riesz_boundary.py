"""Exact enclosures and identities for the distance exponent. Run with -I -B."""
from dataclasses import dataclass
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path
import json
import sympy as sp


def require(condition, label):
    if not condition:
        raise ValueError(label)


@dataclass(frozen=True)
class Range:
    lo: Q
    hi: Q

    def __post_init__(self):
        require(all(type(a) in (int, Q) for a in (self.lo, self.hi))
                and self.lo <= self.hi, "rational ordered interval")

    def __add__(self, v):
        v = interval(v)
        return Range(self.lo + v.lo, self.hi + v.hi)

    __radd__ = __add__

    def __neg__(self):
        return Range(-self.hi, -self.lo)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return v + (-self)

    def __mul__(self, v):
        v = interval(v)
        terms = [a*b for a in (self.lo, self.hi) for b in (v.lo, v.hi)]
        return Range(min(terms), max(terms))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.lo > 0, "positive denominator")
        return Range(Q(1, self.hi), Q(1, self.lo))

    def norm(self):
        return max(abs(self.lo), abs(self.hi))

    def midpoint(self):
        return Q(self.lo + self.hi, 2)


def interval(v):
    return v if isinstance(v, Range) else Range(v, v)


GRID = 10**140


def square_root(v):
    require(v.lo > 0, "root domain")
    a = isqrt((v.lo * GRID**2) // 1)
    b = isqrt((v.hi * GRID**2) // 1) + 1
    require(a*a <= v.lo*GRID**2 <= v.hi*GRID**2 < b*b, "root bracket")
    return Range(Q(a, GRID), Q(b, GRID))


def power(v, d):
    # Binary expansion, from the integer part through successive square roots.
    n = d.denominator
    require(v.lo > 0 and d > 0 and n & (n-1) == 0, "positive dyadic power")
    whole, residue = divmod(d.numerator, n)
    result = Range(v.lo**whole, v.hi**whole)
    while n > 1:
        n //= 2
        v = square_root(v)
        if residue & n:
            result *= v
            result = Range(Q((result.lo*GRID)//1, GRID), Q(-((-result.hi*GRID)//1), GRID))
    return result


def field(sites, charges, alpha, point, radius):
    x, y = (Range(t-radius, t+radius) for t in point)
    d = 1 + alpha/2
    g = [interval(0), interval(0)]
    H = [[interval(0), interval(0)] for _ in range(2)]
    for (h, k), q in zip(sites, charges, strict=True):
        v = (h-x, k-y)
        R = sum(z*z for z in v)
        w = q * power(R, d).reciprocal()
        inv = R.reciprocal()
        for i in range(2):
            g[i] += w*v[i]
            for j in range(2):
                H[i][j] += w*(2*d*v[i]*v[j]*inv-int(i == j))
    return g, H


def orient(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def upper(v):
    return str(Q(-((-v*10**20)//1), 10**20))


def box(sites, charges, alpha, p, rad):
    for i, a in enumerate(sites):
        b = sites[(i+1) % 4]
        require(orient(a, b, sites[(i+2) % 4]) > 0, "strict turn")
        require(orient(a, b, p) > rad*sum(abs(x-y) for x, y in zip(a, b, strict=True)),
                "whole box in open hull")
    g, H0 = field(sites, charges, alpha, p, Q(0))
    _, H = field(sites, charges, alpha, p, rad)
    A, B, D = H[0][0], H[0][1], H[1][1]
    require(A.lo > 0 and (A*D-B*B).lo > 0, "positive Hessian throughout")
    a, b, c = (e.midpoint() for e in (H0[0][0], H0[0][1], H0[1][1]))
    det = a*c-b*b
    require(det > 0, "invertible preconditioner")
    C = ((c/det, -b/det), (-b/det, a/det))
    shift = max(sum(row[k]*g[k] for k in range(2)).norm() for row in C)
    contraction = max(sum((int(i == j)-sum(row[k]*H[k][j] for k in range(2))).norm()
                          for j in range(2)) for i, row in enumerate(C))
    ratio = shift/rad + contraction
    require(ratio < Q(1, 10**8), "strict Krawczyk margin")
    return dict(center=list(map(str, p)), radius=str(rad), positive_definite=True,
                shift_over_radius_upper=upper(shift/rad), contraction_upper=upper(contraction),
                krawczyk_ratio_upper=upper(ratio))


def kite(alpha, top, bottom, north, south, x, y, z, rad):
    sites = ((1, 0), (0, top), (-1, 0), (0, -bottom))
    charges = (1, north, 1, south)
    require(min(charges) > 0 and rad > 0 and x > 2*rad and alpha > 0, "separated positive data")
    boxes = [box(sites, charges, alpha, p, rad) for p in [(x, y), (-x, y), (Q(0), z)]]
    return dict(alpha=str(alpha), sites=[[str(u), str(v)] for u, v in sites],
                charges=list(map(str, charges)), boxes=boxes)


def witnesses():
    return [
        kite(Q(12484029160831, 2**40), Q("6.180061949782806"), 10**15,
             Q("220135185.5377667150251777125772181219201242156018513118010682172750587967238331745252068855222645671215491616180899235923135384683"),
             Q("7.387175854124862245759906109830695429297979319887293273171237954454428904732262571894066801700904723668654427204108701993489379326e184"),
             Q("1e-8"), Q("1.053297460706791"),
             Q("-0.2792403347325605560866890324517324548150744620791231796867502370586261959542403045927114222041736430048386136252951108592141741966"),
             Q("1e-40")),
        kite(Q(12), 7, 40, 2263557000, 197560550000000000000,
             Q("0.0299967768624564351982976824284157445608"),
             Q("1.0999999262619772320393610409344972203356"),
             Q("-0.3397502604764306368713840161784304459899"), Q("1e-14"))
    ]


def triangle():
    # Cramer's rule after multiplying row i by conjugate(z_i).
    x = sp.symbols("x1:4", real=True)
    y = sp.symbols("y1:4", real=True)
    z = [x[i]+sp.I*y[i] for i in range(3)]
    h = [sp.conjugate(t) for t in z]
    R = [x[i]**2+y[i]**2 for i in range(3)]
    A = [x[i-2]*y[i-1]-y[i-2]*x[i-1] for i in range(3)]
    area = sum(A)
    moment = sum(R[i]*A[i] for i in range(3))
    def det(cols):
        return sp.Matrix.hstack(*map(sp.Matrix, cols)).det().expand()
    den = det([h, R, [t*t for t in h]])
    num_b = det([h, z, [t*t for t in h]])
    num_c = det([h, R, z])
    require(sp.expand(den+2*sp.I*area*sp.prod(h)) == 0, "basis determinant")
    require(sp.expand(num_c+2*sp.I*moment) == 0, "conjugate numerator")
    require(sp.expand(num_b*sp.conjugate(num_b) - 4*moment**2 + 16*area*sp.prod(A)) == 0,
            "squared slope identity")
    # Four vertices of a kite, p at the diagonal intersection.
    a, b = sp.symbols("a b", positive=True)
    M = sp.Matrix([[1, 1, 0, 1], [1, 0, a, -1], [1, -1, 0, 1], [1, 0, -b, -1]])
    require(sp.expand(M.det()**2-16*(a+b)**2) == 0, "fourth sample incompatible")
    return dict(area="A = sum A_i (twice area)", moment="L = sum R_i A_i",
                squared_ratio="1 - 4 A prod(A_i) / L^2", kite_augmented_rank=4)


def degree():
    # Formal Pascal difference, dividing by (-1)^k binom(n,k).
    n, k, s = sp.symbols("n k s")
    require(sp.cancel((n-k)/n + k/n - 1) == 0, "telescoping coefficient")
    require(sp.expand(3*s**2-6*s*(s+2)+(s+2)*(s+4)+2*(s+4)*(s-1)) == 0,
            "balanced quartic")
    # Independent binomial summation using integer recurrence, including empty ranges.
    for D in range(2, 513):
        N = D+1
        h = D//2
        budget = (-1)**D*(1-N)
        row = 1
        partial = 0
        for i in range(h+1):
            if i:
                row, rem = divmod(row*(N-i+1), i)
                require(rem == 0, "integral binomial")
            if i >= 2:
                budget -= (-1)**(N-i)*row
            partial += (-1)**i*row
            require(partial == (-1)**i*comb(D, i), "partial sum")
        require(budget == (-1)**(D+h)*comb(D, h), "central degree")
    return dict(index="(-1)^(D+floor(D/2)) binom(D,floor(D/2))",
                integer_regression=[2, 512], D2="normalised logarithmic limit", D4=6)


def controls():
    for fn in (lambda: power(interval(Q(2)), Q(1, 3)),
               lambda: square_root(interval(Q(-1))),
               lambda: box(((1, 0), (0, 7), (-1, 0), (0, -40)), (1,)*4, Q(12),
                           (Q(1), Q(0)), Q("1e-6"))):
        try:
            fn()
        except ValueError:
            continue
        raise RuntimeError("negative control accepted")
    r = power(interval(Q(25, 16)), Q(3, 2))
    require(r.lo <= Q(125, 64) <= r.hi, "dyadic control")


if __name__ == "__main__":
    controls()
    result = dict(kernel="sum q_i |x-a_i|^(-alpha)", witnesses=witnesses(),
                  triangle=triangle(), harmonic_degree=degree(),
                  scope="Existence only. The infimum over convex configurations is unknown.")
    data = (json.dumps(result, indent=2, sort_keys=True, allow_nan=False)+"\n").encode("ascii")
    Path(__file__).with_name("RIESZ_BOUNDARY_CERT.json").write_bytes(data)
    print("PASS | six strict minima in two kites | slope ratio | harmonic degree")
    print("CERT_SHA256="+sha256(data).hexdigest())
