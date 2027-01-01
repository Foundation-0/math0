#!/usr/bin/env python3
"""Exact finite checks for the rank-three construction. No input code is executed.
Run with --emit to rebuild both TSV files. By default compare every byte.
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
POS = "w3_n9_nonobtuse_sharp"
NEAR = "w4_n14_sharp"
SCALE = 1 << 80


class Failure(Exception):
    pass


def check(ok, reason):
    if ok is not True:
        raise Failure(reason)


def reject(reason, fn):
    try:
        fn()
    except Failure as exc:
        check(str(exc) == reason, "misdirected tamper " + reason)
        print("  rejected", reason)
    else:
        raise Failure("accepted tamper " + reason)


def load_data():
    data = (HERE.parent / "verify_weighted_spectral_exact.py").read_bytes()
    check(sha256(data).hexdigest() ==
          "5898e2ffcb30b818d2e18db8c9a17c8dfae3f5c1b97e70eaa9660bf3bc874ba8",
          "input digest")
    node, = (s for s in ast.parse(data).body if isinstance(s, ast.Assign)
             and any(isinstance(t, ast.Name) and t.id == "WITNESSES" for t in s.targets))
    cases = ast.literal_eval(node.value)
    check(len(cases) == 13, "case list")
    return cases


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


def T(a):
    return list(zip(*a, strict=True))


def mm(a, b):
    cols = T(b)
    return [[dot(r, c) for c in cols] for r in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def det(a):
    (p, q, r), (s, t, u), (v, w, z) = a
    return p*(t*z-u*w) + q*(u*v-s*z) + r*(s*w-t*v)


def norm2(a):
    return sum(dot(r, r) for r in a)


def clique(adj, size, avail=None):
    if size == 0:
        return True
    if avail is None:
        avail = (1 << len(adj))-1
    while avail.bit_count() >= size:
        v = avail.bit_length()-1
        avail ^= 1 << v
        if clique(adj, size-1, avail & adj[v]):
            return True
    return False


def rebuild(w):
    n, k, x, mask = (w[key] for key in ("n", "omega", "X", "adj"))
    check(type(n) is int and type(k) is int and len(mask) == len(x) == n and
          all(len(r) == 3 and all(type(z) is int for z in r) for r in x), "data type")
    check(all(type(a) is int and 0 <= a < (1 << n) and not (a >> i & 1)
              for i, a in enumerate(mask)) and
          all((mask[i] >> j ^ mask[j] >> i) & 1 == 0
              for i, j in combinations(range(n), 2)), "mask")
    check(not clique(mask, k+1), "forbidden clique")
    g = mm(x, T(x))
    a = [[max(0, v) if mask[i] >> j & 1 else 0 for j, v in enumerate(r)]
         for i, r in enumerate(g)]
    supp = [sum(1 << j for j, v in enumerate(r) if v) for r in a]
    check(clique(supp, k), "support clique")
    d, n2 = norm2(g), norm2(a)
    check(n2 > 0 and Q(n2, d) == Q(w["num"], w["den"]), "certificate")
    check(k*n2 > (k-1)*d, "threshold")
    h = mm(T(x), x)
    c = mm(mm(T(x), a), x)
    check(trace(h) == trace(g) and norm2(h) == d and
          trace(c) == n2 == sum(dot(r, s) for r, s in zip(g, a, strict=True)),
          "trace contraction")
    return g, a, h, c


def charpoly(a):
    # Faddeev-LeVerrier. The last remainder must be the zero matrix.
    n = len(a)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coeff = [1]
    for k in range(1, n+1):
        b = mm(a, b)
        z, rem = divmod(-trace(b), k)
        check(rem == 0, "integral charpoly")
        coeff.append(z)
        for i in range(n):
            b[i][i] += z
    check(norm2(b) == 0 and coeff[1] == 0 and -2*coeff[2] == norm2(a),
          "Cayley-Hamilton")
    return coeff


def above(coeff, x):
    # Shift p(t) to p(t+x). For all-real roots, variations count strict positives.
    b = list(coeff)
    for k in range(len(b)-1, 0, -1):
        for j in range(1, k+1):
            b[j] += x*b[j-1]
    signs = [z > 0 for z in b if z]
    return sum(left != right for left, right in zip(signs, signs[1:]))


def spectral_interval(a, cert):
    p, n2 = charpoly(a), norm2(a)
    scale = 1 << 48
    coeff = [v*scale**i for i, v in enumerate(p)]
    count = above(coeff, 0)
    check(count >= 3, "positive modes")
    lower = []
    for rank in range(3):
        lo, hi = 0, (isqrt(n2)+1)*scale
        while hi-lo > 1:
            mid = (hi+lo)//2
            if above(coeff, mid) > rank:
                lo = mid
            else:
                hi = mid
        lower.append(lo)
    l, u = (Q(sum((v+i)**2 for v in lower), n2*scale**2) for i in (0, 1))
    check(cert < l < u < 1, "spectral interval")
    return count, l, u


def cubic(r, sign):
    return (1-r*r)/3, (1-3*r*r+2*sign*r**3)/27


def distance_bracket(e, f, sign, feasible=False):
    # Exact minimizer on each parametric arc, specified by a quartic and a dyadic
    # isolator. Lipschitz error from the left endpoint is at most 1/SCALE.
    def critical(i):
        r = Q(i, SCALE)
        a, b = cubic(r, sign)
        return 3*(a-e)+(1-sign*r)*(b-f)

    lo, hi = 0, SCALE
    check(critical(lo) > 0 > critical(hi), "arc bracket")
    while hi-lo > 1:
        mid = (hi+lo)//2
        if critical(mid) >= 0:
            lo = mid
        else:
            hi = mid
    if feasible and sign == -1:
        lo = min(lo, SCALE//2)
    a, b = cubic(Q(lo, SCALE), sign)
    sq = (a-e)**2 + (b-f)**2
    q = isqrt(sq.numerator*SCALE**2//sq.denominator)
    check(q > 1, "interior distance")
    return lo, q-1, q+2


def moment(a):
    t = trace(a)
    check(a[0][0] > 0 and a[0][0]*a[1][1] > a[0][1]**2 and det(a) > 0
          and [tuple(r) for r in a] == T(a), "positive definite")
    e = Q(t*t-norm2(a), 2*t*t)
    f = Q(det(a), t**3)
    r2, h = 1-3*e, 27*f-9*e+2
    shifted = [[3*v-t*(i == j) for j, v in enumerate(row)] for i, row in enumerate(a)]
    check(det(shifted) == t**3*h and
          6*t**3*f == t**3-3*t*norm2(a)+2*trace(mm(mm(a, a), a)), "Hessian")
    disc = e**2-4*e**3-4*f+18*e*f-27*f*f
    check(4*r2**3-h*h == 27*disc > 0 and h != 0, "strict interior")
    return e, f, r2, h, disc


def projection(a):
    e, f, r2, h, disc = moment(a)
    # Vertical gaps in 27F are sqrt(rad)-h and sqrt(rad)+h.
    rad = 4*r2**3
    foot = min(Q(1, 3), max(Q(2, 9), e+h/90))
    segment2 = (e-foot)**2 + (f-(9*foot-2)/27)**2
    up = distance_bracket(e, f, 1)
    down = distance_bracket(e, f, -1)
    arc = distance_bracket(e, f, -1, True)
    flat2 = max(e-Q(1, 4), 0)**2 + f*f
    y = isqrt(flat2.numerator*SCALE**2//flat2.denominator)
    bottom = min(arc[1], y), min(arc[2], y+1)
    return (e, f, r2, h, disc, rad, h*h/810, segment2, *up, *down, *bottom)


def orbit14(x, a):
    # In the supplied ordering the two seven-cycles interleave.
    p, q = (0, 1, 8, 12, 6, 7, 9), (13, 4, 10, 2, 11, 5, 3)
    check([x[i] for i in p] == [x[i] for i in q], "paired directions")
    for left in (p, q):
        for right in (p, q):
            for i, v in enumerate(left):
                for j, w in enumerate(right):
                    dist = min((i-j) % 7, (j-i) % 7)
                    check((a[v][w] > 0) == (dist == 1 if left == right else dist <= 2),
                          "paired support")


def tables(cases):
    rows = [("case", "matrix", "E", "F", "r2", "H", "disc", "rad", "line_d2",
             "segment_d2", "upper_r_floor", "upper_d_lo", "upper_d_hi",
             "lower_r_floor", "lower_d_lo", "lower_d_hi", "bottom_d_lo", "bottom_d_hi")]
    spec = [("case", "omega", "n", "minGram", "D", "N", "certificate", "positive_count",
             "spectral_lo", "spectral_hi")]
    for name, w in cases.items():
        g, a, h, c = rebuild(w)
        d, n2, least = norm2(g), norm2(a), min(map(min, g))
        check((least == 54 if name == POS else least < 0), "sign class")
        if name == NEAR:
            orbit14(w["X"], a)
        cert = Q(n2, d)
        spec.append((name, w["omega"], w["n"], least, d, n2, cert,
                     *spectral_interval(a, cert)))
        s, m, ca = (projection(z) for z in (h, mm(h, h), c))
        e, f = s[:2]
        check(m[:2] == ((e*e-2*f)/(1-2*e)**2, f*f/(1-2*e)**3), "square map")
        x = w["X"]
        check(e*trace(h)**2 == sum(g[i][i]*g[j][j]-g[i][j]**2
                                  for i, j in combinations(range(len(g)), 2))
              and f*trace(h)**3 == sum(det(v)**2 for v in combinations(x, 3)),
              "exterior powers")
        for op, values in zip(("S", "M", "S_A"), (s, m, ca), strict=True):
            negative = op == "S" and name in ("w3_n9_small", "w3_n9_sharp")
            check((values[3] < 0) == negative, "wall side")
            rows.append((name, op, *values))
        print(f"  {name}  minGram={least}  N/D={cert}  sign(H_S)={'+' if s[3]>0 else '-'}")
    nearest = min(rows[1:], key=lambda r: r[11])
    check(934*SCALE < nearest[11]*10**12 < nearest[12]*10**12 < 935*SCALE,
          "upper distance bracket")
    check(nearest[:2] == (NEAR, "S") and
          all(nearest[12] < r[11] for r in rows[1:] if r is not nearest), "nearest upper")
    return rows, spec


# Q[x]/(x^3+x^2-2x-1), x = 2 cos(2 pi/7). Only scalar division is needed.
class Cubic:
    def __init__(self, a, b=0, c=0):
        self.v = (Q(a), Q(b), Q(c))

    def __add__(self, z):
        if not isinstance(z, Cubic):
            z = Cubic(z)
        return Cubic(*(a+b for a, b in zip(self.v, z.v, strict=True)))

    __radd__ = __add__

    def __neg__(self):
        return Cubic(*(-a for a in self.v))

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return (-self) + z

    def __mul__(self, z):
        if not isinstance(z, Cubic):
            z = Cubic(z)
        a, b, c = self.v
        d, e, f = z.v
        h, j = b*f+c*e, c*f
        # x^3 = 1+2x-x^2 and x^4 = -1-x+3x^2
        return Cubic(a*d+h-j, a*e+b*d+2*h-j, a*f+b*e+c*d-h+3*j)

    __rmul__ = __mul__

    def __truediv__(self, z):
        return self * Q(1, z)

    def __eq__(self, z):
        if not isinstance(z, Cubic):
            z = Cubic(z)
        return self.v == z.v

    def positive(self):
        # A sufficient rational sign test on the chosen root interval.
        return sum(a*(LEFT if a >= 0 else RIGHT)**i for i, a in enumerate(self.v)) > 0


LEFT, RIGHT = Q(56, 45), Q(5, 4)


def poly(x):
    return x*x*x + x*x - 2*x - 1


def orbit_check(left=LEFT):
    check(poly(left) == Q(-1189, 45**3) < 0 < poly(RIGHT), "root bracket")
    x = Cubic(0, 1)
    z = [Cubic(2), x]
    for _ in range(6):
        z.append(x*z[-1]-z[-2])
    check(poly(x) == 0 and z[7] == 2 and z[1:7] == z[6:0:-1], "cosine recurrence")
    g = [1+v/2 for v in z[:7]]
    check(all(v.positive() for v in g) and (-z[2]).positive() and (-z[3]).positive(),
          "strictly acute orbit")
    seed = [u if j in (1, 6) else Cubic(0) for j, u in enumerate(g)]
    cycle = [(1 << ((i+1) % 7)) | (1 << ((i-1) % 7)) for i in range(7)]
    check(clique(cycle, 2) and not clique(cycle, 3), "cycle clique")

    def modes(row):
        return [sum(v*z[i*j % 7] for i, v in enumerate(row))/2 for j in range(4)]

    h, d = modes(g), modes(seed)
    check(h == [7, Q(7, 2), 0, 0] and d == [g[1]*v for v in z[:4]] and
          all(d[i].positive() and (h[i]-d[i]).positive() for i in (0, 1)) and
          all((-d[i]).positive() for i in (2, 3)), "orbit Fourier modes")
    full = Q(147, 2)
    rho = (2+x)*(2+x)/21
    check(7*dot(g, g) == full and 7*dot(seed, seed) == full*rho and
          h[0]*d[0]+2*h[1]*d[1] == full*rho, "cycle energy")
    check((2+LEFT)**2/21 == Q(21316, 42525) > Q(1, 2) and
          (rho-Q(1, 2)).positive(), "cycle gap")
    for weight in (Q(1), Q(101, 100)):
        check(4*(weight+LEFT/2)**2 > 7*(weight**2+Q(1, 2)), "cap tilt")
        a, c = 1/(2*(1+weight)), weight/(1+weight)
        check(cubic(c-a, 1) == (a*a+2*a*c, a*a*c), "upper arc")
    check(cubic(Q(1, 4), 1) == (Q(5, 16), Q(1, 32)), "orbit moment")
    # Same moment from a strictly positive orthant frame with the same masses.
    a2, b2 = Q(5, 12), Q(7, 12)
    check(a2+b2 == 1 and a2/3 > b2/6 and
          (1+6*a2)/7 == Q(1, 2) and 3*b2/7 == Q(1, 4), "orthant control")
    check(modes([v*v for v in g]) == [Q(21, 2), 7, Q(7, 4), 0], "square rank five")
    # SDP extremizer with diagonal -z[3] and adjacent entries 1.
    dual = [-z[3], 1, 0, 0, 0, 0, 1]
    check(modes(dual) == [v-z[3] for v in z[:4]] and
          all((v-z[3]).positive() for v in z[:3]) and (2+z[3]).positive(),
          "SDP rank five")
    check((2-rho*(2-z[3])).positive(), "SDP bound")
    # DNN threshold c and CP threshold 2c^2 for the seven rays, c = cos(pi/7).
    c = -z[3]/2
    check((1-c).positive() and (2*c*c-1).positive(), "polar threshold")
    # Exact maximum over triangle-free masks for this particular frame.
    w = [v*v for v in g]
    check((w[1]-2*w[2]-7*w[3]).positive(), "mask dominance")
    best = list(cycle)
    for i, j in ((0, 3), (1, 4), (2, 5)):
        best[i] |= 1 << j
        best[j] |= 1 << i
    check(not clique(best, 3), "long matching")
    return h, d, rho


def check_join(k, m, b, full, loss, wrong=0):
    width = k*m+b
    missing = m*k*k*loss+b*full+wrong
    check(width*full-missing == m*k*(full-k*loss), "join identity")
    check(width*missing < width**2*full, "join sign")


def family(cases):
    h, d, rho = orbit_check()
    g, a, _, _ = rebuild(cases[POS])
    full, loss = norm2(g), norm2(g)-norm2(a)
    check((full, loss, full-3*loss) == (21108989361466, 7036242657860, 261387886),
          "integral seed")
    for m, b in ((1, 0), (1, 1), (1, 2), (2, 2)):
        integral_join(cases[POS], m, b)
    for width in (*range(2, 65), 10**50, 10**50+1):
        if width >= 3:
            check_join(3, *divmod(width, 3), full, loss)
        m, b = divmod(width, 2)
        check_join(2, m, b, 42525, 21209)
        t, delta = Q(width, 2), rho-Q(1, 2)
        energy = t*t-m*(1-rho)-Q(b, 4)
        check(energy == t*t-t*(1-rho)-b*delta/2 and
              energy-(t*t-t/2) == m*delta, "certificate excess")
        # Trace of the square from the block modes, including negative eigenvalues.
        frob = Cubic(0)
        for i, mult in enumerate((1, 2, 2, 2)):
            gap = h[i]-d[i]
            u = m*h[i]-gap
            coupling2 = b*m*h[i]*h[i]/2
            frob += mult*((m-1)*gap*gap+u*u+2*coupling2)
            p = t*h[i]-gap
            check(p*p-u*p-coupling2 == b*h[i]/2*(b*h[i]/2-gap), "mode residual")
        check(frob == Q(147, 2)*energy, "spectral energy")
    # Polynomial identity for the second-order expansion (both parities).
    q = (d[0]*d[0]+2*d[1]*d[1])/Q(147, 2)
    check((q-rho*rho).positive(), "strict spectral correction")
    for b in (0, 1):
        const = sum(mult*((h[i]-d[i])*(h[i]-d[i])+b*h[i]*(h[i]/2-d[i]))
                    for i, mult in enumerate((1, 2)))/Q(147, 2)
        check(const == 1-2*rho+q-b*delta and
              const-(1-rho)*(1-rho)+b*delta/2 == q-rho*rho-b*delta/2,
              "second-order term")
    print("  C7 field, two joins, Fourier energy, excess and rank-five SDP checked")


def integral_join(w, m, b):
    # Build the integer lift independently of the loss formula.
    # Each cell has (block index, seed replica index, original vertex).
    cells = [(i, j, v) for i in range(m+b) for j in range(3 if i < m else 1)
             for v in range(9)]
    seed_g, seed_a, _, _ = rebuild(w)
    x = [w["X"][v] for _, _, v in cells]
    g = mm(x, T(x))
    a = [[g[r][s] if i != k else seed_a[v][u] if i < m else 0
          for s, (k, _, u) in enumerate(cells)] for r, (i, _, v) in enumerate(cells)]
    width = 3*m+b
    check(min(map(min, g)) > 0 and
          norm2(g) == width**2*norm2(seed_g) and
          norm2(g)-norm2(a) == 9*m*(norm2(seed_g)-norm2(seed_a))+b*norm2(seed_g)
          and width*norm2(a) > (width-1)*norm2(g), "integral lift")


def negative_controls(cases):
    w = cases[POS]
    mask = w["adj"].copy()
    mask[0] ^= 2
    reject("mask", lambda: rebuild(dict(w, adj=mask)))
    mask = w["adj"].copy()
    for i, j in combinations(range(4), 2):
        mask[i] |= 1 << j
        mask[j] |= 1 << i
    reject("forbidden clique", lambda: rebuild(dict(w, adj=mask)))
    x = [r.copy() for r in w["X"]]
    x[0][0] += 1
    reject("certificate", lambda: rebuild(dict(w, X=x)))
    x[0][0] = "339"
    reject("data type", lambda: rebuild(dict(w, X=x)))
    reject("strict interior", lambda: moment([[1, 0, 0], [0, 1, 0], [0, 0, 2]]))
    reject("root bracket", lambda: orbit_check(RIGHT))
    reject("join identity", lambda: check_join(2, 3, 1, 42525, 21209, 1))
    reject("join sign", lambda: check_join(2, 3, 1, 2, 1))


def table_file(name, rows, emit):
    path = HERE / name
    check(all(len(row) == len(rows[0]) for row in rows), "column count")
    data = "".join("\t".join(map(str, row))+"\n" for row in rows).encode("ascii")
    if emit:
        path.write_bytes(data)
    check(data == path.read_bytes(), "table " + name)
    print(f"  {name}  {len(rows)-1} rows  sha256={sha256(data).hexdigest()}")


def main():
    check(sys.argv[1:] in ([], ["--emit"]), "usage: verify_braid_a_exact.py [--emit]")
    cases = load_data()
    print("Exact supplied certificates and projections")
    rows, spec = tables(cases)
    print("Universal family and controls")
    family(cases)
    negative_controls(cases)
    for name, data in (("braid_a_moments.tsv", rows), ("braid_a_spectra.tsv", spec)):
        table_file(name, data, len(sys.argv) == 2)
    print("PASS")


if __name__ == "__main__":
    main()
