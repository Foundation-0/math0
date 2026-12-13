"""Verify covers by normal forms, field norms and local Hasse expansions."""

from itertools import product
from math import gcd, isqrt

from .algebra import Poly, check, field


class Curve:
    """The affine coordinate ring with monic relation in Y."""

    def __init__(self, data, factor, shift):
        self.F = F = field(data["p"], tuple(data["modulus"]))
        self.quad = data["family"] == "quad"
        self.h = 2 if self.quad else F.p
        self.d, self.c = len(data["f"])-1, data["c"]
        rhs = {(i, 0): F.mul[factor][a] for i, a in enumerate(data["f"])}
        rhs[0, 0] = F.add[rhs[0, 0]][shift]
        rhs[-1, 0] = self.c
        self.rhs = Poly(F, rhs)

    def weight(self, indices):
        i, j, u, v = indices
        return self.h * (i + self.F.q*u) + self.d * (j + self.F.q*v)

    def reduce(self, poly):
        """Divide by the curve equation, keeping the remainder."""
        while poly.data and (j := max(b for _, b in poly.data)) >= self.h:
            row = Poly(self.F, {(a, b-self.h): c for (a, b), c in poly.data.items() if b == j})
            poly = Poly(self.F, {ab: c for ab, c in poly.data.items() if ab[1] < j})
            poly = poly + row*self.rhs
            if not self.quad:
                poly = poly + row.shift(j=1)
        return poly

    def auxiliary(self, terms):
        """Expand a*b^q by repeated Frobenius in the quotient ring."""
        F = self.F
        yq = Poly(F, {(0, 1): 1})
        for _ in F.modulus:
            if self.quad:
                yq = self.reduce(yq.frobenius(F.p))
            else:
                # Only the constant coefficient needs raising and adding.
                const = Poly(F, {a: c for a, c in yq.data.items() if a[1] == 0})
                yq = const.frobenius(F.p) + self.rhs + Poly(F, {(0, 1): 1})
        out = Poly(F, {})
        for v in range(self.h):
            a = Poly(F, {(i+F.q*u, j): c for i, j, u, b, c in terms if b == v})
            out = out + self.reduce(a * (yq**v))
        return out

    def norm(self, phi):
        """Product over the deck transformations. Work in the Laurent ring."""
        F = self.F
        if self.quad:
            conjugate = Poly(F, {(i, j): F.neg[c] if j else c
                                 for (i, j), c in phi.data.items()})
            product = self.reduce(phi * conjugate)
        else:
            product = phi
            for t in range(1, F.p):
                translate = sum((phi.hasse(0, k).shift(scale=F.power(t, k))
                                 for k in range(self.h)), Poly(F, {}))
                product = self.reduce(product * translate)
        check(product.data and all(j == 0 for _, j in product.data), "zero or non-base norm")
        lo = min(product.data)[0] if self.c else 0
        hi = max(product.data)[0]
        return lo, [product.data.get((i, 0), 0) for i in range(lo, hi+1)]

    def points(self):
        """Exhaustive fibres independent of the interpolation equations."""
        F = self.F
        fibres = [[] for _ in F.elements]
        for y in F.elements:
            z = F.mul[y][y] if self.quad else F.add[F.power(y, F.p)][F.neg[y]]
            fibres[z].append(y)
        for x in range(int(bool(self.c)), F.q):
            for y in fibres[self.rhs.evaluate(x)]:
                yield x, y


def local_check(C, phi, m):
    """Evaluate normal-form Hasse jets at every rational point on the open chart."""
    F = C.F
    jets = [phi.hasse(k) for k in range(m)]
    rhs = [C.rhs.hasse(k) for k in range(m)]
    points = list(C.points())
    # All terms in these jets have the same small Y-degree bound h.
    for x, y in points:
        if C.quad and not y:
            # In A(X)+Y B(X), even and odd valuations cannot cancel.
            for k in range((m+1)//2):
                check(jets[k].evaluate(x, 0) == 0, "ramified even jet")
                if 2*k+1 < m:
                    check(jets[k].hasse(0, 1).evaluate(x) == 0, "ramified odd jet")
            continue
        Y = [y]
        for k in range(1, m):
            a = rhs[k].evaluate(x)
            if C.quad:
                for l in range(1, k):
                    a = F.add[a][F.neg[F.mul[Y[l]][Y[k-l]]]]
                Y.append(F.mul[a][F.inv[F.add[y][y]]])
            else:
                z = F.power(Y[k//F.p], F.p) if k % F.p == 0 else 0
                Y.append(F.add[z][F.neg[a]])
        powers = [[1] + [0]*(m-1), Y]
        while len(powers) < C.h:
            power = [0]*m
            for k in range(m):
                for l in range(k+1):
                    power[k] = F.add[power[k]][F.mul[Y[l]][powers[-1][k-l]]]
            powers.append(power)
        values = [0]*m
        xpowers = {}
        for k, jet in enumerate(jets):
            coeffs = [0]*C.h
            for (i, j), a in jet.data.items():
                if i not in xpowers:
                    xpowers[i] = F.power(x, i)
                coeffs[j] = F.add[coeffs[j]][F.mul[a][xpowers[i]]]
            for j, a in enumerate(coeffs):
                for l in range(m-k):
                    values[k+l] = F.add[values[k+l]][F.mul[a][powers[j][l]]]
        check(not any(values), "nonzero local jet")
    return points


def check_norm_jets(F, norm, points, m):
    """Consume (X-x)^m per point. Repeated abscissae cost another m each."""
    residual = norm.copy()
    add, mul = F.add, F.mul
    for x, _ in points:
        row = mul[x]
        for _ in range(m):
            check(len(residual) > 1, "exhausted norm")
            carry = residual.pop()
            for i in range(len(residual)-1, -1, -1):
                residual[i], carry = carry, add[residual[i]][row[carry]]
            check(carry == 0, "norm multiplicity")


def inspect_witness(C, m, terms):
    F = C.F
    check(type(terms) is list and 0 < len(terms) <= 4097, "term count")
    pole = -1
    for row in terms:
        check(type(row) is list and len(row) == 5, "term shape")
        i, j, u, v, a = row
        check(0 <= i and 0 <= u and 0 <= j < C.h and 0 <= v < C.h, "basis")
        check(C.h*i + C.d*j < F.q and 0 < a < F.q, "low weight or coefficient")
        w = C.weight(row[:4])
        check(pole < w <= 4096, "pole collision or range")
        pole = w
    check(terms[-1][-1] == 1, "leading coefficient")
    phi = C.auxiliary(terms)
    order, norm = C.norm(phi)
    degree = len(norm)-1
    check(degree + order == pole, "norm degree")
    base = 1 + int(bool(C.c))
    points = local_check(C, phi, m)
    check_norm_jets(F, norm, points, m)
    actual = base + len(points)
    upper = base + degree//m
    check(actual <= upper, "multiplicity bound")
    total = max(i+j + F.q*(u+v) for i, j, u, v, _ in terms)
    return dict(total=total, pole=pole, order=order, norm=norm, degree=degree,
                actual=actual, upper=upper)


def magnitude(a):
    """Return (A,B) for twice the squared Fourier magnitude, A+B sqrt(5)."""
    p = len(a)
    if p in (2, 3):
        pairs = sum((a[i]-a[j])**2 for i in range(p) for j in range(i))
        return 2*pairs//(p-1), 0
    c0, c1, c2 = (sum(x*a[(i+j) % 5] for i, x in enumerate(a)) for j in range(3))
    return 2*c0 - c1 - c2, c1 - c2


def positive(a, b):
    """Sign test in the real embedding of Q(sqrt(5))."""
    if b == 0:
        return a > 0
    if b < 0:
        return a > 0 and a*a > 5*b*b
    return a >= 0 or 5*b*b > a*a


def character_bounds(data):
    """Maximise on the box of trace counts intersected with their sum constraint."""
    if data["family"] == "quad":
        return []
    p, base = data["p"], data["base"]
    size = p**len(data["modulus"]) - int(bool(data["c"]))
    a = [(t["actual"]-base)//p for t in data["twists"]]
    hi = [min(size, (t["upper"]-base)//p) for t in data["twists"]]
    lo = [max(0, size-sum(hi)+b) for b in hi]
    A, B = magnitude(a)
    C, D = 0, 0
    for free in range(p):
        for fixed in product(*[(lo[i], hi[i]) for i in range(p) if i != free]):
            left = size - sum(fixed)
            if lo[free] <= left <= hi[free]:
                x, y = magnitude(fixed[:free] + (left,) + fixed[free:])
                if positive(x-C, y-D):
                    C, D = x, y
    check(not positive(A-C, B-D), "character bound")
    return [A, B, C, D] if p == 5 else [A//2, C//2]


def finish(data):
    """Derive lower bounds solely from the other upper bounds."""
    q, g = data["p"]**len(data["modulus"]), data["genus"]
    weil = q + 1 + isqrt(4*g*g*q)
    twists = data["twists"]
    total = len(twists)*(q+1)
    check(sum(t["actual"] for t in twists) == total, "incomplete twist family")
    deficit = total - sum(t["upper"] for t in twists)
    for t in twists:
        lower = deficit + t["upper"]
        if data["family"] == "as":
            p, base = data["p"], data["base"]
            size = q - int(bool(data["c"]))
            others = sum(min(size, (u["upper"]-base)//p) for u in twists if u is not t)
            lower = base + p*max(0, size-others)
        t.update(lower=lower, weil=weil, gap=t["upper"]-t["actual"],
                 delta=t["upper"]-weil)
    data["additive2"] = character_bounds(data)


def validate_model(record):
    check(record["kind"] == "curve" and record["family"] in ("quad", "as"), "curve family")
    p, modulus = record["p"], record["modulus"]
    check(type(modulus) is list, "field polynomial")
    F = field(p, tuple(modulus))
    quad = record["family"] == "quad"
    h = 2 if quad else p
    check((quad and p > 2) or (not quad and p in (2, 3, 5)), "unsupported cover")
    f, c, m = record["f"], record["c"], record["m"]
    check(type(f) is list and 2 <= len(f) <= 8 and f[-1] != 0, "polynomial degree")
    check(all(0 <= a < F.q for a in [*f, c]) and 1 <= m <= min(64, F.q), "parameter")
    d = len(f)-1
    check(gcd(d, h) == 1 and (not c or d == 1), "pole order")
    if quad:
        check(d >= 3 and c == 0, "quadratic model")
        a = Poly(F, {(i, 0): b for i, b in enumerate(f)})
        b = a.hasse(1)
        while b.data:
            a, b = b, a.remainder(b)
        check(max(a.data)[0] == 0, "singular model")
    check(record["genus"] == (h-1 if c else (h-1)*(d-1)//2), "genus")
    check(record["base"] == 1+int(bool(c)), "pole fibres")
    return F, h


def verify(record):
    check(set(record) == set("kind family p modulus f c m genus base twists additive2".split()),
          "curve schema")
    F, h = validate_model(record)
    p, m, quad = F.p, record["m"], record["family"] == "quad"
    twists = record["twists"]
    check(type(twists) is list and len(twists) == h, "twist count")
    expected = {**record, "twists": []}
    for t, witness in enumerate(twists):
        factor, shift = witness["factor"], witness["shift"]
        check(0 < factor < F.q and 0 <= shift < F.q, "twist residue")
        if quad:
            check(not shift and (factor == 1 if not t else F.power(factor, (F.q-1)//2) == p-1),
                  "quadratic twist")
        else:
            check(factor == 1 and F.trace(shift) == t and (t or not shift), "trace twist")
        C = Curve(record, factor, shift)
        info = inspect_witness(C, m, witness["terms"])
        expected["twists"].append(dict(factor=factor, shift=shift, terms=witness["terms"], **info))
    finish(expected)
    check(record == expected, "incorrect norm, bound or count")
