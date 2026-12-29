"""Exact rank and full torsion certificates. See CURVES.md for proofs."""
from dataclasses import dataclass
from fractions import Fraction
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rational(v):
    if type(v) is int:
        return Fraction(v)
    require(type(v) is str and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", v),
            "expected integer or rational")
    return Fraction(v)


@dataclass(frozen=True)
class Quad:
    a: Fraction
    b: Fraction
    d: int

    def lift(self, z):
        if isinstance(z, Quad):
            require(self.d == z.d, "mixed fields")
            return z
        return Quad(Fraction(z), Fraction(0), self.d)

    def __neg__(self):
        return Quad(-self.a, -self.b, self.d)

    def __add__(self, z):
        z = self.lift(z)
        return Quad(self.a + z.a, self.b + z.b, self.d)

    __radd__ = __add__

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return -self + z

    def __mul__(self, z):
        z = self.lift(z)
        return Quad(self.a*z.a + self.d*self.b*z.b, self.a*z.b + self.b*z.a, self.d)

    __rmul__ = __mul__

    def __truediv__(self, z):
        z = self.lift(z)
        norm = z.a*z.a - self.d*z.b*z.b
        require(norm, "zero denominator")
        return self * Quad(z.a/norm, -z.b/norm, self.d)

    def __rtruediv__(self, z):
        return self.lift(z) / self

    def __bool__(self):
        return bool(self.a or self.b)

    def reduce(self, p, s):
        def red(q):
            return q.numerator * pow(q.denominator, -1, p) % p
        return (red(self.a) + red(self.b)*s) % p


def field(z, d):
    if type(z) is list:
        require(len(z) == 2, "bad quadratic pair")
        return Quad(rational(z[0]), rational(z[1]), d)
    return Quad(rational(z), Fraction(0), d)


def discriminant(coeffs):
    a, b, c, f, g = coeffs
    u, v, w = a*a+4*b, a*c+2*f, c*c+4*g
    z = a*a*g + 4*b*g - a*c*f + b*c*c - f*f
    return -u*u*z - 8*v*v*v - 27*w*w + 9*u*v*w


def on_curve(A, P):
    a, b, c, f, g = A
    x, y = P
    return y*(y+a*x+c) == x*(x*(x+b)+f)+g


def add(A, P, Q, p=None):
    """Chord or tangent on long Weierstrass form. None denotes infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    a, b, c, f, _ = A
    x, y = P
    u, v = Q
    if x == u:
        if y != v:
            return None
        num, den = 3*x*x+2*b*x+f-a*y, 2*y+a*x+c
        if not (den if p is None else den % p):
            return None
    else:
        num, den = v-y, u-x
    slope = num/den if p is None else (num * pow(den, -1, p)) % p
    X = slope*(slope+a) - b - x - u
    Y = slope*(x-X) - y - a*X - c
    return (X, Y) if p is None else (X % p, Y % p)


def mul(A, k, P, p=None):
    Q = None
    while k:
        if k % 2:
            Q = add(A, P, Q, p)
        k //= 2
        if k:
            P = add(A, P, P, p)
    return Q


def primes(n):
    for k in range(2, n+1):
        if all(k % t for t in range(2, isqrt(k)+1)):
            yield k


def parse(row):
    d = row["d"]
    require(type(d) is int and (d < 0 or isqrt(d)**2 != d), "not a quadratic field")
    require(len(row["a"]) == 5, "need five coefficients")
    A = tuple(field(x, d) for x in row["a"])
    require(discriminant(A), "singular curve")

    def point(pair):
        require(type(pair) is list and len(pair) == 2, "bad point")
        P = tuple(field(x, d) for x in pair)
        require(on_curve(A, P), "point off curve")
        return P
    return A, list(map(point, row["torsion"])), list(map(point, row["points"]))


def check_torsion(A, torsion, orders):
    require(len(orders) == len(torsion) <= 2, "generator count")
    require(all(type(n) is int and 2 <= n <= 18 for n in orders), "invalid order")
    require(len(orders) < 2 or orders[1] % orders[0] == 0, "invariant factors")
    groups = []
    for T, n in zip(torsion, orders):
        require(mul(A, n, T) is None, "order does not divide claim")
        for q in primes(n):
            if n % q == 0:
                require(mul(A, n//q, T) is not None, "proper divisor order")
        cycle = [None]
        for _ in range(1, n):
            cycle.append(add(A, cycle[-1], T))
        groups.append(cycle)
    if len(groups) == 2:
        require(len({add(A, P, Q) for P in groups[0] for Q in groups[1]}) == prod(orders),
                "torsion generators dependent")


def local_orders(A, points, limit):
    """Generate good split reductions. Skip primes with non-integral coordinates."""
    D = discriminant(A)
    denoms = [z for P in points for z in P] + list(A)
    for p in primes(limit):
        if p < 5 or not A[0].d % p:
            continue
        if any(z.a.denominator % p == 0 or z.b.denominator % p == 0 for z in denoms):
            continue
        roots = [s for s in range(1, p) if (s*s-A[0].d) % p == 0]
        if not roots:
            continue
        solutions = [0]*p
        for y in range(p):
            solutions[y*y % p] += 1
        for s in roots:
            if not D.reduce(p, s):
                continue
            B = tuple(z.reduce(p, s) for z in A)
            a, b, c, f, g = B
            order = 1 + sum(solutions[((a*x+c)**2 + 4*(x*(x*(x+b)+f)+g)) % p]
                            for x in range(p))
            reductions = [tuple(z.reduce(p, s) for z in P) for P in points]
            yield p, s, order, B, reductions


def add_row(basis, row, q):
    """Incremental row echelon form over F_q."""
    for i in sorted(basis):
        if row[i]:
            row = [(a-row[i]*b) % q for a, b in zip(row, basis[i])]
    for i, v in enumerate(row):
        if v:
            basis[i] = [a*pow(v, -1, q) % q for a in row]
            return True
    return False


def projected_row(B, points, p, n, q):
    # Use q || n so q-torsion here is a line. Test against all q elements.
    if n % q or n % (q*q) == 0:
        return None
    images = [mul(B, n//q, P, p) for P in points]
    T = next((P for P in images if P is not None), None)
    if T is None:
        return None
    line = {mul(B, j, T, p): j for j in range(q)}
    require(len(line) == q and all(P in line for P in images), "bad projection")
    return [line[P] for P in images]


def independent_indices(row, ell=5, limit=1000):
    """Search helper. Returns a subset, possibly empty on inconclusive tests."""
    A, _, points = parse(row)
    require(ell in primes(ell) and prod(row['orders']) % ell, "bad auxiliary prime")
    basis = {}
    for p, _, n, B, reduced in local_orders(A, points, limit):
        v = projected_row(B, reduced, p, n, ell)
        if v:
            add_row(basis, v, ell)
            if len(basis) == len(points):
                break
    return sorted(basis)


def primary(n, p):
    value = 1
    while n % p == 0:
        n //= p
        value *= p
    return value


def verify_curve(row):
    """Prove torsion equality and a rank lower bound. Failure raises ValueError."""
    A, torsion, points = parse(row)
    orders = row["orders"]
    check_torsion(A, torsion, orders)
    require(type(row['rank']) is int and row['rank'] == len(points), "wrong rank claim")
    size = prod(orders)
    qs = [q for q in (2, 3, 5, 7, 11, 13) if size % q]
    bases = {q: {} for q in qs}
    records = {q: [] for q in qs}
    bound, first = None, None
    upper_evidence = []
    for p, s, n, B, reduced in local_orders(A, points, 2000):
        before = bound
        if first is None:
            first = p, n
            upper_evidence.append([p, s, n])
        elif bound is None:
            r, m = first
            if r != p:
                bound = gcd(m//primary(m, p), n//primary(n, r))*primary(m, p)*primary(n, r)
        else:
            part = primary(bound, p)
            bound = gcd(bound//part, n)*part
        if before != bound:
            upper_evidence.append([p, s, n])
            require(bound % size == 0, "inconsistent torsion reductions")
        for q in qs:
            if len(bases[q]) < len(points):
                v = projected_row(B, reduced, p, n, q)
                if v and add_row(bases[q], v, q):
                    records[q].append([p, s, n, v])
            if bound == size and len(bases[q]) == len(points):
                return {"id": row["id"], "orders": orders, "rank": len(points),
                        "torsion_reductions": upper_evidence, "ell": q,
                        "independence": records[q]}
    require(bound == size, f"torsion upper bound {bound} inconclusive")
    raise ValueError("independence not certified")


if __name__ == "__main__":
    import sys
    for path in sys.argv[1:] or [Path(__file__).with_name("curves.json")]:
        for witness in json.loads(Path(path).read_text(encoding="utf-8")):
            print(json.dumps(verify_curve(witness), sort_keys=True))
