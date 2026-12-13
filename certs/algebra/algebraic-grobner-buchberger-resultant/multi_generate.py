"""Generate sparse Buchberger certificates over Q[x,y,z]."""

from collections import deque
from fractions import Fraction
from itertools import combinations, permutations


ORDERS = {
    "lex": lambda m: m,
    "grlex": lambda m: (sum(m), m),
    "grevlex": lambda m: (sum(m), -m[2], -m[1], -m[0]),
}


class Poly:
    """Sparse polynomial with exponent triples as keys. Operations return fresh values."""

    def __init__(self, terms):
        self.terms = terms

    def __bool__(self):
        return bool(self.terms)

    def __eq__(self, other):
        return isinstance(other, Poly) and self.terms == other.terms

    def __add__(self, other):
        result = self.terms.copy()
        for m, c in polynomial(other).terms.items():
            result[m] = result.get(m, 0) + c
            if not result[m]:
                del result[m]
        return Poly(result)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        right = polynomial(other)
        result = {}
        for (a, b, c), u in self.terms.items():
            for (d, e, f), v in right.terms.items():
                m = a + d, b + e, c + f
                result[m] = result.get(m, 0) + u * v
        return Poly({m: c for m, c in result.items() if c})

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return self * (Fraction(1) / scalar)

    def __pow__(self, n):
        if type(n) is not int or n < 0:
            raise ValueError("nonnegative integer exponent required")
        power = polynomial(1)
        for _ in range(n):
            power *= self
        return power

    def lead(self, order):
        return max(self.terms, key=order)

    def encode(self):
        return [[*m, c.numerator, c.denominator]
                for m, c in sorted(self.terms.items(), reverse=True)]


def term(m, c=1):
    return Poly({m: Fraction(c)} if c else {})


def polynomial(value):
    return value if isinstance(value, Poly) else term((0, 0, 0), value)


x, y, z = term((1, 0, 0)), term((0, 1, 0)), term((0, 0, 1))


def divides(m, n):
    return m[0] <= n[0] and m[1] <= n[1] and m[2] <= n[2]


def factor(m, c, divisor, lm):
    """Divide c*x^m by the leading term of divisor, given lm | m."""
    return term(tuple(a - b for a, b in zip(m, lm)), c / divisor.terms[lm])


def divide(f, divisors, order):
    """Ordered division with a full quotient vector and irreducible remainder."""
    heads = [g.lead(order) for g in divisors]
    quotient = [polynomial(0) for _ in divisors]
    remainder = polynomial(0)
    while f:
        m = f.lead(order)
        c = f.terms[m]
        for i, lm in enumerate(heads):
            if divides(lm, m):
                q = factor(m, c, divisors[i], lm)
                quotient[i] += q
                f -= q * divisors[i]
                break
        else:
            t = term(m, c)
            remainder += t
            f -= t
    return quotient, remainder


def s_pair(f, g, order):
    a, b = f.lead(order), g.lead(order)
    lcm = tuple(map(max, a, b))
    u, v = factor(lcm, 1, f, a), factor(lcm, 1, g, b)
    return u * f - v * g, u, v


def combine(q, polys):
    return sum((u * f for u, f in zip(q, polys) if u), polynomial(0))


def reduce_row(f, row, basis, lifts, order):
    """Maintain f = row * inputs while reducing f and normalizing to monic."""
    q, r = divide(f, basis, order)
    if not r:
        return None
    lc = r.terms[r.lead(order)]
    for u, lift in zip(q, lifts):
        if u:
            row = [a - u * b for a, b in zip(row, lift)]
    return r / lc, [a / lc for a in row]


def buchberger(inputs, order):
    basis, lifts, queue = [], [], deque()

    def insert(f, row):
        result = reduce_row(f, row, basis, lifts, order)
        if result:
            r, lift = result
            k = len(basis)
            queue.extend((i, k) for i in range(k))
            basis.append(r)
            lifts.append(lift)

    for i, f in enumerate(inputs):
        insert(f, [polynomial(int(i == j)) for j in range(len(inputs))])
    while queue:
        i, j = queue.popleft()
        s, u, v = s_pair(basis[i], basis[j], order)
        insert(s, [u * a - v * b for a, b in zip(lifts[i], lifts[j])])

    # Keep one generator for each minimal leading monomial. Distinct heads
    # follow from insertion by a full normal form against all previous rows.
    heads = [f.lead(order) for f in basis]
    minimal = [i for i, m in enumerate(heads)
               if not any(i != j and divides(n, m) for j, n in enumerate(heads))]
    minimal.sort(key=lambda i: order(heads[i]), reverse=True)
    reduced, transform = [], []
    for i in minimal:
        others = [j for j in minimal if j != i]
        g, lift = reduce_row(basis[i], lifts[i], [basis[j] for j in others],
                             [lifts[j] for j in others], order)
        reduced.append(g)
        transform.append(lift)
    return reduced, transform


def families():
    """Each optional quotient vector specifies an ambiguous member of the ideal."""
    yield "circle", [y**2 + z**2 - 5, y*z - 2], None
    yield "twisted_curve", [y - x**2, z - x**3], None
    yield "twisted", [y - x**2, z - x**3, x + y + z - 1], None
    yield "viviani", [x**2 + y**2 + z**2 - 4, x**2 + y**2 - 2*x, y - x], None
    # Fixed platform orientation. The planar offsets are base anchor minus
    # platform anchor, and d is the squared length of the corresponding leg.
    legs = [(0, 0, 18), (1, 0, 15), (0, 1, 13), (2, 1, 9), (2, 0, 14), (1, 2, 7)]
    yield "stewart", [(x - a)**2 + (y - b)**2 + z**2 - d for a, b, d in legs], None
    yield "ambiguity", [x**2*y - 1, x*y**2 - x], [polynomial(0), x]
    yield "ambiguity_pair", [x*y - z, x*z - y], [2*z, -y]
    yield "blowup", [x**2 - 2, y**2 - 3, z**2 + x + y - 5], None
    yield "blowup_scaled", [x**2 - 3, y**2 - 2, z**2 - 2*x - 3*y - 1], None
    yield "unit_chain", [x*y - 1, y*z - 1, x - z - 1], None
    yield "unit_sum", [x**2 + y**2 - 1, x + y - 1, x*y - 1], None
    yield "rational", [x**2/2 - y/3 + Fraction(1, 5), x*y/3 - z/7], None


def encoded(polys):
    return [f.encode() for f in polys]


def certificate(name, inputs, witness, ordering):
    order = ORDERS[ordering]
    basis, lifts = buchberger(inputs, order)
    for g, row in zip(basis, lifts):
        if combine(row, inputs) != g:
            raise ValueError("incorrect transformation")

    def coordinates(f):
        q, r = divide(f, basis, order)
        if r or combine(q, basis) != f:
            raise ValueError("failed ideal membership")
        return encoded(q)

    backward = [coordinates(f) for f in inputs]
    pairs = []
    for i, j in combinations(range(len(basis)), 2):
        s, _, _ = s_pair(basis[i], basis[j], order)
        pairs.append({"i": i, "j": j, "s": s.encode(), "q": coordinates(s)})

    ambiguity = None
    h = (x + z) * inputs[0] - (y + 1) * inputs[-1]
    if witness is not None:
        h = combine(witness, inputs)
        rs = [divide(h, gs, order)[1] for gs in (inputs, inputs[::-1])]
        if not rs[0] or rs[0] == rs[1]:
            raise ValueError("missing division ambiguity")
        ambiguity = {"h": h.encode(), "q": encoded(witness), "remainders": encoded(rs)}

    probes = []
    for f in (h, x**3 + 2*x*y*z - 3*y**2 + z + 7,
              x**2*y/3 - y*z**2/5 + z**3/7 + x/11 - Fraction(1, 13)):
        r = divide(f, basis, order)[1]
        if f == h and r:
            raise ValueError("ideal member has nonzero remainder")
        for divisors in permutations(basis):
            if divide(f, divisors, order)[1] != r:
                raise ValueError("inconsistent normal forms")
        probes.append({"f": f.encode(), "r": r.encode()})

    eliminant = None
    if ordering == "lex" and name in ("circle", "twisted_curve", "twisted", "viviani", "stewart"):
        section = [g for g in basis if all(a == b == 0 for a, b, _ in g.terms)]
        if len(section) > 1:
            raise ValueError("univariate section is not reduced")
        eliminant = section[0].encode() if section else []

    return {
        "id": f"{name}/{ordering}", "family": name, "order": ordering,
        "inputs": encoded(inputs), "basis": encoded(basis),
        "forward": [encoded(row) for row in lifts], "backward": backward,
        "pairs": pairs, "probes": probes,
        "degree": max(sum(m) for g in basis for m in g.terms),
        "bits": max(max(abs(c.numerator).bit_length(), c.denominator.bit_length())
                    for g in basis for c in g.terms.values()),
        "eliminant": eliminant, "ambiguity": ambiguity,
    }


def rows():
    for name, inputs, witness in families():
        for ordering in ORDERS:
            yield certificate(name, inputs, witness, ordering)
