"""Independent integer and rational checks for the jet and threshold estimates."""
import ast
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial
from pathlib import Path


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


class Ring:
    """Kronecker substitution with an extra most significant weight digit."""

    def __init__(self, p, length, limit):
        self.p = p
        self.limit = limit
        self.radix = limit + 2
        self.stride = self.radix ** length
        self.keys = [self.stride*p**j + self.radix**j for j in range(length)]
        self.stop = self.stride * (limit+1)

    def monomials(self):
        keys = [0]
        for x in self.keys:
            keys = [y + n*x for y in keys
                    for n in range(1+(self.stop-1-y)//x)]
        return sorted(keys)

    def product(self, a, b):
        out = {}
        for i in a:
            for j in b:
                if i+j < self.stop:
                    out[i+j] = out.get(i+j, 0) + a[i]*b[j]
        return {k: v for k, v in out.items() if v}

    def ghosts(self, center):
        # Ghost recursion over the integers. Advance all lower powers together.
        prior, result = [], []
        for digit, x in enumerate(self.keys):
            ghost = {0: center}
            for j in range(digit+1):
                key = self.keys[j]*self.p**(digit-j)
                if key < self.stop:
                    ghost[key] = self.p**j
            for j, poly in enumerate(prior):
                power = poly
                for _ in range(self.p-1):
                    power = self.product(power, poly)
                prior[j] = power
                for key, value in power.items():
                    ghost[key] = ghost.get(key, 0) - value*self.p**j
            divisor = self.p**digit
            require(all(v % divisor == 0 for v in ghost.values()), "integer ghost")
            prior.append({k: v//divisor for k, v in ghost.items() if v})
            result.append({k: v % self.p for k, v in prior[-1].items() if v % self.p})
        return result

    def coordinates(self, key):
        return [(key//self.radix**j) % self.radix for j in range(len(self.keys))]

    def rows(self, center, domain, allow):
        """Transpose while generating the matrix, caching lower monomials."""
        images = self.ghosts(center)
        table = {0: {0: 1}}
        rows = {}
        for column, mon in enumerate(domain):
            if mon:
                j = next(i for i, a in enumerate(self.coordinates(mon)) if a)
                image = self.product(table[mon-self.keys[j]], images[j])
                table[mon] = {k: v % self.p for k, v in image.items() if v % self.p}
            for key, coeff in table[mon].items():
                if allow(key):
                    rows.setdefault(key, {})[column] = coeff
        return rows.values()


def reduce_rows(p, rows, pivots):
    # Each residue has a bitmap of its positions, including an infinite
    # zero tail. Subtract a multiple of a normalized pivot by set operations.
    for row in rows:
        bits = [0]*p
        for j, a in row.items():
            bits[a] |= 1 << j
        bits[0] = ~sum(bits[1:])
        while bits[0] != -1:
            j = (~bits[0]).bit_length()-1
            lead = next(i for i in range(1, p) if bits[i] & (1 << j))
            if j not in pivots:
                pivots[j] = [bits[i*lead % p] for i in range(p)]
                break
            rhs = pivots[j]
            new = [0]*p
            for k, mask in enumerate(rhs):
                if mask:
                    for i, value in enumerate(bits):
                        new[(i-k*lead) % p] |= value & mask
            bits = new
    return len(pivots)


def grid(p, length, g, degree, expected=None):
    ring = Ring(p, length, degree)
    domain = ring.monomials()
    h = sum(k < g*ring.stride for k in domain)
    pivots = {}
    ranks = []
    for center in range(p):
        rows = ring.rows(center, domain, lambda k: k < g*ring.stride)
        ranks.append(reduce_rows(p, rows, pivots))
        if degree+1 >= g*(center+1):
            require(ranks[-1] == (center+1)*h, "separated jets")
    outside = [k for k in domain if k % ring.radix == 0]
    wr = reduce_rows(p, ring.rows(1, outside, lambda k: k % ring.radix == 0), {})
    require(wr == len(outside), "outside determinant")
    if expected is not None:
        require(tuple(ranks) == expected, (p, length, g, degree))
    print("jets", p, length-1, g, degree, len(domain), h, ranks, wr)
    return ranks


def constraints(p, degree, keep, forbid):
    ring = Ring(p, 2, degree)
    domain = [k for k in ring.monomials() if keep(*ring.coordinates(k))]
    pivots = {}
    for a in (0, 1):
        reduce_rows(p, ring.rows(a, domain, lambda k: forbid(*ring.coordinates(k))), pivots)
    return len(domain), len(pivots)


def ranks():
    tests = {
        2: [(2, 4), (6, 12), (6, 10), (6, 12), (26, 52)],
        3: [(3, 6, 9), (9, 18, 27), (18, 23, 23), (18, 36, 54), (15, 30, 45)],
        5: [(5, 10, 15, 18, 18), (15, 30, 45, 55, 55), (75, 82, 82, 82, 82),
            (75, 150, 225, 300, 368), (11, 22, 33, 38, 38)],
        7: [(7, 14, 21, 24, 24, 24, 24), (21, 42, 63, 75, 75, 75, 75),
            (196, 205, 205, 205, 205, 205, 205), (196, 392, 588, 784, 955, 955, 955),
            (9, 18, 27, 30, 30, 30, 30)]
    }
    pole_ranks = {2: [0, 1, 0, 1], 3: [4, 5, 10, 11],
                  5: [7, 9, 18, 25], 7: [9, 13, 24, 37]}
    for p, answers in tests.items():
        cases = [(2, p, 2*p), (2, 2*p, 4*p), (3, p*p, p*p), (3, p*p, 2*p*p), (5, 8, 16)]
        for case, answer in zip(cases, answers, strict=True):
            grid(p, *case, answer)
        results = []
        for d in (1, 2):
            for m in (d, d+1):
                def bad(x, y):
                    return any(k*(x+p*y) + p*(d-min(k*d, k*m)) < p*y
                               for k in range(1-p, p) if k)
                size, rank = constraints(p, m*p, lambda x, y: True, bad)
                results.append(rank)
                print("poles", p, d, m, size, rank)
        require(results == pole_ranks[p], "pole ranks")
    for p in (3, 5, 7, 11, 13):
        for t in range(2*p-2, 2*p+1):
            r = grid(p, 2, p, t)
            require(r[2] == p+t, "triple")
            if p >= 5 and t == 2*p-1:
                require(r[3] == 3*p, "fourth centre")
    for g in range(1, 37):
        for cap, t in [(False, (4*g+2)//3), (True, (7*g+4)//5)]:
            for degree in (t-1, t):
                size, rank = constraints(2, degree, lambda x, y: not cap or x+4*y <= degree+g,
                                         lambda x, y: x+2*y < g)
                require((size > rank) == (degree == t), (g, degree, cap))
    print("binary thresholds checked through order 36")


# Outward bounds. All input arguments of Q are integers or rationals.
SCALE = 10**16


def box(lo, hi):
    require(lo <= hi, "empty interval")
    return Q(lo*SCALE//1, SCALE), Q(-(-hi*SCALE//1), SCALE)


def add(*terms):
    return box(sum(a for a, _ in terms), sum(b for _, b in terms))


def scale(k, x):
    return box(*sorted((k*x[0], k*x[1])))


def mul(x, y):
    products = [a*b for a in x for b in y]
    return box(min(products), max(products))


def power(x, n):
    require(x[0] >= 0 and n >= 0, "positive power")
    return box(x[0]**n, x[1]**n)


def alternating(terms):
    """Last two consecutive partial sums, with a decreasing alternating tail."""
    a = add(*terms[:-1])
    b = add(a, terms[-1])
    return min(a[0], b[0]), max(a[1], b[1])


def negative_exp(x):
    require(0 <= x[0] <= x[1] <= 5, "exponential range")
    return alternating([scale(Q((-1)**j, factorial(j)), power(x, j))
                        for j in range(43)])


def ein(x):
    require(0 <= x[0] <= x[1] <= 1, "entire exponential integral")
    return alternating([scale(Q((-1)**(j+1), j*factorial(j)), power(x, j))
                        for j in range(1, 11)])


def constants():
    log = sum(Q(2, n*3**n) for n in range(1, 42, 2))
    bounds = box(log, log + Q(9, 4*43*3**43))
    h = sum(Q(1, i) for i in range(1, 4097))
    gamma = box(h-12*bounds[1]-Q(1, 8192), h-12*bounds[0]-Q(1, 8194))
    require(Q(577190, 10**6) < gamma[0] < gamma[1] < Q(578, 1000), "Euler constant")
    return bounds, gamma


LOG, GAMMA = constants()


@cache
def static_charge(d, w):
    z = negative_exp(scale(w, LOG))
    a = negative_exp(scale(d+2*w, LOG))
    total = (0, 0)
    for k in range(2, 121):
        total = add(total, scale(Q(1, k), ein(a)))
        a = mul(a, z)
    return box(total[0], total[1]+a[1]/(121*(1-z[1])))


def projective(d, w, c, varying=False):
    # Natural logarithm units. b is the exponential of minus the strip width.
    x = scale(d+w, LOG)
    t = scale(c-2*w, LOG)
    q, b = negative_exp(x), negative_exp(t)
    v = mul(q, b)

    @cache
    def integral(n):
        return t if n == 0 else scale(Q(1, n), add((1, 1), scale(-1, power(b, n))))

    terms = []
    for j in range(11):
        terms.append(add(*(scale(Q((-1)**j*comb(j, i), factorial(j)),
                                 mul(mul(power(q, max(i, j-i)), power(v, min(i, j-i))),
                                     integral(abs(j-2*i)))) for i in range(j+1))))
    inside = alternating(terms)
    expq = negative_exp(q)
    h = add(x, scale(-1, GAMMA), ein(q))
    terms = [h]
    for j in range(1, 7):
        h = scale(Q(1, j), add(expq, scale(-1, mul(q, h))))
        terms.append(scale(Q((-1)**j, factorial(j)), mul(power(v, j), h)))
    below = alternating(terms)
    if not varying:
        pole = mul(negative_exp(v), static_charge(d, w))
    else:
        # Integrate quadratic retention and cubic tail exactly on the strip.
        z = negative_exp(scale(w, LOG))
        total = (0, 0)
        for k in range(2, 41):
            a = mul(q, power(z, k-1))
            total = add(total, *(scale(Q((-1)**(j+i+1), factorial(j)*factorial(i)),
                                       mul(mul(power(a, j), power(v, i)), integral(j*k-i)))
                                 for j in range(1, 4) for i in range(3)))
        tail = mul(q, power(z, 40))[1]/(41*(1-z[1]))
        pole = box(total[0], total[1]+tail)
        require(inside[0] >= Q(1849545, 10**6) and below[1] <= Q(1271782, 10**6)
                and pole[1] <= Q(192371, 10**6), "three rational bounds")
    return add(inside, scale(-1, below), scale(-3, pole))


def budgets():
    old = Q(9999, 3200)+Q(7067+1543, 100000)-Q(185985+3*28011, 100000)-Q(2*1019, 4000)
    require(old == Q(443, 400000), "old margin")
    for d, w in [(Q(69, 32), Q(9, 32)), (Q(43, 20), Q(7, 25))]:
        for c in (11775, 11776, 11779, 11799):
            lo, hi = projective(d, w, Q(c, 3200))
            require(hi < 0 if c < 11776 else lo > 0, "constant retention")
            print("constant", d, w, c, lo, hi)
        left, right = Q(11775, 3200), Q(11776, 3200)
        for _ in range(11):
            mid = (left+right)/2
            lo, hi = projective(d, w, mid)
            if hi < 0:
                left = mid
            elif lo > 0:
                right = mid
            else:
                break
        print("slope bracket", d, w, 2*left, 2*right)
    gap = projective(Q(43, 20), Q(7, 25), Q(11733, 3200), True)
    require(gap[0] > Q(5, 8192), "finite reserve")
    require(Q(11733, 1600) < Q(22, 3) < Q(11799, 1600), "slope")
    print("varying retention certificate", gap, "reserve", Q(5, 8192))
    affine_mean = Q(57, 100)/LOG[1]-1/(64*LOG[0])-Q(2, 256)
    cost = Q(5, 10000)+Q(2, 5)/LOG[0]+(7-Q(1580, 694))/4
    require(affine_mean > Q(79, 100) and cost < 1+affine_mean, "affine")
    require(2*79**3 < 100**3 and 125 < 2**7, "affine logarithms")
    print("affine slack", 1+affine_mean-cost)


def envelope():
    cells = []
    ends = [0, 10, 20, 30, 50, 100]
    for i in range(22, 80):
        z = Q(i, 80)
        a = 1 + sum(Q((30000*z**j/(j+1))//1, 10000) for j in range(1, 24))
        b = max(0, Q(((2-(Q(243, 100)+2*z)/(Q(1131, 100)*z*z))*10000)//1, 10000))
        for low, high in zip(ends, ends[1:]):
            l, r = Q(low, 100), Q(high, 100)
            c = a+b-(a+2*b)*(l+r)/4
            o = (a+2*b)*l*r/4
            score = c*(1+o+o*o/2)/Q(i+1, 80)**2
            require(c > 0 and score > Q(656*11795, 10**6), "cell lower bound")
            cells.append((score*10000//1, i, low, high))
    require(min(cells) == (77456, 64, 20, 30), "minimax")
    require(Q(11795, 1000)**25 > 2**89 and Q(1131, 100)**2 < 128, "power guards")
    require(negative_exp((Q(422, 1000),)*2)[1] < Q(656, 1000), "exponential guard")
    print("constant retention envelope", len(cells), min(cells))


def retained_envelope():
    cells = []
    ends = [0, 10, 20, 30, 50, 70, 100]
    for i in range(22, 80):
        z = Q(i, 80)
        h = 1/(Q(1131, 100)*z*z)
        pole = sum((30000*z**j/(j+1))//1 for j in range(1, 24))
        b = max(0, Q(((2-(Q(243, 100)+2*z)*h)*10000)//1, 10000))
        for low, high in zip(ends, ends[1:]):
            l, r = Q(low, 100), Q(high, 100)
            if l >= z+Q(1, 80):
                continue
            eta = max(0, 1-(h*h+r*h*(1-h)**2)/(1-r/4))
            a = 1+Q((pole*eta)//1, 10000)
            slope = a+b-(a/4+b/2)*(l+r)
            intercept = (a/4+b/2)*l*r
            value = slope*(1+intercept+intercept**2/2)/(z+Q(1, 80))**2
            require(slope > 0 and value > Q(656*114, 10000), "retained cell")
            cells.append((value*10000//1, i, low, high))
    require(min(cells) == (74854, 63, 20, 30), "retained minimax")
    require(Q(114, 10)**100 > 2**351, "retained exponent")
    print("varying retention envelope", len(cells), min(cells))


def threshold(t, c, d):
    start = max(6 if c == 11799 else 13, 1+(c*(t+2)-d)//3200)
    candidates = []
    necessary = []
    for ell in range(start, start+10):
        m = 2**ell
        degree = 3200*ell+d
        gap = degree-c*(t+2)
        r = 1+(8*degree*(t+2)-1)//gap
        k = 1+((20*(r+m)+1)*r-1)//degree
        weight = 2*degree+c
        n = weight*k
        u = n.bit_length()
        b = 25*(15*r+18)*(m+1)*2**35
        y = (m+1)*u+1
        e = (b*y-1).bit_length()
        require(8*(t+2) <= r and n > 40*r*m and 2*m < n, "feasibility")
        require(max(256*(m+1), 15*r+18, k*degree*r+r+m,
                    k*(degree*r+(r+1)*weight)+r+m) <= 2**(4*u), "atlas degrees")
        require(4*u <= y and n+1 <= 2**u and b*y <= 2**e, "size")
        v = (40*r*m).bit_length()-1
        necessary.append((b*m*v//2).bit_length())
        stock_width = (2*(m+1)*n+1).bit_length()
        stock = (b*(1+(m+2)*stock_width)-1).bit_length()
        candidates.append((e, ell, r, k, u, stock))
    low = min(necessary)
    m = 2**(start+10)
    require(2**low <= 25*48*2**35*m*m*(start+16), "unbounded tail")
    print("threshold", c, t, *min(candidates), low)
    return min(candidates)[0], low


def thresholds():
    old = {0: (68, 67), 1: (77, 76), 2: (85, 84), 3: (93, 92), 5: (109, 108),
           11: (156, 155), 15: (187, 186), 41: (382, 381), 42: (389, 388)}
    for t, pair in old.items():
        require(threshold(t, 11799, 6900) == pair, ("original", t))
    for t, pair in [(2, (85, 84)), (5, (109, 108)), (42, (388, 387))]:
        require(threshold(t, 11733, 6880) == pair, ("refined", t))


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        require(not isinstance(node, ast.Assert), "unconditional checks only")
        if isinstance(node, ast.Constant):
            require(type(node.value) in (str, int, bool, type(None)), "literal")
    budgets()
    envelope()
    retained_envelope()
    thresholds()
    ranks()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
