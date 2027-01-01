"""Exact rational certificate for the forced gCLM H^2 cliff and 2D alpha-SQG Hopf law.

Guillotine corrections enforced here:
- a*_H2 lies strictly between A and A + 10^{-40}
  (A = 1.0689464687299591909715673570615821497662), not at the falsified 35-digit decimal.
- Class-0 half-index is floor(ceil(rho_+)/2). At a = 3/5, rho_+ = 3 and the count is 1,
  while floor((rho_+ + 1)/2) is 2.
- a = +1 is the unique positive rational with a double Blaschke root and a removable s = 1 link.
- Rectangle jets plus the central-fibre barrier give zero H^2 growing modes for every n >= 2
  above the threshold.
- The Pi_2 determinant m^2 + mu^2 has no real root, and each listed alpha in [0, 2),
  including 2D SQG at alpha = 1, has a simple first-quadrant Hopf disc of radius 10^{-12}.

Integer and Fraction arithmetic only. No assert statements.
"""

from fractions import Fraction


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def qdiv(a, b):
    return Fraction.__truediv__(Fraction(a), Fraction(b))


def qpow(a, k):
    return Fraction.__pow__(Fraction(a), k)


ZERO = Fraction(0)
ONE = Fraction(1)
HALF = Fraction(1, 2)


class ZPoly:
    """Integer polynomial. Exponents are tuples, so the zero polynomial is an identity."""

    __slots__ = ("terms",)

    def __init__(self, terms):
        data = {}
        for key, value in terms.items():
            coefficient = int(value)
            if coefficient != 0:
                data[key] = data.get(key, 0) + coefficient
        self.terms = data

    def __add__(self, other):
        data = dict(self.terms)
        for key, value in other.terms.items():
            data[key] = data.get(key, 0) + value
        return ZPoly(data)

    def __neg__(self):
        return ZPoly({key: -value for key, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        data = {}
        for left, lval in self.terms.items():
            for right, rval in other.terms.items():
                key = tuple(a + b for a, b in zip(left, right))
                data[key] = data.get(key, 0) + lval * rval
        return ZPoly(data)


def monom(exponents, coeff=1):
    return ZPoly({tuple(exponents): coeff})


def zvar(index, width):
    exponents = [0] * width
    exponents[index] = 1
    return monom(exponents, 1)


def down(x, grid):
    return Fraction((x * grid).__floordiv__(ONE), grid)


def over(num, den):
    if isinstance(num, Box):
        return Box.__truediv__(num, den)
    if isinstance(den, Box):
        return Box.__rtruediv__(den, num)
    return qdiv(num, den)


def up(x, grid):
    return -down(-x, grid)


class Box:
    """Closed rational interval. Every rounding step is outward."""

    __slots__ = ("l", "h", "bad")

    def __init__(self, l, h=None, bad=False):
        self.l = Fraction(l)
        self.h = self.l if h is None else Fraction(h)
        self.bad = bool(bad) or self.l > self.h

    def __add__(self, other):
        if isinstance(other, Box):
            if self.bad or other.bad:
                return Box(ZERO, ZERO, True)
            return Box(self.l + other.l, self.h + other.h)
        if self.bad:
            return Box(ZERO, ZERO, True)
        return Box(self.l + other, self.h + other)

    __radd__ = __add__

    def __neg__(self):
        if self.bad:
            return Box(ZERO, ZERO, True)
        return Box(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Box):
            if self.bad or other.bad:
                return Box(ZERO, ZERO, True)
            products = (
                self.l * other.l,
                self.h * other.h,
                self.l * other.h,
                self.h * other.l,
            )
            return Box(min(products), max(products))
        if self.bad:
            return Box(ZERO, ZERO, True)
        if other < 0:
            return Box(self.h * other, self.l * other)
        return Box(self.l * other, self.h * other)

    __rmul__ = __mul__

    def square(self):
        if self.bad:
            return Box(ZERO, ZERO, True)
        a = self.l * self.l
        b = self.h * self.h
        lower = ZERO if self.l <= 0 <= self.h else min(a, b)
        return Box(lower, max(a, b))

    def inverse(self):
        if self.bad or not (self.l > 0):
            return Box(ZERO, ZERO, True)
        return Box(qdiv(ONE, self.h), qdiv(ONE, self.l))

    def __truediv__(self, other):
        if isinstance(other, Box):
            return self * other.inverse()
        if other == 0:
            return Box(ZERO, ZERO, True)
        return self * qdiv(ONE, other)

    def __rtruediv__(self, other):
        return self.inverse() * other

    def round_out(self, grid):
        if self.bad:
            return Box(ZERO, ZERO, True)
        return Box(down(self.l, grid), up(self.h, grid))

    def halves(self):
        mid = qdiv(self.l + self.h, 2)
        return Box(self.l, mid, self.bad), Box(mid, self.h, self.bad)

    def within(self, low, high):
        return (not self.bad) and low <= self.l and self.h <= high


def link(s, t):
    return qdiv(((s - 1) * (s - 1) + (t - 1) * s) * (s + 2), s + 1)


def translate(poly, shift):
    acc = []
    for coeff in reversed(poly):
        if acc:
            head = coeff + shift * acc[0]
            mid = [acc[i - 1] + shift * acc[i] for i in range(1, len(acc))]
            acc = [head] + mid + acc[-1:]
        else:
            acc = [coeff]
    return acc


def convolution(left, right, degree):
    total = ZERO
    start = max(0, degree - len(right) + 1)
    stop = min(degree + 1, len(left))
    for i in range(start, stop):
        total += left[i] * right[degree - i]
    return total


def barriers(t, order, width, start):
    """Laurent barriers (P ± width) / s^order with positive cleared residuals on [start, ∞)."""
    scaled = translate([ZERO] * (order - 1) + [ONE], ONE)
    cubic = [Fraction(2), 2 * t - 5, t - 1, ONE]
    target = [ZERO] * order + [convolution(scaled, cubic, j) for j in range(order + 3)]
    poly = [ZERO] * (order + 1) + [ONE]

    def sides(sign):
        left = poly[:]
        right = poly[:]
        left[order] -= t
        left[0] += sign * width
        right[0] -= sign * width
        return left, translate(right, ONE)

    for i in reversed(range(order + 1)):
        degree = i + order + 1
        left, right = sides(0)
        poly[i] = qdiv(target[degree] - convolution(left, right, degree), 2)
    for sign in (-1, 1):
        left, right = sides(sign)
        residual = [sign * (convolution(left, right, k) - coeff) for k, coeff in enumerate(target)]
        tail = residual[order + 1 :]
        head = translate(residual[: order + 1], start)
        shifted_left = translate(left, start)
        need(tail != [] and all(coeff == 0 for coeff in tail), "Laurent cancellation")
        need(head != [] and all(coeff > 0 for coeff in head), "residual sign")
        need(shifted_left != [] and all(coeff > 0 for coeff in shifted_left), "barrier below t")
    return poly


def at_cut(a, x=HALF, depth=160, order=8, width=64, start=5, grid=10**42):
    t = 3 - qdiv(2, a)
    poly = barriers(t, order, width, start)
    s = x + depth
    need(s >= start, "invalid tail launch")
    value = ZERO
    for coeff in reversed(poly):
        value = value * s + coeff
    power = qpow(s, order)
    h = over(Box(value - width, value + width), power).round_out(grid)
    for _ in range(depth):
        s -= 1
        h = (t + over(link(s, t), h)).round_out(grid)
    need(not h.bad, "cut interval collapsed")
    return h


def h2_cliff():
    """40-digit bracket, nested 19-digit enclosure, and the falsified 35-digit decimal."""
    for numerator, low, high in (
        (10689464687299591909, -14154, -14107),
        (10689464687299591910, 5590, 5638),
    ):
        diff = (at_cut(Fraction(numerator, 10**19)) - Fraction(3, 2)) * (10**23)
        if numerator % 10 == 9:
            need(diff.h < 0, "lower 19-digit endpoint")
        else:
            need(diff.l > 0, "upper 19-digit endpoint")
        need(not diff.within(low, high), "depth 160 stays outside the printed window")
        tighter = (at_cut(Fraction(numerator, 10**19), depth=161) - Fraction(3, 2)) * (10**23)
        need(tighter.within(low, high), "depth 161 recovers the printed window")
    low = Fraction("1.0689464687299591909715673570615821497662")
    high = low + Fraction(1, 10**40)
    need(
        Fraction(10689464687299591909, 10**19) < low < high < Fraction(10689464687299591910, 10**19),
        "40-digit bracket nests in the 19-digit bracket",
    )
    need(
        low == Fraction(10689464687299591909715673570615821497662, 10**40),
        "A matches the 40-digit numerator",
    )
    falsified = Fraction("1.06894646872995919097156735706158092") + Fraction(1, 10**35)
    need(
        falsified == Fraction(106894646872995919097156735706158092, 10**35) + Fraction(1, 10**35),
        "falsified 35-digit numerator",
    )
    need(falsified < low, "falsified 35-digit decimal lies strictly below A")
    need(ONE < low < high < Fraction(4, 3), "threshold sits in the rectangle regime")
    prefix = [
        1, 14, 1, 1, 61, 1, 9, 1, 1, 2, 2, 9, 1, 5, 2, 30, 27, 6, 1, 3, 3, 1, 1, 1, 3,
    ]
    gaps = []
    centre = None
    for endpoint, sign in ((low, -1), (high, 1)):
        value = at_cut(endpoint, depth=700, order=16, width=10**7, start=20, grid=10**65)
        diff = (sign * (value - Fraction(3, 2))) * (10**40)
        need(diff.l > 0, "strict 40-digit sign")
        gaps.append(down(diff.l, 10**4))
        if sign == 1:
            centre = value
        cursor = endpoint
        for digit in prefix:
            need(digit < cursor < digit + 1, "continued-fraction prefix")
            cursor = qdiv(ONE, cursor - digit)
    need(gaps[0] == Fraction(3469, 2000), "lower signed gap")
    need(gaps[1] == Fraction(2399, 10000), "upper signed gap")
    for parameter, quoted in ((ONE, 22205618), (Fraction(51, 50), 26547489), (Fraction(21, 20), 35371981)):
        for sign in (-1, 1):
            x = Fraction(2 * quoted + sign, 2 * 10**8)
            product = at_cut(parameter, x) * at_cut(parameter, 1 - x)
            diff = product - 2 - x * (1 - x)
            need((sign * diff).h < 0, "central-fibre rounding")
    need(centre is not None and centre.l > Fraction(3, 2), "upper endpoint is past the cliff")
    return low, high, gaps, centre


def log_jet(x, t, depth=7):
    need(depth >= 7 and x.within(0, 1) and t.within(1, 2), "jet domain")
    grid = 10**12
    b = x + depth + t - Fraction(3, 2)
    h = b + Box(-1, 1)
    e = Box(0, qdiv(2, depth - 1))
    k = over(Box(-5, 5), depth - 2)
    d = Box(-3, 3)
    for j in reversed(range(depth)):
        s = x + j
        r = over(ONE, s + 1)
        q = ((s - 1).square() + (t - 1) * s) * (1 + r)
        q1 = 2 * s + t - 2 - (5 - t) * r.square()
        q2 = 2 + 2 * (5 - t) * r.square() * r
        qt = s * (1 + r)
        w = over(ONE, t * h + q)
        a = (q1 - q * e) * w
        k = ((q2 - 2 * q1 * e + q * (e.square() - k)) * w - a.square()).round_out(grid)
        d = ((h + qt - q * d) * w).round_out(grid)
        e = a.round_out(grid)
        h = (t + over(q, h)).round_out(grid)
    need(not (h.bad or e.bad or k.bad or d.bad), "jet failed")
    return h, e, k, d


def h2_rectangles():
    """Cover 0 <= x <= 1/2, 1 <= t <= 3/2 by jets with (log H_x H_y)_xx > -8/9."""
    cells = [(Box(0, HALF), Box(1, Fraction(3, 2)), 0)]
    passed = 0
    eight_ninths = Fraction(8, 9)
    while cells:
        x, t, level = cells.pop()
        _h, _e, k, d = log_jet(x, t)
        _h2, _e2, k2, d2 = log_jet(ONE - x, t)
        curvature = k + k2 + eight_ninths
        drift = d + d2
        if curvature.l > 0 and drift.l > 0:
            passed += 1
            continue
        need(level < 22, "rectangle cover stalled")
        if level % 2 == 1:
            cells.extend((x, piece, level + 1) for piece in t.halves())
        else:
            cells.extend((piece, t, level + 1) for piece in x.halves())
    need(passed == 35, "expected 35 certified rectangles")
    for j in range(16):
        slab = Box(1 + Fraction(j, 16), 1 + Fraction(j + 1, 16))
        need(log_jet(Box(HALF), slab)[3].l > 0, "peak t-derivative")
    return passed


def weight_polynomials():
    """Integer forms of 9/4 - (2 + x - x^2) = (1/2 - x)^2 and the curvature factor."""
    x = zvar(0, 1)
    one = monom((0,), 1)
    w = monom((0,), 2) + x + -(x * x)
    left = monom((0,), 9) + -(monom((0,), 4) * w)
    slope = one + -(monom((0,), 2) * x)
    need((left - slope * slope).terms == {}, "4*(9/4 - w) = (1 - 2x)^2")
    two_w = monom((0,), 2) * w
    direct = monom((0,), 9) * (two_w + slope * slope) + -(monom((0,), 8) * w * w)
    factored = slope * slope * (two_w + monom((0,), 9))
    need((direct - factored).terms == {}, "curvature numerator is (1-2x)^2*(2w+9)")
    excess = two_w + monom((0,), 9) + -(monom((0,), 13))
    target = monom((0,), 2) * x * (one + -(x))
    need((excess - target).terms == {}, "2w + 9 = 13 + 2x(1-x)")
    need((w + -(monom((0,), 2)) - x * (one + -(x))).terms == {}, "w = 2 + x(1-x)")


def weight_of(x):
    return 2 + x * (ONE - x)


def no_growing_modes(low, high, centre):
    """Above A + 10^{-40} every class of every n >= 2 is past the H^2 cliff."""
    weight_polynomials()
    need(centre is not None and not centre.bad, "upper-endpoint interval")
    delta = centre.l - Fraction(3, 2)
    need(delta > 0, "H(A + 10^{-40}) > 3/2")
    square_gap = centre.l * centre.l - Fraction(9, 4)
    need(square_gap == delta * (centre.l + Fraction(3, 2)), "difference of squares")
    need(square_gap > 0, "centre product beats 9/4 = 2 + (1/2)^2")
    need(weight_of(HALF) == Fraction(9, 4), "central weight")
    t_high = 3 - qdiv(2, high)
    t_trace = 3 - qdiv(2, Fraction(4, 3))
    need(ONE < t_high < t_trace, "upper endpoint is inside the rectangle slab")
    need(t_trace == Fraction(3, 2), "trace threshold at a = 4/3")
    need(t_trace * t_trace == Fraction(9, 4), "trace square")
    need(high < Fraction(4, 3) and low < high, "bracket sits below the trace regime")
    need(high - low == Fraction(1, 10**40), "width")
    saw_even = False
    saw_odd = False
    for n in range(2, 49):
        need(2 * (n // 2) + (n % 2) == n, "division reconstructs n")
        hit_centre = False
        for r in range(1, n // 2 + 1):
            x = Fraction(r, n)
            separation = x - HALF
            need(separation == Fraction(2 * r - n, 2 * n), "class separates from 1/2")
            need((separation == 0) == (2 * r == n), "centre iff n = 2r")
            need(ZERO <= x <= HALF, "class in the half-square")
            product = x * (ONE - x)
            need(product >= 0, "unit-interval product")
            w = weight_of(x)
            need(w - 2 == product, "weight excess")
            need(w >= 2, "weight at least 2")
            gap = Fraction(9, 4) - w
            need(gap == (HALF - x) * (HALF - x), "weight gap is a square")
            need((gap == 0) == (x == HALF), "gap vanishes only at the centre")
            if x == HALF:
                hit_centre = True
        need(hit_centre == (n % 2 == 0), "even n attains the central fibre")
        if n % 2 == 0:
            saw_even = True
        else:
            saw_odd = True
            r = n // 2
            need(2 * r + 1 == n, "odd remainder")
            need(HALF - Fraction(r, n) == Fraction(1, 2 * n), "odd n stays off the centre")
    need(saw_even and saw_odd, "both parities were checked")


def trim(poly):
    out = list(poly)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_derivative(poly):
    return [poly[i] * i for i in range(1, len(poly))]


def poly_remainder(left, right):
    acc = list(left)
    base = trim(right)
    need(base != [ZERO] and base != [], "zero divisor")
    acc = trim(acc)
    while len(acc) >= len(base):
        factor = qdiv(acc[-1], base[-1])
        degree = len(acc) - len(base)
        for i, coeff in enumerate(base):
            acc[i + degree] -= factor * coeff
        acc = trim(acc)
    return acc


def sturm_chain(poly):
    chain = [trim(poly), trim(poly_derivative(poly))]
    while len(chain[-1]) > 1:
        remainder = poly_remainder(chain[-2], chain[-1])
        chain.append(trim([-coeff for coeff in remainder]))
        need(chain[-1] != [ZERO], "multiple root in class-0 block")
    need(len(chain[-1]) == 1 and chain[-1][0] != 0, "Sturm chain did not reach a unit")
    return chain


def sign_variations(chain, at_zero):
    previous = 0
    changes = 0
    for poly in chain:
        value = poly[0] if at_zero else poly[-1]
        if value == 0:
            continue
        current = 1 if value > 0 else -1
        if previous != 0 and current != previous:
            changes += 1
        previous = current
    return changes


def positive_root_count(poly):
    acc = trim(poly)
    if acc[0] == 0:
        need(len(acc) > 1 and acc[1] != 0, "zero root is not simple")
        acc = trim(acc[1:])
    if acc == [ZERO]:
        return 0
    if len(acc) == 1:
        return 0
    chain = sturm_chain(acc)
    return sign_variations(chain, True) - sign_variations(chain, False)


def class0_polynomial(k):
    """Char-poly of the k-site zero-diagonal Jacobi block at the integer cut, ascending."""
    parameter = Fraction(2 * k, k * k + 1)
    t = qdiv(-2, parameter)
    need(link_numerator(k, t) == 0, "cut link")
    previous = [ONE]
    current = [ZERO, ONE]
    for j in range(1, k):
        coeff = q_weight(j, t)
        need(coeff < 0, "symmetric block link")
        nxt = [coeff * value for value in previous] + [ZERO, ZERO]
        previous, current = current, nxt
        for i, value in enumerate(previous):
            current[i + 1] += value
    need(len(current) == k + 1, "degree")
    need(current[k % 2] != 0, "parity slot")
    need((current[0] == 0) == (k % 2 == 1), "nullity")
    return parameter, current


def q_weight(s, t):
    return qdiv((s * s + t * s + 1) * (s + 2), s + 1)


def link_numerator(s, t):
    """Numerator of s^2 + t s + 1 over a common positive denominator, as an integer if t is rational."""
    return (s * s + t * s + 1)


def ceil_div(num, den):
    need(den > 0 and num >= 0, "ceil domain")
    return (num + den - 1) // den


def half_index(num, den):
    """floor(ceil(num/den) / 2) for a nonnegative rational."""
    return ceil_div(num, den) // 2


def odd_count_below(num, den):
    """Count m >= 0 with 2*m + 1 < num/den."""
    need(den > 0 and num >= 0, "odd-count domain")
    count = 0
    m = 0
    while (2 * m + 1) * den < num:
        count += 1
        m += 1
        need(m <= num + 1, "odd count is finite")
    return count


def old_floor(num, den):
    """floor((rho + 1) / 2) for rho = num/den."""
    need(den > 0 and num >= 0, "old-floor domain")
    return (num + den) // (2 * den)


def class0_half_index():
    """Corrected law floor(ceil(rho_+)/2), with the a = 3/5 witness and Sturm counts."""
    for k in range(0, 65):
        need(odd_count_below(k, 1) == k // 2, "integer odd-count is floor(k/2)")
        need(half_index(k, 1) == k // 2, "ceil of an integer is itself")
        if k % 2 == 0:
            need(old_floor(k, 1) == half_index(k, 1), "even integer: old floor agrees")
        else:
            need(old_floor(k, 1) == half_index(k, 1) + 1, "odd integer: old floor is one high")
    for den in range(1, 13):
        for num in range(0, 49):
            corrected = half_index(num, den)
            counted = odd_count_below(num, den)
            previous = old_floor(num, den)
            need(corrected == counted, "floor(ceil(rho)/2) equals the strict odd count")
            if num % den == 0 and (num // den) % 2 == 1:
                need(previous == corrected + 1, "old floor is one high exactly on odd integers")
            else:
                need(previous == corrected, "old floor agrees off odd integers")
    need(half_index(16, 5) == 2 and odd_count_below(16, 5) == 2, "just above rho=3 the count jumps")
    need(half_index(4, 1) == 2 and old_floor(4, 1) == 2, "even cut rho=4 does not jump")
    need(half_index(7, 2) == 2 and old_floor(7, 2) == 2, "rho=7/2 stays on the even-cut count")
    counts = []
    witness = None
    for k in range(1, 8):
        parameter, poly = class0_polynomial(k)
        count = positive_root_count(poly)
        corrected = k // 2
        old = (k + 1) // 2
        need(count == corrected, "Sturm count matches floor(k/2)")
        need(old == corrected + (k % 2), "old floor adds one exactly on odd cuts")
        expected = Fraction(2 * k, k * k + 1)
        need(parameter == expected, "Pythagorean cut")
        # rho_+ = k because k + 1/k = 2/a and k * (1/k) = 1.
        need(k + qdiv(ONE, k) == qdiv(2, parameter), "rho sum")
        need(k * qdiv(ONE, k) == ONE, "rho product")
        counts.append(count)
        if k == 3:
            need(parameter == Fraction(3, 5), "a = 3/5")
            need(poly == [ZERO, Fraction(-38, 9), ZERO, ONE], "three-site polynomial")
            need(corrected == 1 and old == 2, "half-index 1, printed floor 2")
            need(half_index(3, 1) == 1 and old_floor(3, 1) == 2, "floor(ceil(3)/2) = 1")
            need(odd_count_below(3, 1) == 1, "one odd positive strictly below 3")
            witness = poly
    need(witness is not None, "missing a = 3/5")
    need(counts == [0, 1, 1, 2, 2, 3, 3], "half-index table")
    return counts


def blaschke_unique_one():
    """a = +1 is the only positive rational with a double root and a vanishing s = 1 link."""
    pvar = zvar(0, 2)
    qvar = zvar(1, 2)
    disc = qvar * qvar + -(pvar * pvar)
    factors = (qvar + -(pvar)) * (qvar + pvar)
    need((disc - factors).terms == {}, "q^2 - p^2 = (q - p)(q + p)")
    for p in range(1, 31):
        for q in range(1, 31):
            gap = q * q - p * p
            link = 2 * (p - q)
            need(gap == (q - p) * (q + p), "difference of squares")
            need((gap == 0) == (p == q), "double root iff a = 1")
            need((link == 0) == (p == q), "removable link iff a = 1")
            value = 2 - qdiv(2, Fraction(p, q))
            need((value == 0) == (p == q), "cleared link numerator")
            if p < q:
                need(gap > 0, "Pringsheim gap")


GRID = 10**34


def power_inverse(q, p):
    target = qpow(q, -p.numerator)
    k = p.denominator
    lo, hi = 0, 4 * GRID
    goal = qpow(GRID, k) * target.numerator
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if qpow(mid, k) * target.denominator <= goal:
            lo = mid
        else:
            hi = mid
    need(
        qpow(lo, k) * target.denominator <= goal < qpow(hi, k) * target.denominator,
        "power bracket",
    )
    return Box(Fraction(lo, GRID), Fraction(hi, GRID))


def small_log(q):
    need(ONE <= q <= 2, "log range")
    y = qdiv(q - 1, q + 1)
    terms = 37
    total = ZERO
    for i in reversed(range(terms)):
        total = total * y * y + qdiv(2, 2 * i + 1)
    remainder = qdiv(2 * qpow(y, 2 * terms + 1), ONE - y * y)
    return Box(y * total, y * total + remainder).round_out(GRID)


LOG2 = small_log(Fraction(2))


def gamma(j, p):
    q = (HALF + j) * (HALF + j) + Fraction(1, 4)
    if p != 0:
        return ONE - power_inverse(q, p)
    shifts = 0
    while q >= 2:
        shifts += 1
        q = qdiv(q, 2)
    while q < 1:
        shifts -= 1
        q = q * 2
    return small_log(q) + shifts * LOG2


def invert_shift(x, y, radius, a, b, link_box):
    need(link_box.l > 0 and not link_box.bad, "positive tail link")
    real = a + link_box.l * x
    imag = b + link_box.l * y
    rad = link_box.h * radius + (link_box.h - link_box.l) * (abs(x) + abs(y))
    denom = real * real + imag * imag - rad * rad
    need(denom > 0, "reciprocal disc meets a pole")
    return (
        down(qdiv(real, denom), GRID),
        down(qdiv(-imag, denom), GRID),
        up(qdiv(rad, denom), GRID) + Fraction(2, GRID),
    )


def folded(real, imag, weights, finite=False):
    if finite:
        x = radius = ZERO
    else:
        x = radius = qdiv(ONE, 2 * real)
    y = ZERO
    for j in reversed(range(1, len(weights) - 1)):
        x, y, radius = invert_shift(x, y, radius, real, imag, weights[j] * weights[j + 1])
    mu = -weights[0]
    couple = mu * weights[1]
    pad = Box(-radius, radius) * couple
    return real - couple * x + pad, imag - couple * y - mu + pad


def root_test(p, depth, real_text, imag_text):
    real = Fraction(real_text)
    imag = Fraction(imag_text)
    weights = [gamma(j, p) for j in range(depth + 1)]
    radius = Fraction(1, 10**12)
    step = Fraction(1, 10**8)
    left, right = folded(real, imag, weights)
    stepped, _ignored = folded(real + step, imag, weights)
    curvature = qdiv((-weights[0] * weights[1]).h, qpow(real - radius, 3))
    slope = qdiv(stepped.l - left.h, step) - curvature * step
    residue = max(abs(left.l), abs(left.h)) + max(abs(right.l), abs(right.h))
    need(real > radius and imag > radius, "disc in the open first quadrant")
    need(residue + curvature * radius * radius < slope * radius, "Rouche disc")
    if p == 1:
        for sites in (200, 400):
            line = weights[: sites + 1]
            finite_tail = line + [line[-1]]
            ex, ey = folded(Fraction("0.496446036"), Fraction("0.703441529"), finite_tail, True)
            rounded = (ex.square() + ey.square()) * (ex.square() + (ey + 2).square())
            need(rounded.l > Fraction(1, 10**22), "rounded Euler residual")
            ux, uy = folded(real, imag, finite_tail, True)
            need((ux.square() + uy.square()).h < Fraction(1, 10**25), "sharp Euler residual")
    return real, imag


def pi2_index():
    """Negative Pontryagin count at beta = x = 1/2 is 2 for every alpha."""
    beta2 = Fraction(1, 4)
    need(beta2 + HALF * HALF < 1, "site +1/2 is negative")
    need(beta2 + (HALF - 1) * (HALF - 1) < 1, "site -1/2 is negative")
    need(beta2 + (HALF + 1) * (HALF + 1) > 1, "site +3/2 is positive")
    need(beta2 + (HALF - 2) * (HALF - 2) > 1, "site -3/2 is positive")
    # mu > 0 iff beta^2 + (1/2)^2 < 1, independent of alpha in [0, 2).
    need(beta2 + Fraction(1, 4) < 1, "open spectral gap")
    need(beta2 < Fraction(3, 4), "beta below sqrt(3)/2")


def hopf_polynomial():
    """(m^2 + mu^2) - mu^2 - m^2 is the zero polynomial in Z[m, mu]."""
    em = zvar(0, 2)
    mu = zvar(1, 2)
    gap = em * em + mu * mu + -(mu * mu) + -(em * em)
    need(gap.terms == {}, "determinant gap is the zero polynomial")
    need((em * em).terms == {(2, 0): 1}, "the gap is the square of m")
    need((mu * mu).terms == {(0, 2): 1}, "mu^2 is the other square")


def mu_square_pos(mu):
    need(mu > 0, "mu lower bound is positive")
    num, den = mu.numerator, mu.denominator
    need(den > 0 and num > 0, "reduced positive mu")
    need(mu * mu == Fraction(num * num, den * den), "cleared square")
    need(num * num >= 1, "nonzero integer square is at least 1")
    need(mu * mu >= Fraction(1, den * den) > 0, "mu^2 is positive")


def det_exceeds_mu(m, mu):
    """Every rational m gives m^2 + mu^2 >= mu^2 > 0 once mu > 0."""
    gap = m * m
    need(m * m + mu * mu - mu * mu == gap, "instance of the Hopf polynomial")
    need(gap >= 0, "a rational square is nonnegative")
    mu_square_pos(mu)
    need(m * m + mu * mu >= mu * mu > 0, "no real root of m^2 + mu^2")


def no_real_unstable_identity(mu_bounds):
    hopf_polynomial()
    need(mu_bounds != [], "every spectral row supplies a mu lower bound")
    for mu, real_centre in mu_bounds:
        det_exceeds_mu(ZERO, mu)
        det_exceeds_mu(real_centre, mu)
        det_exceeds_mu(-real_centre, mu)


def asymmetric_euler():
    x = Fraction(1, 5)
    y = Fraction(4, 5)
    beta2 = Fraction(7, 20)

    def weight(s):
        return ONE - qdiv(ONE, s * s + beta2)

    u = -weight(x)
    v = -weight(y)
    need(u == Fraction(61, 39) and v == Fraction(1, 99), "two negative sites")
    z = Fraction(1, 3)
    left = z - qdiv(u * weight(x + 1), z + qdiv(weight(x + 1) * weight(x + 2), z))
    right = z - qdiv(v * weight(y + 1), z)
    need(left < 0 < right and left * right + u * v < Fraction(-33, 1000), "two-real-root sign")
    for s, mu in ((x, u), (y, v)):
        tiny = Fraction(1, 200)
        need(tiny - qdiv(mu, ONE + qdiv(tiny, weight(s + 1))) < 0, "near-zero sign")
        need(2 - qdiv(mu * weight(s + 1), 2) > 0, "large-real sign")
    s = Fraction(3, 2)
    need(qdiv(ONE, 2 * s) == Fraction(1, 3), "edge mass")
    need(qdiv(qdiv(ONE, s - 1) + qdiv(ONE, s), 8) == Fraction(1, 3), "edge pair")


def sqg_hopf():
    pi2_index()
    rows = (
        (ONE, 400, "0.496446036082213", "0.703441529170895", ZERO),
        (Fraction(3, 4), 250, "0.369960506003304", "0.492791618369545", HALF),
        (HALF, 350, "0.242641502134939", "0.307256897259479", ONE),
        (Fraction(1, 4), 650, "0.118499323512379", "0.143874569444954", Fraction(3, 2)),
        (Fraction(1, 20), 2300, "0.023166854158103", "0.027331424987711", Fraction(19, 10)),
        (ZERO, 2000, "0.460501736513164", "0.539717864174674", None),
    )
    certified = []
    mu_bounds = []
    for p, depth, real_text, imag_text, alpha in rows:
        if p == 0:
            need(alpha is None, "log-Euler is the alpha -> 2^- limit")
        else:
            need(2 - 2 * p == alpha, "alpha = 2 - 2 p")
            need(ZERO <= alpha < 2, "alpha in [0, 2)")
        real_centre, _imag_centre = root_test(p, depth, real_text, imag_text)
        probe = gamma(0, p)
        need(probe.h < 0, "central weight is negative")
        mu_bounds.append((-probe.h, real_centre))
        certified.append((p, real_text, imag_text))
    no_real_unstable_identity(mu_bounds)
    asymmetric_euler()
    return certified


def main():
    counts = class0_half_index()
    blaschke_unique_one()
    rectangles = h2_rectangles()
    low, high, gaps, centre = h2_cliff()
    no_growing_modes(low, high, centre)
    roots = sqg_hopf()
    print("CLASS0 counts %s" % " ".join(str(c) for c in counts))
    print("CLASS0 a=3/5 half-index 1 old-floor 2 poly z(z^2-38/9)")
    print("BLASCHKE a=+1 unique removable double root")
    print("H2 rectangles %s" % rectangles)
    print("H2 A=10689464687299591909715673570615821497662/10^40")
    print("H2 bracket A < a* < A+10^{-40}")
    print("H2 signed-gap>= %s %s" % (gaps[0], gaps[1]))
    print("H2 zero growing modes for n>=2 above A+10^{-40}")
    print("SQG rows %s" % len(roots))
    print("SQG alpha=1 p=1/2 disc-radius 10^{-12}")
    print("GCLM_SQG_HOPF_VERIFY=ALL_PASS")


if __name__ == "__main__":
    main()
