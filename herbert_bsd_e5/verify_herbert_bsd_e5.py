#!/usr/bin/env python3
"""Independent exact replay for Herbert, Continuity and the BSD Problem.

No access to Lean, C++ or their outputs. Polynomial comparisons check coefficients
over Z, scalar arithmetic uses integers and Fraction. Bounded tests are identified
as such. Modularity, descent, height theory, analytic estimates, Tate's algorithm,
Gross-Zagier-Kolyvagin, Cassels-Tate and the BSD equality are not inferred here.
"""

from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, gcd, isqrt, prod


def check(ok, label, *context):
    if not ok:
        raise ArithmeticError(label, *context)


class Poly:
    """Sparse Z-polynomials. A monomial is a sorted tuple of variable names."""

    def __init__(self, source):
        if isinstance(source, str):
            self.terms = {(source,): 1}
        elif isinstance(source, int):
            self.terms = {(): source} if source else {}
        elif isinstance(source, dict):
            self.terms = {k: v for k, v in source.items() if v}
        else:
            raise TypeError(source)

    @staticmethod
    def cast(a):
        return a if isinstance(a, Poly) else Poly(a)

    def __eq__(self, other):
        return self.terms == self.cast(other).terms

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __add__(self, other):
        r = self.terms.copy()
        for k, v in self.cast(other).terms.items():
            r[k] = r.get(k, 0) + v
        return Poly(r)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        r = {}
        for k, v in self.terms.items():
            for j, w in self.cast(other).terms.items():
                m = tuple(sorted(k + j))
                r[m] = r.get(m, 0) + v * w
        return Poly(r)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        check(isinstance(exponent, int) and exponent >= 0, "polynomial exponent")
        return prod([self] * exponent, start=Poly(1))

    def coeff(self, name, power):
        return Poly({tuple(i for i in m if i != name): c
                     for m, c in self.terms.items() if m.count(name) == power})

    def diff(self, name):
        r = {}
        for m, c in self.terms.items():
            if name in m:
                i = m.index(name)
                r[m[:i] + m[i + 1:]] = c * m.count(name)
        return Poly(r)


def symbols(names):
    return tuple(Poly(s) for s in names.split())


def adjoint(d, mode):
    if mode is None or mode % d:
        return None  # zero vector differs from mode number zero
    return mode // d


def covers():
    # Additive coordinates on R/Z, observing the characters on roots of unity.
    m, n, x, y = symbols("m n x y")
    check(m*x + n*x == (m+n)*x and m*(n*x) == (m*n)*x, "character laws")
    check(m*(x+y) == m*x + m*y, "overlaps")
    # Inverse to (i,j) |-> ni+mj when rn+sm=1, including both reductions.
    r, s = symbols("r s")
    check(n*(r*x)+m*(s*x)-x == x*(r*n+s*m-1), "CRT right inverse")
    check(r*(n*x+m*y)-x == x*(r*n+s*m-1)+m*(r*y-s*x), "CRT left, mod m")
    check(s*(n*x+m*y)-y == y*(r*n+s*m-1)+n*(s*x-r*y), "CRT left, mod n")
    kernels = averages = compositions = crt = 0
    for m, n in product(range(1, 25), repeat=2):
        size = m*n
        kernel = {k for k in range(size) if k % n == 0}
        check(kernel == {n*i for i in range(m)} and len(kernel) == m, "kernel", m, n)
        kernels += 1
        if gcd(m, n) == 1:
            image = {(n*i + m*j) % size for i, j in product(range(m), range(n))}
            check(len(image) == size, "CRT", m, n)
            crt += 1
        # One basis vector per target coordinate. Counting its m preimages
        # tests normalized averaging on an entire basis at once.
        fibers = [0]*n
        for k in range(size):
            fibers[k % n] += 1
        check(fibers == [m]*n, "fiber averages", m, n)
        averages += n
        # All extension degrees a=1,...,12, regrouped by offset.
        for a in range(1, 13):
            for k in range(a*size):
                if (k % size) % n != k % n:
                    raise ArithmeticError("cover composition", m, n, a, k)
            compositions += a*size
        for j in range(-64, 65):
            check(adjoint(n, n*j) == j and m*(n*j) == size*j, "isometry")
            check(adjoint(n, adjoint(m, j)) == adjoint(size, j), "adjoint order")
            lift = adjoint(n, j)
            check((lift is not None) == (j % n == 0)
                  and (lift is None or n*lift == j), "recovery", n, j)
    check((kernels, averages, compositions) == (576, 7200, 7020000), "coverage")
    print(f"2  finite covers {kernels}, CRT {crt}, averages {averages}, "
          f"compositions {compositions}, modes -64..64")


def det(matrix):
    """Leibniz expansion; the determinant of [] is 1."""
    n = len(matrix)
    result = Poly(0)
    for perm in permutations(range(n)):
        inversions = sum(perm[j] < perm[i] for j in range(n) for i in range(j))
        result += (-1)**inversions * prod(row[perm[i]] for i, row in enumerate(matrix))
    return result


def crossings():
    t, b, c, u, v, d, e = symbols("t b c u v d e")
    bottom = d + t*e
    # Multiply by D, so this checks the Schur formula without division.
    full = det([[t*b+t**2*c, t*u], [t*v, bottom]])
    check(full == bottom*t*b + t**2*(bottom*c-u*v), "Schur")
    check(full.coeff("t", 0) == 0 and full.coeff("t", 1) == d*b, "crossing")
    # For a permutation of any block size, let j rows cross from K to Q.
    # Exactly j return by column balance. When both cross blocks vanish
    # at zero the minimum degree is power*(r-j)+2j. With power=1 only
    # block-preserving terms survive at r, and their signs multiply.
    r, j = symbols("r j")
    check((r-j)+2*j == r+j and 2*(r-j)+2*j == 2*r, "all-size valuations")
    # The two signs of an odd monomial differ even after multiplication
    # by the leading constant. The remaining terms gain a power of t.
    check((-t)**2 == t**2 and (-t)*(b-t*c) == -t*b+t*t*c, "odd leading sign")
    # Leibniz check with arbitrary B,C and scalar complementary D(t).
    for r in range(4):
        B = [[Poly(f"b{i}{j}") for j in range(r)] for i in range(r)]
        C = [[Poly(f"c{i}{j}") for j in range(r)] for i in range(r)]
        for power in (1, 2):
            block = [[t**power * (B[i][j] + t*C[i][j]) for j in range(r)]
                     + [t*Poly(f"u{i}")] for i in range(r)]
            block.append([t*Poly(f"v{j}") for j in range(r)] + [bottom])
            exp = det(block)
            check(all(exp.coeff("t", k) == 0 for k in range(power*r)), "order", r)
            if power == 1:
                check(exp.coeff("t", r) == d*det(B), "leading coefficient", r)
        diag = [[t if i == j else 0 for j in range(r)] for i in range(r)]
        check(det(diag) == t**r, "directed witness", r)
    # If b = v'Bv is nonzero choose the adverse sign with step h>0.
    # h < |b|/(|c|+1) implies -h|b|+h^2c < 0. Check the exact slack
    # identity with |b| = h(|c|+1) + s, s>0.
    h, s, w = symbols("h s w")
    for cc in (w, -w):
        check(-h*(h*(w+1)+s) + h*h*cc == -h*s-h*h*(1+w-cc), "two signs")
    x, y, z = symbols("x y z")
    check((x+2*y+z)-(x-2*y+z) == 4*y, "symmetric polarization")
    # Positive diagonal blocks 0<=t<=1 with B=I, D=I have
    # 0<=A(t)<=I. Check the quadratic forms after clearing t=h/(h+s).
    check(h*x*x+(h+s)*z*z+s*x*x == (h+s)*(x*x+z*z), "positive contraction")
    print("3  symbolic Schur, orders r and >=2r (r=0..3), adverse sign and polarization")


def isogenies():
    a, b, x, X = symbols("a b x X")
    c = a*a-4*b
    # On y^2=xH, with x nonzero, multiply the target equation by x^3.
    H = x*x+a*x+b
    check(H*(x*x-b)**2 == H*(H*H-2*a*H*x+c*x*x), "phi")
    J = X*X-2*a*X+c
    # For the dual, multiply the target equation by 64X^3.
    check(J*(X*X-c)**2 == J**3+4*a*X*J**2+16*b*X**2*J, "psi")
    # Both expressions over 4xH = 4y^2, away from 2-torsion.
    tangent = (3*x*x+2*a*x+b)**2-4*x*H*(a+2*x)
    check(H*H-2*a*H*x+c*x*x == tangent == (x*x-b)**2, "doubling")
    # y(2P) multiplied by 8 y^3, including the sign of the chosen dual.
    tangent_y = (3*x**2+2*a*x+b)*(4*x**2*H-tangent)-8*(x*H)**2
    check(tangent_y == (x**2-b)*(H**2-c*x**2), "doubling ordinate")
    # Scaling back the second application on E' gives the reverse composite.
    check((-2*a)**2-4*c == 16*b, "double dual scaling")
    j, k, m, t = symbols("j k m t")
    chord = x**3+a*x*x+b*x-(m*x+t)**2
    split = (x-j)*(x-k)*(x-X)
    check(chord.coeff("x", 0)-split.coeff("x", 0) == j*k*X-t*t, "Vieta")
    s, z = symbols("s z")
    # z=y/s and x=s^2. The residuals vanish modulo z^2-(s^4+a s^2+b).
    xp, xm = a+2*s*s+2*z, a+2*s*s-2*z
    err = z*z-(s**4+a*s*s+b)
    check(xp*xm-c == -4*err and xp*xp-c-4*z*xp == -4*err, "dual lift")
    check(xp*xp-2*a*xp+c-4*s*s*xp == 4*err, "dual lift curve")
    d, u, v, q = symbols("d u v q")
    # b=dq, x=d(u/v)^2 and y=d*u*N/v^3.
    check(d**2*u**2*(d*u**4+a*u**2*v**2+q*v**4) ==
          (d*u*u)**3+a*(d*u*u)**2*v*v+d*q*(d*u*u)*v**4, "quartic")


def primes(limit):
    return [n for n in range(2, limit+1) if all(n % d for d in range(2, isqrt(n)+1))]


def obstructions():
    # Algebraic steps in the infinite family. Writing p = 8q+3 or 8q+5
    # gives exactly 2q+1 negative signs in Gauss' doubled half-interval.
    q, p, u, v, n = symbols("q p u v n")
    for residue, half, fourth, exponent, multiplier in (
            (3, 4*q+1, 2*q, 4*q+1, 2), (5, 4*q+2, 2*q+1, 2*q+1, 1)):
        modulus = 8*q+residue
        check(half-fourth == 2*q+1 and 2*half == modulus-1, "Gauss sign")
        check(4*exponent == multiplier*(modulus-1), "minus-one exponent")
    check((p*n)**2-2*(p*u)**4-2*p**2*v**4 ==
          p**2*(n*n-2*v**4-2*p**2*u**4), "two-digit reduction")
    check((p*n)**2-2*p*(u**4+v**4) == p*(p*n**2-2*(u**4+v**4)), "valuation")
    check(u**4+4*v**4 == (u*u)**2+(2*v*v)**2, "extra obstruction")
    count = 0
    for p in primes(97):
        if p % 8 not in (3, 5):
            continue
        count += 1
        half = p//2
        units = range(1, p)
        check(sorted(min(2*i, p-2*i) for i in range(1, half+1)) ==
              list(range(1, half+1)), "Gauss permutation", p)
        check(pow(2, half, p) == p-1, "Euler criterion", p)
        check(all(pow(i, p-1, p) == 1 for i in units), "Fermat", p)
        squares = {i*i % p for i in units}
        fourth = {i*i % p for i in squares}
        check(not {2*i % p for i in fourth} & squares and p-1 not in fourth,
              "family obstruction", p)
        if p % 8 == 3:
            check(p-1 not in squares and (-4) % p not in fourth, "class p", p)
    for p in (3, 5):
        mod = p**3
        squares = {i*i % mod for i in range(mod)}
        for d in ([2, 2*p, p] if p == 3 else [2, 2*p]):
            tested = 0
            for i, j in product(range(mod), repeat=2):
                if not (i % p or j % p):
                    continue
                tested += 1
                rhs = d*i**4+(4*p*p//d)*j**4
                check(rhs % mod not in squares, "primitive", p, d, i, j)
            check(tested == mod**2-(mod//p)**2, "primitive pair count")
            if p == 5:
                check(tested == 15000, "mod 125")
    print(f"4  symbolic isogenies and reduction, {count} family primes through 97, "
          "p=3,5 exhaustive mod p^3 (mod 125: 15000 pairs/class)")


def descent():
    # O contributes 1, (0,0) contributes b, other affine points contribute x.
    check(all(y*y == x**3-25*x for x, y in [(0, 0), (-5, 0), (5, 0), (-4, 6)]),
          "rational points")
    check(25**2 == 5**3+100*5 and 5-Q(25, 5) == 0, "dual curve and kernel")
    D = [(0, 0, 1, 0, 0), (0, 0, 0, 1, 0)]
    kernel = set()
    images = set()
    for bits in product((0, 1), repeat=5):
        image = tuple(sum(i*j for i, j in zip(row, bits)) % 2 for row in D)
        images.add(image)
        if image == (0, 0):
            kernel.add(bits)
    witnesses = {(a, b, 0, 0, e) for a, b, e in product((0, 1), repeat=3)}
    check(kernel == witnesses and len(kernel) == 2**3 and len(images) == 2**2,
          "compatibility matrix")
    classes = {((-1)**s * 5**v, (-1)**t * 2**w * 5**z) for s, v, t, w, z in kernel}
    check(classes == set(product((1, -1, 5, -5), (1, 5))), "images")
    # Given Kummer exactness, each obstruction quotient has order one.
    left, right = len({i for i, _ in classes}), len({j for _, j in classes})
    check((divmod(4, left), divmod(2, right)) == ((1, 0), (1, 0)), "isogeny obstruction quotients")
    # Given psi phi=[2], trivial kernels give injectivity of [2] on Sha.
    # All iterates are then injective by composition.
    index = left*right
    check(2**(0+2) < index == 2**(1+2) < 2**(2+2), "MW index")
    print("5  D: 32 vectors, ker=8, dim=3, descent indices 4 x 2, conditional rank 1")


def exp_lower(x, terms):
    return sum(Q(x)**k / factorial(k) for k in range(terms))


def log_lower(z, terms):
    # Positive terms of log((1+z)/(1-z)).
    return 2*sum(z**k / k for k in range(1, 2*terms, 2))


def analytic():
    # Pointwise algebra underlying the Mellin tail majorant, with
    # 2n-|a_n|=h and y=E1(kn). Both are nonnegative.
    n, h, y = symbols("n h y")
    check(4*n*y-2*(2*n-h)*y == 2*h*y, "absolute tail coefficient")
    # Assuming the usual Archimedean enclosure of pi (and the analytic parents).
    lo, hi = Q(22, 100), Q(23, 100)
    check(lo**2 < Q(314, 100)**2 / 200 < Q(22, 7)**2 / 200 < hi**2, "k")
    z = Q(77, 123)
    check((1+z)/(1-z) == Q(100, 23) and log_lower(z, 3) > Q(29, 20), "log")
    e1 = Q(29, 20)-(1-hi)+(1-hi**2)/4-(1-hi**3)/18
    check(e1 > Q(17, 20), "E1 lower")
    check(exp_lower(9*lo, 7) > Q(50, 7), "exp(1.98)")
    gap = Q(19, 100)
    check(1-1/exp_lower(lo, 3) > gap, "geometric gap")
    tail = 4*Q(7, 50)/(9*lo*gap)
    check(tail == Q(2800, 1881) < Q(3, 2), "tail")
    check(exp_lower(Q(8, 5), 5) > Q(50, 11) and exp_lower(1, 5) > Q(8, 3),
          "log and exp upper inputs")
    lower = 2*Q(17, 20)-Q(3, 2)
    upper = 2*(Q(8, 5)+Q(3, 8))+Q(3, 2)
    check(0 < lower == Q(1, 5) and upper == Q(109, 20), "derivative bounds")
    print(f"6  analytic arithmetic: E1 > 17/20, tail < {tail}, "
          f"conditional {lower} < L' < {upper}")
    return lower, upper


def fg(u, v):
    return (u*u+25*v*v)**2, 4*u*v*(u*u-25*v*v)


def uniform_height():
    u, v = symbols("u v")
    f, g = fg(u, v)
    check(f == u**4+50*u*u*v*v+625*v**4 and g == 4*u**3*v-100*u*v**3, "quartics")
    # Integer ideal certificates. For gcd(u,v)=1 these leave only 2 and 5.
    check(4*v*(100*v*v-3*u*u)*f+u*(3*u*u+125*v*v)*g == 250000*v**7,
          "resultant v")
    check(4*u*(4*u*u-75*v*v)*f-25*v*(5*u*u+75*v*v)*g == 16*u**7,
          "resultant u")
    check(250000 == 2**4*5**6 and 16 == 2**4, "resultant support")
    # By homogeneity a unit coordinate may be normalized to 1. Every
    # primitive pair modulo either prime power occurs in at least one chart.
    for modulus in (2**3, 5**5):
        for x in range(modulus):
            for point in ((1, x), (x, 1)):
                a, b = fg(*point)
                check(a % modulus or b % modulus, "cancellation", modulus, point)
    check(2**2*5**4 == 2500, "uniform divisor")
    # Nonnegative coefficients imply the lower bounds. Replacing each
    # monomial of degree 4 by M^4 gives the stated upper bounds.
    check(all(c >= 0 and len(k) == 4 for k, c in f.terms.items()), "F positive")
    check(f.terms[("u",)*4] >= 1 and f.terms[("v",)*4] >= 1, "F lower")
    check(sum(f.terms.values()) == 676 and all(len(k) == 4 for k in g.terms)
          and sum(map(abs, g.terms.values())) == 104, "height bounds")
    # Write A=log 2500, B=log 676, m=log M, n=log M_next.
    # Each step tightens the scaled enclosure by a nonnegative slack.
    m, n, A, B = symbols("m n A B")
    check((3*n-A)-4*(3*m-A) == 3*(n-4*m+A), "lower height induction")
    check(4*(3*m+B)-(3*n+B) == 3*(4*m+B-n), "upper height induction")
    # Compare H(P) and 4H(Q) at a common stage, clearing 3*4^stage.
    check(4*(3*m-A)-(3*n+B) == 12*m-3*n-4*A-B, "proper divisor test")
    # One more telescoping term: 1/(3b) = 1/(4b) + 1/(12b).
    check(Q(1, 3) == Q(1, 4)+Q(1, 12), "telescoping factor")
    print("7  resultant identities, projective charts mod 8 and 3125, "
          "gcd | 2500, height factors 676/104")


def log_interval(n):
    # Reduce to 1<=x<2, then bound the omitted positive series geometrically.
    def series(z):
        lower = log_lower(z, 12)
        return lower, lower+2*z**25/(25*(1-z*z))

    j = n.bit_length()-1
    x = Q(n, 2**j)
    return tuple(j*a+b for a, b in zip(series(Q(1, 3)), series((x-1)/(x+1))))


def height_plot(heights):
    rows = [(-122172, 138629, 355836), (120478, 185679, 239980),
            (171484, 187784, 201359), (185872, 189947, 193340)]
    a, b = log_interval(2500)
    c, d = log_interval(676)
    for k, (m, expect) in enumerate(zip(heights, rows)):
        l, h = log_interval(m)
        for (u, v), tick in zip(((l-b/3, h-a/3), (l, h), (l+c/3, h+d/3)), expect):
            check(2*tick-1 < 200000*u/4**k <= 200000*v/4**k < 2*tick+1, "height plot", k)


def saturation():
    norm = 676*2500**4
    check(4**3*norm < 40**12, "exhaustive height cutoff")
    candidates = []
    squares = {i for i in range(1, 40) if isqrt(i)**2 == i}
    check(squares == {1, 4, 9, 16, 25, 36}, "denominators")
    tested = 0
    for v, u in product(range(1, 40), range(-39, 40)):
        tested += 1
        f, g = fg(u, v)
        M = max(abs(u), v)
        check(M**4 <= f <= 676*M**4 and abs(g) <= 104*M**4, "window bounds", u, v)
        if gcd(u, v) != 1:
            continue
        check(2500 % gcd(f, g) == 0, "window cancellation", u, v)
        num = u**3-25*u*v*v
        check(gcd(num, v**3) == 1, "square tests", u, v)
        if num > 0 and isqrt(num)**2 == num and v in squares:
            candidates.append((u, v))
    check(tested == 3081 and candidates == [(-4, 1), (25, 4), (-5, 9)], "search", candidates)
    target = 62425319345774489875576913540908007654663493663770881
    for u, v in candidates:
        # Tangent doubling in Q, independently of the homogeneous height recursion.
        x = Q(u, v)
        y = Q(isqrt(u**3-25*u*v*v), isqrt(v)**3)
        heights = [max(abs(u), v)]
        for _ in range(3):
            check(y and y*y == x**3-25*x, "point", x, y)
            slope = (3*x*x-25)/(2*y)
            new = slope*slope-2*x
            f, g = fg(x.numerator, x.denominator)
            check(new == Q(f, g) and 2500 % gcd(f, g) == 0, "tangent", x)
            x, y = new, slope*(x-new)-y
            heights.append(max(abs(x.numerator), x.denominator))
        check(heights[-1] == target and heights[-1]**12 > norm*target**3, "M3", heights)
        if u == -4:
            height_plot(heights)
    check(len(str(target)) == 53 and target**9 > norm, "third duplication")
    print(f"8  saturation {tested} pairs -> {candidates}, all excluded, M3={target}")
    return target


def point_count(p):
    # Precompute the multiplicity of each possible ordinate square.
    multiplicity = [0]*p
    for y in range(p):
        multiplicity[y*y % p] += 1
    return 1+sum(multiplicity[(x**3-25*x) % p] for x in range(p))


def local_factors():
    n3, n7 = point_count(3), point_count(7)
    check((n3, n7) == (4, 8) and gcd(n3, n7) == 4, "good reductions")
    # The 3-primary part divides n7, the 7-primary part divides n3.
    check(n7 % 3 and n3 % 7 and len({None, 0, 5, -5}) == 4, "torsion")
    x, = symbols("x")
    check(-16*4*(-25)**3 == 10**6 and 6 < 12, "minimal discriminant")
    check((x+1)**3-25*(x+1) == x**3+3*x*x-22*x-24, "translation")
    b8 = 4*3*(-24)-(-22)**2
    check(b8 == -772 and b8 % 8 == 4, "Tate at 2")
    check([i for i in range(5) if (i**3-i) % 5 == 0] == [0, 1, 4], "Tate at 5")
    # With x=5/t^2, y=5*s*w/t^3, s^2=5, w^2=1-t^4.
    t, = symbols("t")
    check(25*5*(1-t**4) == 5**3-25*5*t**4 and 2*10 == 4*5, "period substitution")
    check(2**5*5**2 == 800 and Q(2*4, 4**2) == Q(1, 2), "local factors")
    print("8  counts 4,8; torsion 4 conditional on reduction, Tate inputs, conductor arithmetic")


def schatten():
    # sigma=x/y, y>0, m>0. Clear the two strict inequalities with
    # positive factors 2y and 2my respectively.
    x, y, m, k = symbols("x y m k")
    check(m*(2*x-y)-2*y == 2*m*x-(m+2)*y, "Schatten threshold")
    check((3+k)-2 == k+1, "central gap for m>=3")
    check([Q(1, 2)+Q(1, i) for i in (1, 2, 3)] == [Q(3, 2), 1, Q(5, 6)],
          "thresholds")
    check([i*Q(1, 2) > 1 for i in (1, 2, 3)] == [False, False, True], "center")
    print("9  Schatten exponent test: central S1/S2 fail, m>=3 pass")


def odd_modes():
    a, p, z, t0, t1 = symbols("a p z t0 t1")
    low = 1-a*z+p*z*z
    high = 1+a*z+p*z*z
    denominator = 1-(a*a-2*p)*z*z+p*p*z**4
    check(low*high == denominator, "even projection")
    check(z*(high.diff("z")*low-low.diff("z")*high) == 2*a*z*(1-p*z*z),
          "logarithmic derivative")
    # Step of the induction for arbitrary even/odd consecutive traces.
    t2 = a*t1-p*t0
    t3 = a*t2-p*t1
    t4 = a*t3-p*t2
    other2 = (-a)*(-t1)-p*t0
    other3 = (-a)*other2-p*(-t1)
    check(other2 == t2 and other3 == -t3, "parity induction")
    check(t4-(a*a-2*p)*t2+p*p*t0 == 0, "two-step recurrence")
    # The integral-test step in the manuscript needs an integer cutoff.
    # For P=29/10 the decreasing series starts at 3. Convexity gives
    # sum >= integral from 3 to infinity + f(3)/2 = 13/(6 sqrt(3)).
    check(Q(13**2, 6**2*3) > 4/Q(29, 10), "real cutoff counterexample")
    pairs = 0
    good = 0
    # Fig. 5: nearest multiples of 10^-5, checked by squaring integer bounds.
    samples = {13: -83205, 17: -24254, 29: -92848, 37: 16440, 41: 78087,
               53: -96152, 61: -64018, 73: 35112, 89: 53000, 97: -91381}
    for p in primes(97):
        if p not in (2, 5):
            trace = p+1-point_count(p)
            check(trace*trace <= 4*p, "Hasse", p)
            good += 1
            if p % 4 == 3:
                check(trace == 0, "inert", p)
            else:
                value = samples[p]
                squared = (100000*trace)**2
                check(value*trace > 0 and p*(2*abs(value)-1)**2 < squared
                      < p*(2*abs(value)+1)**2, "trace plot", p)
        for a in range(-isqrt(4*p), isqrt(4*p)+1):
            pairs += 1
            # Divide the logarithmic derivative by its constant-unit
            # denominator as formal series, beyond the source audit degree.
            coeff = [0]
            trace = [2, a]
            for k in range(1, 25):
                if k > 1:
                    trace.append(a*trace[-1]-p*trace[-2])
                ck = {1: 2*a, 3: -2*a*p}.get(k, 0)
                if k >= 2:
                    ck += (a*a-2*p)*coeff[k-2]
                if k >= 4:
                    ck -= p*p*coeff[k-4]
                coeff.append(ck)
                check(ck == (2*trace[k] if k % 2 else 0), "odd coefficient", p, a, k)
    check((pairs, good) == (601, 23), "odd-projection coverage")
    print("10 symbolic odd projection, 601 pairs through degree 24, 23 good primes <=97")


class Leading:
    """Formal Laurent leading data with nonzero symbolic coefficient num/den."""

    def __init__(self, order, num, den=1):
        self.order, self.num, self.den = order, num, den

    def __mul__(self, other):
        return Leading(self.order+other.order, self.num*other.num, self.den*other.den)

    def __truediv__(self, other):
        return Leading(self.order-other.order, self.num*other.den, self.den*other.num)

    def matches(self, order, num, den=1):
        return self.order == order and self.num*den == num*self.den


def comparison(lower, upper, target):
    # Formal leading terms (order, coefficient). L^2/(B^2 M_2 exp(2D))
    # with M_2 of order 1 and leading coefficient 2S/b. No analytic
    # continuation is performed by this arithmetic check.
    r, c, b, B, S, e = symbols("r c b B S e")
    ell = Leading(r, c)
    bad_factor = Leading(0, B)
    moment = Leading(0, S) / Leading(-1, b, 2)
    first = (ell*ell) / (bad_factor*bad_factor*moment*Leading(0, e))
    check(first.matches(2*r-1, c**2*b, 2*B**2*S*e), "order and leading coefficient")
    check(first.order+1 == 2*r and 2*1-1 == 1 and 2*0-1 == -1, "residue")
    bad = (1-Q(1, 2))*(1-Q(1, 5))
    check(bad == Q(2, 5) and bad/2 == Q(1, 5), "benchmark factors")
    check(target > 10**52 and log_lower(Q(9, 11), 5) > Q(9, 4), "log 10")
    check(exp_lower(2, 6) > Q(36, 5) and Q(36, 5)**4 > 2500, "log 2500")
    check((52*Q(9, 4)-Q(8, 3))/4**3 > Q(7, 4), "height lower bound")
    check(16 > 5*Q(16, 9)**2, "period lower bound")
    base = Q(16, 9)*Q(7, 4)/2
    cap = upper/base
    check(base == Q(14, 9) and 0 < lower < upper and cap == Q(981, 280) < 4,
          "coefficient ratio")
    check(cap*cap < 16, "squared ratio")
    L, C, w, h, k = symbols("L C w h k")
    # Strict upper ratio slack as sum of two positive terms.
    check(981*C-280*L == 109*(9*C-14)+14*(109-20*L), "ratio slack")
    # C=omega*H/2. Cancel the same nonzero S exp(2D) from both factors.
    kappa = Leading(0, L**2, 5*S*e)
    arithmetic = Leading(0, w**2*h**2, 20*S*e)
    check((kappa/arithmetic).matches(0, (2*L)**2, (w*h)**2), "finite parts")
    check((2*(k+1)+1)**2-4 == 4*k*k+12*k+5 and (2*0+1)**2 == 1, "odd squares")
    print(f"11-12 order 2r-1, conditional ratio in (0,{cap}), "
          "Sha=1 only under the stated classical and strong coefficient hypotheses")


def main():
    covers()
    crossings()
    isogenies()
    obstructions()
    descent()
    lo, hi = analytic()
    uniform_height()
    target = saturation()
    local_factors()
    schatten()
    odd_modes()
    comparison(lo, hi, target)
    print("PASS exact independent checks. No classical parent or BSD identity certified.")


if __name__ == "__main__":
    main()
