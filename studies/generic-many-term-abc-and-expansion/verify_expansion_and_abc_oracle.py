#!/usr/bin/env python3
"""Finite rational checks independent of Lean. No numerical log or height approximations.

Run with Python 3.10+ and the standard library. Set products use pointwise
multiplication with repetition. No inference about asymptotic exponents or
the absence of every small polynomial relation is made from finite samples.
"""

import ast
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
from pathlib import Path


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def equal(actual, expected, label):
    if actual != expected:
        raise RuntimeError(f"{label}: got {actual!r}, expected {expected!r}")


def check_source():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    nodes = list(ast.walk(tree))
    equal(sum(isinstance(x, ast.Assert) for x in nodes), 0, "bare asserts")
    # All mathematical division uses Fraction(numerator, denominator).
    for node in nodes:
        if isinstance(node, ast.Constant):
            require(type(node.value) not in (float, complex), "inexact literal")
        require(not isinstance(node, ast.Div), "true division is forbidden")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            require(node.func.id not in ("float", "complex"), "inexact conversion")
    print("PASS ZERO_BARE_ASSERTS (AST), no inexact literals, conversion or true division")


def multiply(left, right):
    return {x * y for x in left for y in right}


def powers(values, label):
    """Compare iterative set multiplication to integer multiset enumeration."""
    denominator = lcm(*(x.denominator for x in values))
    cleared = [x.numerator * (denominator // x.denominator) for x in values]
    out = {1: values}
    for h in (2, 3, 4):
        out[h] = multiply(out[h - 1], values)
        expected = {Q(prod(t), denominator**h)
                    for t in combinations_with_replacement(cleared, h)}
        equal(out[h], expected, f"{label} power {h}")
    return out


def check_affine_family(values, g, h, roots, fibre, label):
    """Reconstruct the subimage obtained by selecting one slope per intercept."""
    slopes = {}
    counts = {}
    for y in sorted(values):
        counts[h(y)] = counts.get(h(y), 0) + 1
        if g(y):
            slopes.setdefault(h(y), g(y))
    equal(sum(counts.values()), len(values), label)
    require(max(counts.values()) <= fibre, f"{label} fibre bound")
    require(sum(g(y) == 0 for y in values) <= roots, f"{label} root bound")
    require(len(slopes) * fibre >= len(values) - roots, f"{label} retained intercepts")
    full = {g(y) * a + h(y) for a, y in product(values, repeat=2)}
    selected = {r * a + b for b, r in slopes.items() for a in values if a}
    require(selected <= full, f"{label} affine containment")
    # Check the incidence equation for independently chosen nonzero multipliers.
    for (b, r), a, c in product(slopes.items(), values - {0}, (Q(-2), Q(3, 5))):
        equal(r * (a * c) + b * c, (r * a + b) * c, f"{label} incidence")
    return full


# Coefficients, input inversion, output inversion, normalized slope, intercept.
# Include true poles within the progressions and a root at one.
ELEMENTARY = (
    ((0, 2, 1, -1), False, True, Q(1, 2), Q(-1, 2)),
    ((2, 0, 1, -2), True, True, Q(-1), Q(1, 2)),
    ((2, -2, 0, 3), False, False, Q(2, 3), Q(-2, 3)),
    ((3, 2, 2, 0), True, False, Q(1), Q(3, 2)),
)


def elementary_sizes(values):
    sizes = []
    for coeffs, invert_x, invert_y, scale, shift in ELEMENTARY:
        a, b, c, d = coeffs
        require(coeffs.count(0) == 1 and a*d != b*c, "single-zero PGL2")
        domain = {x for x in values if c*x + d}
        image = {Q(a*x + b, c*x + d) for x in domain}
        equal(len(image), len(domain), "Möbius injectivity")
        square = multiply(image, image)
        # The proof drops zero before normalizing. Restore it for the full image.
        core = domain - {0}
        base = {Q(1, x) if invert_x else x for x in core}
        equal(len(multiply(base, base)), len(multiply(core, core)), "input inversion")
        normalized = {scale*x + shift for x in base}
        expected = {Q(1, y) if invert_y else y for y in normalized}
        if 0 in domain:
            expected.add(Q(b, d))
        equal(image, expected, "Möbius normal form")
        reference = {x*y for x, y in combinations_with_replacement(expected, 2)}
        equal(square, reference, "Möbius product image")
        if 0 not in domain:
            equal(len(square), len(multiply(normalized, normalized)), "output inversion")
        sizes.append(len(square))
    return sizes


def track_one():
    print("kind M | A^2,3,4 | (A+1)^2,3,4 | y(a+y) | elementary squares (zero a,b,c,d)")
    for kind in ("GP", "AP"):
        for m in range(1, 17):
            values = {Q(2**i if kind == "GP" else i+1) for i in range(m)}
            label = f"{kind} M={m}"
            equal(len(values), m, label)
            raw = powers(values, label)
            translated = powers({x + 1 for x in values}, label + " shifted")
            # Test arbitrary affine scaling, two distinct roots, and a zero factor.
            left = powers({x - 1 for x in values}, label + " negative shift")
            scaled = powers({Q(-3, 2)*(x-1) for x in values}, label + " scaled")
            for h in (2, 3, 4):
                equal(scaled[h], {Q(-3, 2)**h * v for v in left[h]}, label + " scaling")
                if kind == "GP":
                    equal(len(raw[h]), h*(m-1)+1, label + " GP powers")
            nonlinear = check_affine_family(values, lambda y: y, lambda y: y*y, 1, 2, label)
            reference = {Q(y*(a+y)) for a, y in product(map(int, values), repeat=2)}
            equal(nonlinear, reference, label + " y(a+y)")
            if kind == "GP":
                for c in (Q(0), Q(5, 7), Q(-4)):
                    offset = {y*a+c for a, y in product(values, repeat=2)}
                    equal(offset, {Q(2**i)+c for i in range(2*m-1)}, label + " constant")
                    equal((len(raw[2]), len(offset)), (2*m-1, 2*m-1), label + " obstruction")
            print(kind, m, "|", *(len(raw[h]) for h in (2, 3, 4)), "|",
                  *(len(translated[h]) for h in (2, 3, 4)), "|", len(nonlinear), "|",
                  *elementary_sizes(values))
    symmetric = {Q(i, 2) for i in range(-6, 7)}
    check_affine_family(symmetric, lambda y: y*y-1, lambda y: y*y, 2, 2, "repeated fibres")
    check_affine_family(symmetric, lambda y: y, lambda y: y, 1, 1, "proportional")
    for values in (symmetric, {Q(0)}, {Q(1)}, {Q(2)}):
        elementary_sizes(values)
    print("PASS 32 progressions, powers, affine incidences, bounded fibres, four elementary families")
    print("PASS constant-intercept obstruction for 16 GP sizes and 3 intercepts")


def ordinate(u, v, c, d, b):
    require(b != d, "pole in ordinate")
    z = Q(c*(v*d-u*b), b-d)
    equal(d*(z+v*c), b*(z+u*c), "bilinear incidence")
    return z


def chord(u, v, p, q):
    b0, z0 = p
    b, z = q
    require(b0 != b, "repeated abscissa")
    return Q(b0*(u*z+v*z0) - b*(u*z0+v*z), b0-b)


def recover(u, v, c, d, anchors):
    points = [(b, ordinate(u, v, c, d, b)) for b in anchors]
    p0, p1, p2 = points
    r1, r2 = (chord(u, v, p0, point) for point in (p1, p2))
    for r, (_, z) in zip((r1, r2), (p1, p2)):
        equal(u*v*c*c + r*c + p0[1]*z, 0, "chord sign")
    num = p0[1]*(p2[1]-p1[1])
    equal(num, (r1-r2)*c, "three-point cancellation")
    require(r1 != r2, "degenerate recovery")
    equal(Q(num, r1-r2), c, "slope recovery")
    return points


def case_four():
    curves = ((Q(1), Q(1)), (Q(2), Q(9, 10)))
    shared = [(Q(3, 2), Q(1)), (Q(6, 5), Q(4))]
    for c, d in curves:
        for b, z in shared:
            equal(ordinate(1, 2, c, d, b), z, "two-point intersection")
    count = 0
    for u, v in ((1, 2), (2, -3), (-3, 1)):
        for k in range(1, 9):
            c, d = Q(k, k+1), Q(k+2, k+3)
            recover(u, v, c, d, [d*Q(i, 7) for i in (1, 3, 5)])
            count += 1
    require(count >= 10, "insufficient triples")
    previous, previous_scaled = Q(1), Q(0)
    for n in (10, 100, 1000, 10000):
        anchors = [shared[0][0], shared[1][0], Q(6, 5)+Q(1, n)]
        a, b = [recover(1, 2, c, d, anchors) for c, d in curves]
        equal(a[:2], shared, "first anchors")
        equal(b[:2], shared, "second anchors")
        equal(abs(curves[0][0] - curves[1][0]), 1, "fixed slope gap")
        delta = abs(a[2][1]-b[2][1])
        denom = (n+5)*(3*n+10)
        equal(delta, Q(5*(3*n-10), denom), "exact anchor error")
        equal(5-n*delta, Q(175*n+250, denom), "exact leading-term correction")
        require(0 < delta < previous and previous_scaled < n*delta < 5, "separation trend")
        previous, previous_scaled = delta, n*delta
        print(f"N={n} discrepancy={delta} N*discrepancy={n*delta} slope gap=1")
    print(f"PASS two intersections, {count} regular triples and 8 approaching the shared anchors")


def determinant(matrix):
    """Exact Gaussian elimination with row swaps, no formula for these minors."""
    rows = [list(map(Q, row)) for row in matrix]
    n = len(rows)
    require(all(len(row) == n for row in rows), "nonsquare determinant")
    value = Q(1)
    for col in range(n):
        pivot = next((i for i in range(col, n) if rows[i][col]), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            rows[col], rows[pivot] = rows[pivot], rows[col]
            value = -value
        value *= rows[col][col]
        for i in range(col+1, n):
            ratio = Q(rows[i][col], rows[col][col])
            for j in range(col, n):
                rows[i][j] -= ratio * rows[col][j]
    return value


def hyperplane_minors():
    equal(determinant([[0, 2], [3, 1]]), -6, "determinant pivot")
    equal(determinant([[2, 4], [1, 2]]), 0, "singular determinant")
    count = 0
    for m in range(2, 6):
        # One negative coordinate balances all the positive ones. This also
        # excludes vanishing proper subsums of the homogeneous coordinates.
        for seed in range(1, 9):
            y = [Q(i+seed, i+2*seed+1) for i in range(m-1)]
            y.append(-1-sum(y))
            require(all(y) and 1+sum(y) == 0, "chart point")
            v = [[Q(int(b == i)) for i in range(m-1)] + [Q(-1)] for b in range(m-1)]
            require(all(sum(row) == 0 for row in v), "row tangency")
            for j in range(m):
                minor = [[Q(row[i], y[i]) for i in range(m) if i != j] for row in v]
                actual = determinant(minor)
                expected = Q(y[j], prod(y))
                equal(abs(actual), abs(expected), f"minor {m=}, {seed=}, {j=}")
                equal(actual, (-1)**(m-1-j)*expected, "ordered omission sign")
                count += 1
    equal(count, 112, "number of minors")
    print("PASS 112 signed and absolute logarithmic minors on 32 rational points, m=2..5")


def prime_divisors(n):
    """Trial division on the small test inputs, stripping repeated factors."""
    n = abs(n)
    require(n > 0, "radical of zero")
    factors = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        factors.add(n)
    return factors


def valuation(n, prime):
    require(n != 0 and prime > 1, "invalid valuation")
    k = 0
    while n % prime == 0:
        k += 1
        n //= prime
    return k


def check_order_budget(coeffs, bases, exponents):
    """Check the finite-prime part of weighted_order_count over the rationals."""
    terms = [c*z**p for c, z, p in zip(coeffs, bases, exponents, strict=True)]
    for q in prime_divisors(prod(terms)):
        if len({valuation(c, q) for c in coeffs}) > 1:
            continue
        if len(set(exponents)) > 1:
            equal(min(valuation(z, q) for z in bases), 0, "local primitivity")
        orders = [valuation(a, q) for a in terms]
        deficits = [Q(order-min(orders), p) for order, p in zip(orders, exponents)]
        if max(orders) != min(orders):
            require(max(deficits) >= 1, "missing prime payment")


def margins():
    cases = (
        ((5,)*4, 6, Q(1, 30)),
        ((6,)*4, 4, Q(1, 12)),
        ((8,)*4, 3, Q(1, 6)),
        ((4, 5, 6, 7), 5, Q(17, 420)),
    )
    for p, b, target in cases:
        m = len(p)-1
        require(b >= 2 and m <= 2**(b-1), "small polynomial budget")
        sigma = sum(Q(1, a) for a in p)
        equal(1-Q(1, b)-sigma, target, "positive height coefficient")
        equal((1-Q(1, b))*Q(b, b-1), 1, "slope normalization")
        # A genuinely vanishing signed sum, with coefficient primes allowed.
        z = (2, 3, 5, 1)
        c = (1, 1, 1, -sum(a**e for a, e in zip(z[:3], p[:3])))
        terms = [a*x**e for a, x, e in zip(c, z, p)]
        equal(sum(terms), 0, "diagonal sum")
        equal(gcd(*terms), 1, "term gcd")
        check_order_budget(c, z, p)
        if len(set(p)) == 1:
            check_order_budget(c, tuple(6*a for a in z), p)
        print(f"PASS p={p} B={b} sigma={sigma} margin={target} size and local order budget")


def polynomial(coefficients, u, v):
    return sum(a*u**i*v**j for (i, j), a in coefficients.items())


def browkin_brzezinski():
    first = {(0, 2): 1, (1, 0): 4, (2, 0): 4, (1, 1): 4}
    last = {(0, 2): 1, (1, 0): -4}
    for poly, norm, size in ((first, 13, 4), (last, 5, 3)):
        equal(sum(map(abs, poly.values())), norm, "coefficient norm")
        equal(max(i+j for i, j in poly), 2, "total degree")
        require(2 <= size and 2**(size-1) < norm <= 2**size, "witness size")
    for k in range(1, 21):
        x = ((2**k-1)**2, -(2**(2*k)), 2**(k+1), -1)
        require(all(x) and sum(x) == 0 and gcd(*x) == 1, f"BB primitivity {k=}")
        equal(x[2]**2, 4*x[1]*x[3], "homogeneous sign")
        for poly, denominator in ((first, x[0]), (last, x[3])):
            equal(polynomial(poly, Q(x[1], denominator), Q(x[2], denominator)), 0, "BB relation")
        height = max(map(abs, x))
        rad = prod(prime_divisors(prod(x)))
        equal(height, 2**(2*k), "BB maximum")
        require(rad <= 2**(k+1), "BB radical")
        require(4*height >= rad**2, "BB logarithmic inequality after exponentiation")
        if k == 2:
            equal((height, rad), (16, 6), "BB finite-k correction")
            require(height < rad**2, "finite-k loss is necessary")
    print("PASS BB k=1..20, both charts, sizes 4 and 3, primitive, 4*max >= radical^2")


def exact_root(n, p):
    """Binary search avoids relying on the construction's proposed root exponents."""
    require(n > 0 and p > 0, "invalid root")
    low, high = 1, 1 << ((n.bit_length()+p-1)//p)
    while low < high:
        mid = (low+high)//2
        if mid**p < n:
            low = mid+1
        else:
            high = mid
    equal(low**p, n, f"perfect {p}-th power")
    return low


def nonprimitive_grid():
    exponents = (4, 5, 6, 7)
    grid = set()
    for s, t in product(range(1, 7), repeat=2):
        r = s*s + t + 1
        multiplier = s**210 * t**84 * r**300
        require(multiplier > 1, "trivial multiplier")
        targets = (multiplier*s*s, multiplier*t, multiplier, multiplier*r)
        roots = [exact_root(a, p) for a, p in zip(targets, exponents)]
        require(all(a > 0 for a in roots), "nonpositive root")
        x, y, z, w = roots
        equal(x**4+y**5+z**6, w**7, "mixed powers")
        terms = (x**4, y**5, z**6, -w**7)
        equal(gcd(*terms), multiplier, "common term factor")
        require(gcd(*roots) > 1, "mixed bases accidentally primitive")
        ratios = tuple(Q(a, terms[2]) for a in terms)
        equal(ratios, (s*s, t, 1, -r), "projective ratios")
        grid.add(ratios[:2])
    equal(len(grid), 36, "distinct ratio pairs")
    print("PASS CRT 6x6 positive grid, 144 independent exact roots, gcd and projective ratios")


def main():
    check_source()
    track_one()
    case_four()
    hyperplane_minors()
    margins()
    browkin_brzezinski()
    nonprimitive_grid()
    print("PASS ALL finite exact-rational checks")


if __name__ == "__main__":
    main()
