"""Exact cross-checks. Polynomial coefficients run from low to high degree."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, isqrt


checks = Counter()


def check(group, test, case):
    if not test:
        raise ArithmeticError((group, case))
    checks[group] += 1


def trim(poly):
    a = list(poly)
    while a and not a[-1]:
        a.pop()
    return a


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return trim(c)


def derivative(a):
    return trim([i*x for i, x in enumerate(a)][1:])


def remainder(a, b):
    r = a[:]
    while r and len(r) >= len(b):
        k = Q(r[-1], b[-1])
        for j in range(1, len(b)+1):
            r[-j] -= k*b[-j]
        r = trim(r)
    return r


def changes(row, side):
    signs = [p[-1] * side**(len(p)-1) > 0 for p in row]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def real_count(a):
    # Each successive gcd with the derivative removes one copy per root.
    hits = 0
    while len(a) > 1:
        row = [a, derivative(a)]
        while True:
            r = remainder(row[-2], row[-1])
            if not r:
                break
            row.append([-x for x in r])
        hits += changes(row, -1) - changes(row, 1)
        a = row[-1]
    return hits


def circle_count(poly):
    # Expand (X-i)^d P((X+i)/(X-i)) on the whole product.
    d = len(poly)-1
    check("reciprocity", poly == poly[::-1], poly)
    out = [0]*(d+1)
    for j, coeff in enumerate(poly):
        for k in range(j+1):
            for l in range(d-j+1):
                out[d-k-l] += coeff*comb(j, k)*comb(d-j, l)*(-1)**l
    check("real chart", not any(out[1::2]), poly)
    out = trim([x*(-1)**((d-j)//2) for j, x in enumerate(out)])
    return d+1-len(out)+real_count(out)


def eye():
    return ((1, 0), (0, 1))


def mat(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def det(m):
    return m[0][0]*m[1][1]-m[0][1]*m[1][0]


def jacobi(word):
    def apply(x, y):
        for t in reversed(word):
            x, y = t*x-y, x
        return x, y
    return tuple(zip(apply(1, 0), apply(0, 1)))


def characteristic(m):
    a, b = m[0]
    c, d = m[1]
    f = multiply([-a, 1], [-d, 1])
    f[0] -= b*c
    return f


def closed(a, b, s):
    return mat(((1, 0), (-s, 1)), mat(a, mat(((1, 0), (s, 1)), b)))


def sturm_checks():
    grid = [Q(i, 3) for i in range(-10, 11)]
    for ts in combinations_with_replacement(grid, 3):
        poly = [1]
        for t in ts:
            poly = multiply(poly, characteristic(jacobi([t])))
        good = sum(-2 <= x <= 2 for x in ts)
        check("multiplicity", circle_count(poly) == 2*good, ts)
    for n in range(1, 9):
        for t in (-2, 2):
            f = [1]
            for _ in range(n):
                f = multiply(f, [1, -t, 1])
            check("collision", circle_count(f) == 2*n, (t, n))
    # Distinct controls include loss of a pair among repeated line roots.
    for t in (-3, Q(-5, 2), Q(5, 2), 3):
        f = multiply([1, -t, 1], [1, -2, 1])
        check("reject", circle_count(f) == 2, t)
    check("reject", det(((1, 1), (1, 1))) != 1, "singular")


def gap_test(c, b, a):
    # c+bq+aq² in Bernstein coordinates, 0 <= q <= 1.
    endpoints = c, c+b+a
    mixed = b+2*c
    return min(endpoints) >= 0 and (mixed >= 0 or mixed**2 <= 4*c*endpoints[1])


def arc_checks():
    words = [()] + list(product((-2, -1, 0, 1, 2), repeat=2))
    words += [(0, 0, 0), (0, Q(-1, 2), Q(-9, 2))]
    for u, v in product(words, repeat=2):
        a, b = jacobi(u), jacobi(v)
        check("unimodular", det(a) == det(b) == 1, (u, v))
        for k in (-3, Q(3, 2), 4):
            def block(q):
                return characteristic(closed(a, b, k*q))

            # Interpolate from three full matrix evaluations.
            p0, pm, p1 = [-block(q)[1] for q in (0, -1, 1)]
            linear = Q(p1-pm, 2)
            quad = p1-p0-linear
            cert = all(gap_test(2+e*p0, e*linear, e*quad) for e in (-1, 1))
            probes = [0, 1]
            if quad and 0 < (q := Q(-linear, 2*quad)) < 1:
                probes.append(q)
            counts = [circle_count(block(q)) for q in probes]
            check("all pitches", cert == (min(counts) == 2), (u, v, k))
            s = Q(5, 7)
            common = closed(mat(a, b), eye(), s)
            check("common frame", characteristic(common) == characteristic(mat(a, b)), (u, v))
    a, b = map(jacobi, words[-2:])
    for R, pitch in product(range(1, 10), range(-29, 30)):
        s = Q(4*pitch**2, R**2+pitch**2)
        poly = characteristic(closed(a, b, s))
        outside = R**2 < 7*pitch**2 and pitch**2 < 7*R**2
        check("window", circle_count(poly) == (0 if outside else 2), (R, pitch))
    # Compute the change of frame from the two aperture derivatives.
    first = jacobi([4, Q(1, 4), 4, 0])
    second = jacobi([6, Q(-1, 2), Q(-21, 8)])
    for j in range(-36, 37):
        a0 = Q(j, 3)
        change = 2*2*((Q(1, 2)-4/(16+a0*a0))-(Q(1, 2)-Q(1, 4)))
        poly = characteristic(closed(first, second, change))
        check("aperture", poly == characteristic(closed(a, b, 4*change)), j)
        check("chart window", (circle_count(poly) == 0) == (16 < 7*a0*a0 and a0*a0 < 112), j)
    for s in (Q(1, 2), Q(7, 2)):
        check("edge", characteristic(closed(a, b, s)) == [1, -2, 1], s)
    f = characteristic(closed(a, b, 2))
    check("reject", f == multiply([-4, 1], [Q(-1, 4), 1]) and circle_count(f) == 0,
          "endpoint-only test")
    for sigma in (Q(1, 5), Q(4, 5)):
        z = sigma/(1-sigma)
        check("reject", z*z+f[1]*z+1 == 0 and 2*sigma != 1, sigma)


def pascal(n):
    if n == 0:
        return 0
    return sum(comb(n-1-j, j) for j in range((n-1)//2+1))


def metric(R, rho, y, a, x, w):
    # Form the metric tensor from the aperture derivative in R.
    D = R*R+a*a
    c = y*(D-rho*R)/(rho*D)
    v = w/rho-y*(R-rho)*x/(rho*R)
    g = ((1+(rho*c)**2, rho*rho*c), (rho*rho*c, rho*rho))
    check("area", det(g) == rho*rho, (R, rho, y, a))
    return x*x*g[0][0]+2*x*v*g[0][1]+v*v*g[1][1]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))


def geometry():
    for m in range(32):
        x, w = pascal(m+1), pascal(m)
        check("Pascal", x*x+w*w == pascal(2*m+1), m)
        for rho, y, a in product((Q(1, 3), Q(2), Q(7, 4)), (-3, 0, Q(4, 7), 8),
                                 (Q(-4), Q(0), Q(1, 1024), Q(2, 3), Q(5))):
            R = rho+comb(2*(m % 4), m % 4)
            D, b = R**2+a**2, rho*y*x/R
            e = metric(R, rho, y, a, x, w)-pascal(2*m+1)
            case = m, rho, y, a
            check("warp", e*D**2 == a*a*(2*w*b*D+a*a*b*b), case)
            check("bound", abs(e)*R**2 <= a*a*(w*w+2*b*b), case)
            # First and second forms from the embedding at a rational angle.
            c, s = Q(3, 5), Q(4, 5)
            dr, dt = (c, s, 0), (-R*s, R*c, a)
            normal = cross(dr, dt)
            rt, tt = (-s, c, 0), (-R*c, -R*s, 0)
            II = ((0, dot(rt, normal)), (dot(rt, normal), dot(tt, normal)))
            K = det(II)/dot(normal, normal)**2
            check("curvature", K*D**2 == -a*a and abs(K)*R**4 <= a*a, case)
            tangent = tuple(x*i+w*j for i, j in zip(dr, dt))
            check("induced", dot(tangent, tangent)-x*x-(w*R)**2 == (a*w)**2, case)
    check("reject", metric(Q(2), Q(1), -1, Q(1), 1, 1) < 2, "unsigned shear")
    check("reject", metric(Q(2), Q(1), 1, Q(0), 1, 1) != Q(13, 4), "wrong chart")


def rotation(p):
    d = 1+p*p
    x, y = Q(p*p-1, d), Q(2*p, d)
    return ((x, -y), (y, x))


def power(a, n):
    b = eye()
    while n:
        if n % 2:
            b = mat(b, a)
        a = mat(a, a)
        n //= 2
    return b


def prime_checks():
    primes = [p for p in range(2, 32) if all(p % j for j in range(2, isqrt(p)+1))]
    pairs = list(combinations_with_replacement(primes, 2))
    for i in range(1, 6):
        group = pairs[::i]
        least = min(p*q for p, q in group)
        for s in [Q(j, 3) for j in range(-12, 13)] + [Q(3, 2), Q(8, 3), Q(24, 5)]:
            full = True
            for p, q in group:
                f = characteristic(closed(rotation(p), rotation(q), s))
                good = circle_count(f) == 2
                check("prime threshold", good == (p*q*s*s <= (p*q-1)**2), (p, q, s))
                full = full and good
            check("least pair", full == (least*s*s <= (least-1)**2), (least, s))
    # Both lists have least product 6. A larger pair cannot repair a bad block.
    for group in ([(2, 3), (5, 7)], [(11, 13), (2, 3)]):
        f = [1]
        for p, q in group:
            f = multiply(f, characteristic(closed(rotation(p), rotation(q), 3)))
        check("reject", circle_count(f) == 2, group)
    for n in range(13):
        for p in primes:
            m = rotation(p)
            check("translation", mat(power(m, n), power(m, 5)) == power(m, n+5), (n, p))
            check("period", det(power(m, n)) == 1, (p, n))
    return primes[:5]


def gaussian(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def euler_by_subsets(data):
    out = (0, 0)
    for subset in product((0, 1), repeat=len(data)):
        term = (1, 0)
        for used, (p, x, y) in zip(subset, data):
            if used:
                term = gaussian(term, (Q(-x, p), Q(-y, p)))
        out = out[0]+term[0], out[1]+term[1]
    return out


def flow_checks(primes):
    quarter = ((0, -1), (1, 0))
    for steps in ([quarter]*len(primes), [rotation(p) for p in primes]):
        for n in range(17):
            channels = []
            floor = 1
            numerator = (1, 0)
            for p, step in zip(primes, steps):
                (x, _), (y, _) = power(step, n)
                channels.append((p, x, y))
                r = Q(1, p)
                floor *= (1-r)**2
                numerator = gaussian(numerator, (x-r, y))
                # At r = 1/sqrt(p), store p times the local norm
                # as the two coefficients of 1 and sqrt(p).
                centered = p+x*x+y*y, -2*x
                diff = (centered[0]-(p+1), centered[1]+2)
                check("centered chord", diff == (0, (1-x)**2+y*y), (p, n))
                check("centered minimum", diff[1] >= 0 and
                      ((diff[1] == 0) == ((x, y) == (1, 0))), (p, n))
                z = euler_by_subsets(channels)
                norm = dot(z, z)
                check("Schur", norm == dot(numerator, numerator), (p, n))
                check("Euler bound", norm >= floor > 0, (p, n))
                check("rigidity", (norm == floor) ==
                      all(a == 1 and b == 0 for _, a, b in channels), (p, n))
            for a in (Q(-2), Q(0), Q(1, 127), Q(3, 5)):
                R, rho, y = Q(3), Q(2), Q(-4)
                D = R*R+a*a
                baseline = mass = correction = 0
                for p, c, s in channels:
                    x, w = pascal(p+1), pascal(p)
                    b = rho*y*x/R
                    weight = 1-Q(1, p*p)
                    baseline += weight*pascal(2*p+1)
                    correction += weight*b*(2*w*D+a*a*b)
                    v = w/rho-y*(R-rho)*x/(rho*R)
                    lifted = rho*(v+y*(1/rho-R/D)*x)
                    state = gaussian((x, lifted), (c, s))
                    mass += weight*dot(state, state)
                check("weighted flow", (mass-baseline)*D**2 == a*a*correction, (a, n))
    for r in (Q(1, 2), Q(1, 5)):
        for x, y in ((1, 1), (0, 0), (Q(3, 4), Q(1, 4))):
            d = (1-r*x, -r*y)
            z = (x-r, y)
            check("reject", dot(d, d) != dot(z, z), (r, x, y))
    # Equal Euler norms at two different nonminimal phases are possible.
    f = euler_by_subsets([(2, 0, 1)])
    g = euler_by_subsets([(2, 0, -1)])
    check("reject", f != g and dot(f, f) == dot(g, g) > Q(1, 4), "generic level")


def main():
    sturm_checks()
    arc_checks()
    geometry()
    flow_checks(prime_checks())
    for key in sorted(checks):
        print(key, checks[key])
    print("PASS", sum(checks.values()))


if __name__ == "__main__":
    main()
