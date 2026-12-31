"""Independent rational tests for the retracing and feedback statements.

The planar norm test splits a real map into complex-linear and conjugate
parts. Stability uses a discrete Lyapunov equation. The six interior
potentials come from edge incidence data. No other project file is read.
"""

from fractions import Fraction as Q
from itertools import product


def demand(truth, *case):
    if not truth:
        raise ArithmeticError(case)


def solve(rows):
    """Gauss-Jordan on a square augmented system. None means no unique solution."""
    a = [list(map(Q, row)) for row in rows]
    for i in range(len(a)):
        pivot = next((k for k in range(i, len(a)) if a[k][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for k, row in enumerate(a):
            if k != i and row[i]:
                a[k] = [v - row[i] * w for v, w in zip(row, a[i])]
    return tuple(row[-1] for row in a)


# Matrices are stored by columns, the images of the two coordinate probes.
basis = ((1, 0), (0, 1))


def act(frame, point):
    (a, c), (b, d) = frame
    x, y = point
    return a*x + b*y, c*x + d*y


def area(x, y):
    return x[0]*y[1] - x[1]*y[0]


def norm2(x):
    return x[0]**2 + x[1]**2


def adjoint(frame):
    return tuple(zip(*frame))


def dual_frame(frame):
    (a, c), (b, d) = frame
    w = Q(1, area(*frame))
    return ((d*w, -b*w), (-c*w, a*w))


def traverse(frame, rates, point):
    image = act(frame, point)
    filtered = tuple(h*v for h, v in zip(rates, image))
    return act(adjoint(dual_frame(frame)), filtered)


def expands(columns):
    # For z -> A z + B conjugate(z), max on the unit circle is |A|+|B|.
    (a, c), (b, d) = columns
    four_a2 = norm2((a+d, c-b))
    four_b2 = norm2((a-d, c+b))
    gap = 4 - four_a2 - four_b2
    return gap < 0 or gap**2 < 4*four_a2*four_b2


def outside(columns):
    """True if at least one eigenvalue has modulus above one."""
    twice_center = columns[0][0] + columns[1][1]
    det = area(*columns)
    disc = twice_center**2 - 4*det
    if disc < 0:
        return det > 1
    return abs(twice_center) > 2 or disc > (2-abs(twice_center))**2


def steering():
    quarter = ((0, 1), (-1, 0))
    rotations = [quarter, ((Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5)))]
    symmetric = ((2, 1), (1, 1))
    rates = Q(3, 4), Q(1, 4)
    demand(traverse(symmetric, rates, basis[0]) == (Q(5, 4), -1), "normal U")
    demand(traverse(symmetric, (1, Q(1, 2)), basis[0]) == (Q(3, 2), -1), "endpoint")
    mixed = tuple(traverse(((5, 2), (2, 1)), rates, (rates[0]*x, rates[1]*y))
                  for x, y in basis)
    demand(outside(mixed) and 1-mixed[0][0]-mixed[1][1]+area(*mixed) == Q(-151, 256),
           "second damping can cause spectral growth")
    count = boundary = switches = 0
    damp = [Q(j, 7) for j in range(1, 8)] + [Q(3, 5), Q(5, 13), Q(1, 5)]
    for r, t in product(damp, repeat=2):
        for frame in rotations + [((6, 8), (-8, 6)), ((6, -4), (8, 3))]:
            demand(not expands(tuple(traverse(frame, (r, t), v) for v in basis)),
                   "commuting row metric", frame, r, t)
        for s in (*range(-5, 6), Q(24, 7), Q(-24, 7)):
            frame = ((1, 0), (s, 1))
            pair = dual_frame(frame)
            result = tuple(traverse(frame, (r, t), v) for v in basis)
            second = tuple(traverse(pair, (r, t), y) for y in result)
            demand(second == tuple(act(adjoint(result), y) for y in result),
                   "dual pass", r, t, s)
            demand(not outside(result) and outside(second) == expands(result),
                   "iteration", r, t, s)
            if r == t:
                demand(result == ((r, 0), (0, t)) and not expands(result), "scalar")
            if r == t == 1:
                demand(result == second == basis, "inviscid")
            gap = (1-r*r)*(1-t*t) - s*s*(r-t)**2
            demand(expands(result) == (gap < 0), "single", r, t, s)
            if not gap and r != t and s:
                boundary += 1
            again = tuple(traverse(frame, (r, t), (r*x, t*y)) for x, y in basis)
            demand(expands(again) == ((1-r**4)*(1-t**4) < (s*t*(r-t))**2)
                   and not outside(again), "double", r, t, s)
            for rot in rotations:
                switched = tuple(act(rot, v) for v in result)
                co, si = rot[0]
                demand(outside(switched) == (abs((r+t)*co+s*(r-t)*si) > 1+r*t),
                       "rotation", r, t, s, rot)
                switches += 1
            # Canonical pairing in the cotangent lift on two independent test vectors.
            for e, f in product(range(2), repeat=2):
                x, y = result[e], dual_frame(result)[f]
                demand(sum(j*k for j, k in zip(x, y)) == int(e == f), "lift")
            count += 1
    demand(boundary >= 2, "missing nontrivial equality")
    print("A/C4", count, "frames,", boundary, "oblique equalities,", switches, "switches")
    print("Null 1 inviscid identity, including alternating transports")
    print("Null 2 scalar and orthogonal pass. Normal U alone fails at (5/4,-1)")


def all_diagonal():
    # Only the limiting corner probes use zero damping entries. The theorem
    # on strictly positive entries follows by continuity, as in the audit.
    frames = singles = doubles = spectra = cases = 0
    probes = [(1, 0), (0, 1), (1, 1), (Q(2, 5), 1), (1, Q(2, 5)),
              (Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4))]
    for a, b, c, d in product(range(-2, 3), repeat=4):
        frame = ((a, c), (b, d))
        det = area(*frame)
        if not det:
            continue
        frames += 1
        cross = Q(b*c, det)
        h = Q(a*a*(c*c+d*d), det*det)
        j = Q(d*d*(a*a+b*b), det*det)
        always_one = a*c+b*d == 0
        always_two = max(h, j) <= 1
        singles += int(always_one)
        doubles += int(always_two)
        bounded = -2 <= cross <= 0
        spectra += int(bounded)
        one_ok = two_ok = radius_ok = True
        for r, t in probes:
            single = tuple(traverse(frame, (r, t), v) for v in basis)
            two = tuple(traverse(frame, (r, t), (x*r, y*t)) for x, y in basis)
            one_ok &= not expands(single)
            two_ok &= not expands(two)
            radius_ok &= not outside(two)
            left = 1 - sum(map(norm2, two)) + area(*two)**2
            quadratic = (h-1)*r*r+2*cross*r*t+(j-1)*t*t
            demand(left == (1-r**4)*(1-t**4)-(r-t)**2*quadratic, "two-pass gap")
            demand(outside(two) == (abs(r*r+t*t+cross*(r-t)**2) > 1+(r*t)**2),
                   "spectral branch")
            cases += 1
        demand((one_ok, two_ok, radius_ok) == (always_one, always_two, bounded),
               "uniform tests", frame)
    demand(spectra > doubles > singles > 0, "distinct classifications")
    print("All diagonal", frames, "frames,", cases, "probes, uniform passes",
          singles, doubles, spectra)


def coefficients():
    # Identity by interpolation. Degrees in (z,k) are at most (8,3).
    for z, k in product(range(9), range(4)):
        u = z+1
        A = (u+1)**2+k
        B = (u*u+1)**2+k*z*z
        N = (u+1)*(u*u+1)+k
        demand(N*N-A*B == k*(4+k+4*z-(4+k)*z*z-6*z**3-2*z**4), "forward coefficients")
        A = (u+1)**2+k*u*u
        B = (u*u+1)**2+k*u*u*z*z
        N = (u+1)*(u*u+1)+k*u**3
        da = 2*(u+1+k*u)
        db = 4*u*(u*u+1) + 2*k*u*z*(u+z)
        dn = (u*u+1)+2*u*(u+1)+3*k*u*u
        coeff = (4*(4+k), 52+12*k-k*k, 48-6*k*k, -8-40*k-15*k*k,
                 -40-62*k-20*k*k, -27-42*k-15*k*k, -8-14*k-6*k*k, -(1+k)**2)
        demand(2*dn*A*B-N*(da*B+A*db) == 2*k*sum(v*z**i for i, v in enumerate(coeff)),
               "reverse coefficients", z, k)
    print("A4 polynomial identities on the full 9 by 4 interpolation grid")


def pause():
    # At determinant one let T be the sum of squared entries, slope
    # d(log norm)/d(log u) = u T' / (2 sqrt(T^2-4)). Differentiate T directly.
    tests = 0
    for u, k, reverse in product((Q(17, 16), Q(9, 8), Q(7, 5), Q(4), Q(15)),
                                 (0, 1, Q(16, 9), 12, 16, 81), (False, True)):
        z = u-1
        shear = z if reverse else z/u
        diff = 1 if reverse else 1/u**2
        trace = u**2 + u**-2 + k*shear**2
        rate = u**2 - u**-2 + k*shear*diff*u
        scale = u**2 if reverse else 1
        first = (u+1)**2 + k*scale
        second = (u*u+1)**2 + k*scale*z*z
        top = (u+1)*(u*u+1) + k*(u**3 if reverse else 1)
        demand(rate > 0 and rate**2*first*second == top**2*(trace**2-4),
               "second slope", u, k, reverse)
        if k == 16 and not reverse and u <= Q(9, 8):
            demand((rate**2 > 4*(trace**2-4)) == (u == Q(17, 16)), "peak bracket")
        tests += 1
    for v, gain in [(Q(99, 100), False), (Q(9, 10), True), (Q(4, 5), False)]:
        frame = ((1, 0), (Q(4, 3), 1))
        for r, t in [(v**9, v), (v, v**9)]:
            out = tuple(traverse(frame, (r, t), (x*r, y*t)) for x, y in basis)
            demand(expands(out) == (gain and r < t), "order", v, r)
    # For p=2 and h²=10 use w=sinh²(x). Squared derivative comparison
    # is 10(1+w) ? 4(1+10w). Crossing compares 10w with sinh²(2x).
    for w in (Q(1, 8), Q(1, 5), Q(1), Q(3, 2), Q(2)):
        demand((10*(1+w) > 4*(1+10*w)) == (w < Q(1, 5)), "one-pass derivative")
        demand((10*w > 4*w*(1+w)) == (w < Q(3, 2)), "one-pass crossing")
    # Squared peak times exp(4x) must be (sqrt(3)+sqrt(2))^2.
    def radical_product(x, y):
        a, b = x
        c, d = y
        return a*c+6*b*d, a*d+b*c

    exp2x = Q(7, 5), Q(2, 5)
    square_peak = Q(29, 25), Q(6, 25)
    demand(radical_product(square_peak, radical_product(exp2x, exp2x)) == (5, 2),
           "radical coefficients")
    print("A3/A4", tests, "slope checks, peak and reversed-order window")


def graph(contacts):
    # Ground is -1. Nodes 6,7 receive the boundary basis probes.
    edges = []
    for i, weights in enumerate(contacts):
        n = 3*i
        edges.extend([(n, n+1, 3), (n+1, n+2, 3), (n+2, -1, 3)])
        edges.extend((n, j+6, weight) for j, weight in enumerate(weights))
    lap = [[0]*8 for _ in range(6)]
    for u, v, w in edges:
        for a, b in [(u, v), (v, u)]:
            if 0 <= a < 6:
                lap[a][a] += w
                if b >= 0:
                    lap[a][b] -= w
    result = []
    for j in (6, 7):
        potentials = solve([row[:6]+[-row[j]] for row in lap])
        demand(potentials is not None, "Dirichlet uniqueness")
        result.append(tuple(potentials[i]-potentials[i+1] for i in (0, 3)))
    return tuple(result)


def lyapunov(a, q, g):
    # M^T P M - P = -I, solved on the three independent symmetric entries.
    sol = solve([[1-a*a, 2*a*g, -g*g, 1],
                 [-a, 1+g-a*q, g*q, 0],
                 [-1, -2*q, 1-q*q, 1]])
    if sol is None:
        return False
    x, y, z = sol
    return x > 0 and x*z > y*y


def stability():
    count = stable = 0
    for i, j in product(range(1, 11), range(8)):
        a, q = 1+Q(i, 8), Q(j, 8)
        lo, hi = (a-1)*(1-q), 1-a*q
        for g in sorted({lo, hi, 2*lo, (lo+hi)/2, *[Q(k, 16) for k in range(-4, 21)]}):
            count += 1
            good = lyapunov(a, q, g)
            demand(good == (lo < g < hi), "Lyapunov", a, q, g)
            if not good:
                continue
            stable += 1
            _, dc = solve([[1-a, -1, 0], [g, 1-q, 1]])
            demand((abs(dc)*(1-q) < 1) == (2*lo < g < hi)
                   and abs(dc)*(2-a-q) > a-1, "DC floor", a, q, g)
            # Period-four steady state for drive (1,0,-1,0) is antiperiodic
            # after two ticks. Compare squared outputs over its first half.
            x, y = solve([[1+a*a-g, a+q, -1], [-g*(a+q), 1+q*q-g, -q]])
            y1 = q*y-g*x+1
            demand((y*y+y1*y1)*(1+q*q) > 1, "quarter cycle")
            for c in (0, (1-a)/g, -a/(1+a*a), Q(1, 7)):
                _, level = solve([[1-a, -1, c], [g, 1-q, 1]])
                demand((g-lo)*level == 1-a-g*c, "mismatch")
                # Feed a unit impulse through the closed loop and the inverse
                # open filter. The first three samples already exceed unit energy.
                x1, y1 = c, 1
                x2, y2 = a*x1+y1, q*y1-g*x1
                y3 = q*y2-g*x2
                energy = y1*y1 + (y2-q*y1)**2 + (y3-q*y2)**2
                demand(energy >= 1 + g*g/(1+a*a), "broadband")
    demand(stable > 0, "empty stability sample")
    print("B2", count, "Lyapunov systems,", stable, "stable with frequency cost")


def transmission():
    remote = graph([(2, 1), (1, 2)])
    blind = graph([(Q(3, 2), Q(3, 2))]*2)
    demand(area(*blind) == 0 and area(*remote) != 0, "addressability")
    for d, e in product(range(-7, 8), repeat=2):
        boundary = (8*d-4*e, 8*e-4*d)
        demand(act(remote, boundary) == (d, e), "dropping")
        demand(act(blind, boundary) == ((d+e)*Q(1, 2),)*2, "equal contacts")

    a, q = Q(5, 4), Q(1, 4)
    frame = ((1, 0), (3, 1))
    rates = Q(1, 2), Q(1, 8)
    tap = traverse(frame, rates, (0, 1))
    g = Q(4, 9)*tap[0]
    demand(norm2(tap) > 1 and g == Q(1, 2) and lyapunov(a, q, g), "C1")
    demand(not lyapunov(a, q, g/4) and not lyapunov(a, q, 2*g), "port scale")
    samples = []
    for sign in (1, 0, -1):
        x = y = 0
        z = 3
        for tick in range(24):
            drops = act(remote, (4*(x+z), 4*(x-z)))
            value, _ = traverse(frame, rates, (0, sum(drops)*Q(1, 2)))
            x, y, z = a*x+y, q*y+1-sign*Q(4, 9)*value, z/a
            if tick == 2:
                samples.append(y)
        if sign == -1:
            demand(y > 100, "unstable wrong sign")
        elif sign == 0:
            demand(1 < y < Q(4, 3) and x > 100, "open channel")
    demand(samples == [Q(13, 16), Q(21, 16), Q(29, 16)], "step", samples)
    print("B1/C1 225 drop pairs, null 3 step", " ".join(map(str, samples)))

    def energy(x, y):
        return Q(1, 2)*((x+y)**2+y*y)

    for x, y in product(range(-4, 5), repeat=2):
        demand(16*energy(a*x+y, q*y-g*x) == 13*energy(x, y), "metric")
        demand((g*x+(a-1)*y)**2 <= Q(5, 8)*energy(x, y), "dual")
    demand(energy(-Q(1, 2), 1) == Q(5, 8) and Q(13, 16) < Q(10, 11)**2,
           "geometric decay")
    demand(2*11*Q(5, 8)/(g-(a-1)*(1-q)) == 44, "all-horizon bound")

    # Superpose impulse translates. For each interval the exact box maximum
    # equals the one-norm of its coefficients in the independent input samples.
    horizon = 64
    x = y = 0
    partial = [0]
    for n in range(horizon):
        d = int(n == 0)
        partial.append(partial[-1]+y)
        x, y = a*x+y-Q(d, 2), q*y+d-g*x
        demand(5*partial[-1] == 8*x+4*y, "impulse identity", n)
    worst = 0
    for end in range(1, horizon+1):
        for start in range(end):
            amplitude = sum(abs(partial[end-i]-partial[max(0, start-i)])
                            for i in range(end))
            worst = max(amplitude, worst)
    demand(1 < worst < 44, "interval maximum", worst)

    # Test a redundant realization with an unconstrained invisible coordinate.
    # J(h,k,l)=(h-k,k-l). Update differences using the current observations.
    for drive in product((-1, 1), repeat=7):
        h = k = ell = 1
        x = y = 0
        for d in drive:
            drift = 2*ell
            read = q*(k-ell) + d - g*(h-k)
            h, k, ell = drift+read+a*(h-k)+k-ell-Q(d, 2), drift+read, drift
            x, y = a*x+y-Q(d, 2), q*y+d-g*x
            demand((h-k, k-ell) == (x, y), "quotient recurrence")
        demand(ell == 128, "hidden growth")
    print("B3/C2 all 2080 intervals through tick 64, 128 quotient histories")


def registers():
    total = 0
    for width in range(1, 6):
        m = 1 << width
        inv3, inv5 = pow(3, -1, m), pow(5, -1, m)
        for s in range(-4, 6):
            moved = 0
            for a, b in product(range(m), repeat=2):
                # Execute each reversible gate directly, undoing the baseline last.
                x, y = (a+s*b) % m, b
                x, y = 3*inv5*x % m, inv5*y % m
                x = (x-s*y) % m
                x, y = 5*inv3*x % m, 5*y % m
                demand(y == b and (3*(x-a)-2*s*b) % m == 0, "borrowed", width, s)
                moved += int(x != a)
                total += 1
            demand((moved == 0) == (2*s % m == 0), "all words")
            if width == 3 and s in (1, 3, 4):
                frame = ((1, 0), (s, 1))
                result = tuple(traverse(frame, (Q(3, 5), Q(1, 5)), v) for v in basis)
                demand((expands(result), bool(moved)) == (s != 1, s != 4),
                       "metric versus bits")
                demand(5*(result[0][0]+result[1][1]) == 4 and 25*area(*result) == 3,
                       "alternating observations")
    # The clean slice can be fixed pointwise by a nontrivial permutation.
    demand([b ^ ((b & 1) << 1) for b in range(4)] == [0, 3, 2, 1], "scratch")
    demand((((2 ^ 1) & 2) ^ 1) == 3, "lost bit")
    print("A5", total, "borrowed-word traces")


def update(entries, rule, m):
    # Evaluate via Cayley-Hamilton in the span of the identity and A.
    a, b, c, d = entries
    t, det = a+d, a*d-b*c
    alpha, beta = 1, 0
    const = linear = 0
    for degree in range(1, max(rule)+1):
        alpha, beta = -det*beta % m, (alpha+t*beta) % m
        weight = rule.get(degree, 0)
        const += weight*alpha
        linear += weight*beta
    return tuple(n % m for n in (const+a*linear, b*linear, c*linear, const+d*linear))


def restorers():
    def ideal(e, m):
        a, b, c, d = e
        return all(v % m == 0 for v in (a*a+b*c-a, b*(a+d-1), c*(a+d-1), d*d+c*b-d))

    m = 16
    rules = ({2: 3, 3: -2}, {4: 4*pow(3, -1, m), 16: -pow(3, -1, m)})
    # Use each first-round result as a key for both possible next rules.
    images = {}
    for e in product(range(m), repeat=4):
        if not ideal(e, 2):
            continue
        images[e] = [update(e, rule, m) for rule in rules]
        demand(all(ideal(v, 4) for v in images[e]), "precision gain", e)
        if ideal(e, m):
            demand(images[e] == [e, e], "idempotent tilt", e)
    for outputs in images.values():
        for v in outputs:
            demand(all(ideal(w, m) for w in images[v]), "second precision gain")
    demand(len(images) == 32768, "residue count")
    print("C3", len(images), "matrices modulo 16, all four ordered restorations")


def observations():
    for p, k in ((3, 1), (5, 1), (3, 2)):
        step = p**k
        modulus = p*step**2
        for b, precision in [(1, p), (step-1, p*step)]:
            moments = [1+b*(1+step)**j for j in (2, 3, 4)]
            frame = (moments[:2], moments[1:])
            demand(area(*frame) == b*(1+step)**2*step**2, "Hankel determinant")
            hits = 0
            sharp = False
            for point in product(range(modulus), repeat=2):
                if all(x % modulus == 0 for x in act(frame, point)):
                    demand(all(x % precision == 0 for x in point), "Smith floor")
                    sharp |= any(x % (precision*p) != 0 for x in point)
                    hits += 1
            demand(hits == step**2 and sharp, "full kernel", p, k, b)
    # Positive delay mixture. Count each translated unit interval on the line.
    for length in range(1, 13):
        weights = (1, 3, 2, 1, 4)
        coeff = {}
        for delay, w in enumerate(weights):
            for n in range(length):
                coeff[n] = coeff.get(n, 0) + w
                coeff[n-delay] = coeff.get(n-delay, 0) - w
        optimum = sum(map(abs, coeff.values()))
        demand(sum((1 if n >= 0 else -1)*v for n, v in coeff.items()) == optimum
               == 2*sum(w*min(length, i) for i, w in enumerate(weights)), "delay")
    print("Six exact Hankel kernels, twelve positive delay tests")


if __name__ == "__main__":
    steering()
    all_diagonal()
    coefficients()
    pause()
    stability()
    transmission()
    registers()
    restorers()
    observations()
    print("PASS independent finite tests")
