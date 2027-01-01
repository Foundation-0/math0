#!/usr/bin/env python3
"""Independent exact witnesses. Run from any directory with Python 3.10+.

No network, target imports, input files or random state. Rational results are
serialized as reduced fractions. A test is a named experiment, a check is one
evaluation of require(). Finite experiments do not establish analytic estimates.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, prod
import json


def require(condition, message):
    global checks
    if not condition:
        raise RuntimeError(message)
    checks += 1


def transpose(a):
    return tuple(zip(*a, strict=True))


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in transpose(b)) for row in a)


def add(a, b, k=1):
    return tuple(tuple(x+k*y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det2(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def norms(t):
    """Normalized absolute values over Q by trial division, including infinity."""
    t = Q(t)
    require(t != 0, "zero has no determinant norm here")
    out = {"inf": abs(t)}
    for n, power in [(abs(t.numerator), -1), (t.denominator, 1)]:
        p = 2
        while n > 1:
            if n % p:
                p += 1
                continue
            out[str(p)] = out.get(str(p), Q(1))*Q(p)**power
            n //= p
    return out


def determinant():
    a = ((Q(3, 5), 1), (0, 2))
    b = ((Q(5, 3), -Q(5, 6)), (0, Q(1, 2)))
    require(mm(a, b) == mm(b, a) == eye(2), "two inverse identities")
    factors = norms(det2(a))
    require(prod(factors.values()) == 1, "global cancellation")
    corrupted = dict(factors, inf=Q(12, 5))
    require(prod(corrupted.values()) == 2, "incoherent archimedean comparison")
    x, y = ((0, 1), (0, 0)), ((0, 0), (1, 0))
    # Off-diagonal in the column-ordered adjugate identity.
    comm = add(mm(y, x), mm(x, y), -1)
    require(comm == ((-1, 0), (0, 1)), "cross-column commutator")
    return dict(local=factors, product=1, changed_product=2, commutator=comm)


def logbox(x):
    """Rational enclosure from the atanh series with a geometric remainder."""
    x = Q(x)
    require(x >= 1, "log lower range")
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    low = high = Q(0)
    for u, factor in [(Q(2), k), (x, 1)]:
        v = (u-1)/(u+1)
        t = 2*sum(v**j/j for j in range(1, 13, 2))
        low += factor*t
        high += factor*(t+2*v**13/(13*(1-v*v)))
    return low, high


def curve389():
    f = lambda x: x**3+2*x*x-8*x+2
    require(all(f(a)*f(b) < 0 for a, b in [(-5, -4), (0, 1), (1, 2)]),
            "three real roots")
    require(4*4*389 < 81*81 and abs(f(0)) == 2 and abs(f(1)) == 3,
            "Minkowski cutoff and principal ideals")
    for p in (3, 5, 7):
        require([x for x in range(p) if f(x) % p == 0] == ([1] if p == 3 else []),
                "small prime splitting")
    # Multiplication by theta in the integral power basis.
    t = ((0, 0, -2), (1, 0, 8), (0, 1, -2))
    I, t2 = eye(3), mm(t, t)
    a = add(I, t, -Q(1, 2))
    r = add(add(add(t2, t2), t, 7), I, -6)
    require(mm(a, t2) == add(add(I, t2, 2), t, -4), "descent unit")
    require(mm(a, mm(r, r)) == add(add(I, I, 12), t, 2), "twist square identity")
    require((33**2 == 13**3-4*13**2-32*13-16) and 33 % 8 == 1, "twist points")
    boxes = []
    for a, target, lower, upper in [(0, (114, 121), 324, 360),
                                    (1, (1431, 961), 468, 520),
                                    (-1, (47503, 16641), 677, 740)]:
        x = Q(a)
        for _ in range(2):
            # tangent slope on Y^2=x^3+x^2-2x+1/4
            x = (3*x*x+2*x-2)**2/(4*x**3+4*x*x-8*x+1)-1-2*x
        A, D = x.numerator, x.denominator
        require((A, D) == target, "tangent doubling twice")
        lo = logbox(A*A+Q(4, 3)*D*D)[0]/32
        hi = (logbox(max(A, D))[1]+logbox(17)[1]/3)/16
        require(Q(lower, 1000) < lo <= hi < Q(upper, 1000), "height interval")
        boxes.append((Q(lower, 1000), Q(upper, 1000)))
    for i in range(3):
        require(boxes[i][1] < sum(boxes[j][0] for j in range(3) if i != j),
                "monotone Gram box")
    h, k, l = [b[0] for b in boxes]
    gram = h*k-(h+k-l)**2/4
    require(gram > Q(147, 1000), "regulator lower bound")
    require(logbox(2)[0] > max(hh for _, hh in boxes[:2]), "rounding radius")
    allowed = [a for a in range(-2, 3) if a*a+Q(4, 3) < 4]
    require(allowed == [-1, 0, 1], "primitive remainder")
    for a in allowed:
        require(a**3+a*a-2*a in (0, 2), "two integral ordinates")
    # 3.14 < pi, 2.71 < exp(1), external elementary lower bounds.
    require(2*Q(314, 100)**2 > Q(44, 10)**2, "oval estimate")
    bound = 389/(4*Q(314, 100)**2*Q(271, 100)*Q(44, 10)*Q(147, 1000))
    possible = [m*m for m in range(1, 10, 2) if m*m < bound]
    require(bound < 9 and possible == [1], "odd square sieve")
    return dict(height_boxes=boxes, lower_corner=gram, strict_size_bound=bound,
                odd_squares=possible, input="rank two, descent, height and analytic inequalities, square order")


def columns():
    # Fixed columns (2,1),(1,-1), vary the second column on each plane.
    def values(s, t):
        return det2(((2, 3), (1, 2-s))), det2(((1, 3-t), (-1, 2)))
    grid = range(-3, 4)
    free = {values(s, t) for s in grid for t in grid}
    tied = {values(s, s) for s in grid}
    require(len(free) == 49 and len(tied) == 7, "translation rank")
    require(all(x-2*y+9 == 0 for x, y in tied), "diagonal relation")
    require(any(x-2*y+9 != 0 for x, y in free), "independent directions")
    require(all(1-2*m < -2 and (1-2*m) % 2 for m in range(2, 13)), "weights")
    # Strict mesh condition. With moving denominators convergence is insufficient.
    for b in range(1, 13):
        require([k for k in range(2*b+1) if abs(Q(k, b)-1) < Q(1, b)] == [b],
                "sample gap")
    return dict(free=len(free), diagonal=len(tied), relation="x-2y+9")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def projective(q):
    return [v for v in product(range(q), repeat=3)
            if next((x for x in v if x), 0) == 1]


def flag_energy(normals):
    """Strike functional on subspaces of F5^3 with indicator-plane scores.
    Test all 31 lines and all 31 planes, plus 0 and V. Integrate the maximum
    of the four affine lines exactly on [0,1]; the negative baseline cancels.
    """
    points = projective(5)
    require(len(points) == 31, "projective count")
    def scale(v):
        a = next(i for i in v if i % 5)
        return tuple(x*pow(a, -1, 5) % 5 for x in v)
    n = len(normals)
    d1 = max(Q(sum(dot(x, a) % 5 == 0 for a in normals), n) for x in points)
    d2 = max(1+Q(sum(x == scale(a) for a in normals), n) for x in points)
    ds = [Q(0), d1, d2, Q(2)]
    knots = {Q(0), Q(1)}
    for i, a in enumerate(ds):
        for j in range(i):
            t = (a-ds[j])/(i-j)
            if 0 < t < 1:
                knots.add(t)
    def strike(t):
        return max(a-i*t for i, a in enumerate(ds))
    ordered = sorted(knots)
    energy = sum((b-a)*(strike(a)+strike(b)) for a, b in zip(ordered, ordered[1:]))
    return energy, ds


def prime_graph():
    # Fixed sink. The four formal edge labels t give the column (t,1,t^2).
    # Use actual primes congruent to t^2, with signed lifts for the odd trace.
    edges = [(11, 1), (31, -1), (19, 2), (29, -2)]
    for p, t in edges:
        require(p % 5 == t*t % 5 and all(p % i for i in range(2, p)),
                "even edge label")
    response = sum(t*(p % 5) for p, t in edges)
    broken = sum(t*t for p, t in edges)
    require((response, broken) == (0, 10), "odd trace against even vs odd")
    # k=1. Source observation forgets v=t*m, reveals x0-m, x1-P(W)m.
    # Three source sides. Derive normals by enumerating the zero fibers.
    result = {}
    for mode in ["initial", "even", "broken"]:
        normals = []
        for p, t in edges[:3]:
            w = {"initial": 0, "even": p % 5, "broken": t}[mode]
            cells = Counter()
            kernel = set()
            for v, x, y in product(range(5), repeat=3):
                m = v*pow(t, -1, 5) % 5
                key = ((x-m) % 5, (y-w*m) % 5)
                cells[key] += 1
                if key == (0, 0):
                    kernel.add((v, x, y))
            require(len(cells) == 25 and set(cells.values()) == {5}, "free word")
            require(kernel == {(t*m % 5, m, w*m % 5) for m in range(5)}, "fiber")
            normals.append(next(u for u in kernel if u[1] == 1))
        result[mode] = flag_energy(normals)
    energies = [v[0] for v in result.values()]
    require(energies == [Q(3, 2), Q(4, 3), Q(3, 2)], "energy and lost gap")
    require(energies[0]-energies[1] == Q(1, 2)-Q(1, 3), "omission formula")
    # A complete period annihilates any discrete derivative; one missing edge need not.
    f = [1, 4, 0, 2, 3]
    change = [f[(i+1) % 5]-x for i, x in enumerate(f)]
    require(sum(change) == 0 and sum(change[:-1]) == 2, "phase average")
    return dict(energy_and_best_intersections=result, gap=energies[0]-energies[1],
                broken_gap=energies[0]-energies[2], responses=[response, broken],
                period_deltas=change, scope="finite flags and parity, no prime asymptotics")


def parameters():
    # Rational trace specialization. n=log_q X. Test strict choices for each eps.
    cases = []
    for r, eps in product([1, 4, 16], [Q(1, 4), Q(1, 20), Q(1, 100)]):
        sigma = eps/3
        eta = sigma/(2*r)
        kappa = eta/2+eta/2
        k = int(3/eta)+1
        N = r+k+1
        gamma = sigma-r*kappa
        gap = sigma*(1/(N-gamma/sigma)-Q(1, N))
        require(k*eta > 3 and eta/2+sigma < eps and gamma > 0 and gap > 0,
                "strict allocation inequalities")
        cases.append([r, eps, sigma, eta, k, gap])
    return dict(columns=["rank", "eps", "sigma", "eta", "k", "gap"], rows=cases)


def transport():
    # Dual accounting in the cheaper-half proof. Use integer lengths,
    # expand into unit tickets as a second oracle for weighted splitting.
    weights = (1, 2, 3, 4)
    count = split = 0
    for costs in product(range(4), repeat=4):
        data = sorted((Q(c, w), w) for c, w in zip(costs, weights))
        tickets = [ratio for ratio, weight in data for _ in range(weight)]
        median = tickets[4]
        low, high = sum(tickets[:5]), sum(tickets[5:])
        dev = sum(abs(c-median*w) for c, w in zip(costs, weights))
        require(high-low == dev and 2*low == sum(costs)-dev, "median split")
        total = 0
        for ratio, weight in data:
            if total < 5 < total+weight:
                split += 1
                require((5-total)*ratio <= max(costs), "one fractional edge loss")
            total += weight
        count += 1
    require(0 < split < count, "split and exact half")
    # Translated readings with a genuine half-open round.
    def nearest(x):
        return (2*x.numerator+x.denominator)//(2*x.denominator)
    require((nearest(Q(-1, 2)), nearest(Q(1, 2))) == (0, 1), "half-open tie rule")
    fibers = 0
    for W in [Q(-1, 2), Q(0), Q(1, 2)]:
        coeff = 1+W+W*W
        sizes = Counter((x-nearest(coeff*m)) % 25 for x in range(25) for m in range(25))
        require(len(sizes) == 25 and set(sizes.values()) == {25}, "rounded translation")
        fibers += len(sizes)
    # A shared image rank on the whole side need not give arbitrary erasure:
    # e1,e1,e2,e2 has the same full rank as e1,e2,e1,e2.
    vectors = [(1,0),(1,0),(0,1),(0,1)]
    require(det2((vectors[0], vectors[2])) == 1 and det2(vectors[:2]) == 0,
            "aggregate rank misses chosen edges")
    return dict(median_cases=count, fractional_edges=split, rounded_fibers=fibers,
                full_rank=2, selected_rank=1)


def fixed_level():
    # One head and echo, d0=I, d=diag(0,1), h0=I from echo to head.
    d = ((0, 0), (0, 1))
    x = add(eye(2), d, -1)
    j = ((1,), (0,))
    b = mm(j, transpose(j))
    u = mm(transpose(j), x)
    require(mm(b, b) == b and mm(d, b) == mm(b, d), "subcomplex")
    require(mm(u, j) == eye(1) and mm(j, u) == mm(b, x), "paired retraction")
    bad = ((1, 1), (0, 0))
    require(mm(bad, bad) == bad and mm(d, bad) != mm(bad, d), "commutation matters")
    # Base 2: rates log 2 and 3 log 2, depth N^2. 4^-N < exp(-N).
    for n in range(1, 33):
        depth = n*n
        a = 2**n
        old = Q(a, 2**isqrt(depth))
        new = Q(a, 2**(3*isqrt(depth)))
        require(old == 1 and new == Q(1, 4**n), "loss of germ")
    # Finite precision quotient Z/8 -> Z/4 on the first component, fixed image lost.
    lives = {(a, 0) for a in range(8)}
    require(len({(a % 4, b) for a, b in lives}) == 4 and (4, 0) in lives, "kernel loss")
    return dict(fixed_counts=[8, 4], ratio_at_32=new, restricted_dimension=1)


def walsh_glue():
    # Compare the direct character matrix against recursive integral descent.
    # Passing the first butterfly can still fail at the next one.
    def split(v):
        if len(v) == 1:
            return True
        lo, hi = v[:len(v)//2], v[len(v)//2:]
        if any((x-y) % 2 for x, y in zip(lo, hi)):
            return False
        return all(split(tuple((x+s*y)//2 for x, y in zip(lo, hi))) for s in (1, -1))
    def spectrum(v):
        return tuple(sum(a*(-1)**((i & j).bit_count()) for j, a in enumerate(v))
                     for i in range(len(v)))
    counts = []
    for n in [2, 4, 8]:
        passed = 0
        for y in product((-1, 1), repeat=n):
            integral = all(x % n == 0 for x in spectrum(y))
            require(integral == split(y), "recursive inverse lattice")
            passed += integral
        require(passed == 2*n, "integral sign spectra")
        counts.append(passed)
    require(not split((1, 1, 1, -1)), "pairwise congruences insufficient")
    mixed = (1,)*255+(-1,)
    require(spectrum(mixed)[0] == 254 and not split(mixed), "256-way gluing obstruction")
    # In the normalized convention H/16, require divisibility by 16 instead of 256.
    bent = tuple((-1)**(((i >> 4) & i).bit_count()) for i in range(256))
    require(set(map(abs, spectrum(bent))) == {16}, "flat sign spectrum")
    require(not split(bent), "normalization matters")
    return dict(sign_inputs=[4, 16, 256], integral=counts,
                bad_constant=254, bent_magnitudes=[16], normalization=16)


def trace_norm():
    # On the cyclic e-letter quotient s^e=1 the n-term norm has all
    # columns equal to (n/e)*ones. Compute its rank and elementary divisor.
    data = []
    for n in [3, 4, 5, 8, 9, 16, 25, 27]:
        e = gcd(n, 2)
        m = tuple(tuple(sum((j+a) % e == i for a in range(n))
                        for j in range(e)) for i in range(e))
        require(len(set(m)) == 1 and all(x == n//e for row in m for x in row),
                "norm matrix")
        require(gcd(*(x for row in m for x in row)) == n//e, "norm content")
        data.append([n, e-1, n//e])
    return dict(n_free_torsion=data, input="full order presentation")


def gluing():
    sizes = {}
    for n in [2, 3, 4, 5, 8, 9, 16, 25, 32]:
        pairs = set(product(range(n), repeat=2))
        image = {((a+b) % n, (a-b) % n) for a, b in pairs}
        require(image == {(x, y) for x, y in pairs if (x-y) % gcd(2, n) == 0},
                "sign fiber product")
        sizes[n] = len(image)
    # formal units 1,1+U in the truncated parity quotients (Z/4)[U]/U^2
    units = [(a, b) for a, b in product(range(4), repeat=2) if a % 2]
    allowed = {((a+c) % 4, (a-c) % 4) for a, c in product(range(4), repeat=2)}
    glued = {(x, y) for x, y in product(units, repeat=2)
             if all(pair in allowed for pair in zip(x, y))}
    require(((1, 0), (1, 1)) not in glued and ((1, 0), (1, 2)) in glued,
            "unit coefficients do not glue automatically")
    require(len(glued) == 32, "gluable unit count")
    # Conjugate unit phases with identical norm and identical pair product.
    require(3**2+4**2 == 5**2 and (3, 4) != (3, -4), "phase ambiguity")
    a, b = eye(2), ((0, 1), (1, 0))
    require([list(map(sum, m)) for m in (a, transpose(a), b, transpose(b))]
            == [[1, 1]]*4 and a != b, "marginals forget joint roots")
    # Exact norm argument: two distinct high ramification indices, degrees >=0.
    possible = [(u, v, x, y) for u, v in product(range(-3, 4), repeat=2)
                for x, y in product(range(5), repeat=2)
                if all(e*(u+v)+x+y == 0 for e in (8, 16))]
    require(len(possible) == 7 and all(x == y == 0 for _, _, x, y in possible),
            "degrees disappear but valuations may cancel")
    require(sum(u == v == 0 for u, v, _, _ in possible) == 1, "per-branch unit gate")
    return dict(image_counts=sizes, unit_pairs=len(units)**2, gluable=len(glued),
                norm_only=len(possible), unit_filtered=1, phase=["(3+4i)/5", "(3-4i)/5"])


def hadamard():
    for n in (64, 256):
        rows = [tuple((-1)**((i & j).bit_count()) for j in range(n)) for i in range(n)]
        # Orthogonality by direct Gram evaluation, independent of butterfly routines.
        for i, v in enumerate(rows):
            require(all(dot(v, w) == (n if i == j else 0) for j, w in enumerate(rows)),
                    "Walsh Gram")
        require({sum(row) for row in rows} == {0, n}, "character sum")
    x = tuple((i % 7)-3 for i in range(256))
    y = tuple((i % 5)-1 for i in range(256))
    a, b = [tuple(dot(r, v) for r in rows) for v in [x, y]]
    plus = tuple(Q(u+v, 2) for u, v in zip(a, b))
    minus = tuple(Q(u-v, 2) for u, v in zip(a, b))
    require(dot(plus+plus, minus+tuple(-t for t in minus)) == 0, "sector separation")
    require(tuple(l+r for l, r in zip(plus, minus)) == a, "first reconstruction")
    require(tuple(l-r for l, r in zip(plus, minus)) == b, "second reconstruction")
    # Concrete FP16 levels from Dory's 16-code table. Hold scale at 1.
    positive = [Q(k, 2048) for k in (263, 795, 1345, 1930, 2572, 3314, 4236, 5596)]
    levels = sorted(positive+[-v for v in positive])
    data = (Q(1, 8), Q(3, 8), -Q(1, 2))
    codes = [min(levels, key=lambda t: abs(t-z)) for z in data]
    require(sum(data) == 0 and sum(codes) == Q(263, 2048), "rounding drift")
    # At this boundary all non-exact coordinates are 2051 or 2053,
    # exactly midway on the step-2 grid in the binary16 binade.
    left = (1026, 1026, 1, 0)
    right = (1026, 1026, 0, -1)
    require(dot(left, left) == dot(right, right) == 2105353, "recovery shell")
    def ties(z, even):
        if abs(z) < 2048:
            return z
        require(z in (2051, 2053), "midpoint range")
        return 2052 if even else z+1
    mismatches = []
    for even in [True, False]:
        mismatches.append(sum(ties(dot(r[:4], left), even) != ties(dot(r[:4], right), even)
                              for r in rows))
    require(mismatches == [0, 128], "parity-preserving collision")
    return dict(gram=[64, 256], channels=512, codes=codes, drift=sum(codes),
                RNE_RNA_differences=mismatches, radius_squared=dot(left, left))


def weft():
    # W=E12, E=E23, H=diag(1,1,-1). Every step has determinant 1.
    W = ((0, 1, 0), (0, 0, 0), (0, 0, 0))
    E = ((0, 0, 0), (0, 0, 1), (0, 0, 0))
    A = add(eye(3), W)
    zero = add(W, W, -1)
    require(mm(E, W) == mm(E, E) == zero and mm(W, E) != zero, "nilpotent order")
    end = []
    for signs in [(1, -1), (1, -1, -1, 1)]:
        actual = clean = eye(3)
        for t in range(1, 49):
            actual = mm(add(A, E, signs[(t-1) % len(signs)]), actual)
            clean = mm(A, clean)
            delta = add(actual, clean, -1)
            if t % len(signs) == 0:
                expected = t//2 if len(signs) == 2 else 0
                require(delta == ((0, 0, expected), (0, 0, 0), (0, 0, 0)), "first moment")
        end.append(delta[0][2])
    return dict(drift_at_48=end, orders=[1, 2])


def bank():
    # H is greatest multiplicity of any bank-field pair. W is greatest
    # number of different fields offered by one bank across a B*p tile.
    layouts = {}
    for p, h, expected in [(41, 16, 4), (41, 8, 6), (66, 8, 9), (66, 16, 5)]:
        counts = Counter()
        for row in range(p):
            shift = (32*row) % p
            positions = set()
            for col in range(32):
                group, lane = divmod(col, h)
                # Paper 7 x-[wm], x=lane, w=-1, m=shift (reduced).
                bank_id = group*h+(lane-(-1)*(shift % h)) % h
                positions.add(bank_id)
                field = (row*32+col) % p
                counts[bank_id, field] += 1
            require(len(positions) == 32, "row bijection")
        H = max(counts.values())
        W = max(Counter(i for i, _ in counts).values())
        k = (p+h-1)//h
        d = k*h-p
        threshold = (32//h)*d+gcd(h, d)
        require((H, W) == (h, expected) and W == k+int(h > threshold), "tile extrema")
        layouts[f"{p}/{h}"] = [H, W, k, d, threshold]
    # Independent interval test: how many positive length d-blocks intersect
    # an h-block in [0,B*d)?  d=0 is already fully packed.
    stat = Counter()
    for q, h in product(range(2, 9), range(2, 19)):
        B = q*h
        if B > 64:
            continue
        for d in range(h):
            peak = max(((j+1)*h-1)//d-j*h//d+1 for j in range(q*d)) if d else 0
            ok = peak <= q+1
            for k in range(q+1, B):
                p = k*h-d
                require(B < p and (p+h-1)//h == k and ok == (h <= q*d+gcd(h, d)),
                        "deficit interval equivalence")
                stat["tested"] += 1
                stat["passes" if ok else "fails"] += 1
                if not ok and h <= (q+1)*d:
                    stat["nonlocal"] += 1
    require(stat["tested"] == 22309 and stat["fails"] == 3878, "sweep counts")
    # Separate hardware sweep, retaining the stated gcd hypothesis.
    # Measure from flat addresses, then compare with the predicted exact width.
    gap_cases, excluded, eligible = [], 0, 0
    for h, p in product((4, 8, 16), range(33, 97)):
        t = gcd(32, p)
        if h % t:
            excluded += 1
            continue
        eligible += 1
        fields = [Counter() for _ in range(32)]
        for x in range(32*p):
            row_base = x-x%32
            group_base = (x%32)//h*h
            fields[group_base+(x%32+row_base%p) % h][x%p] += 1
        require(all(sum(row.values()) == p for row in fields), "balance")
        H = max(max(row.values()) for row in fields)
        W = max(map(len, fields))
        k = (p+h-1)//h
        d = k*h-p
        optimum = k+int(h > (32//h)*d+gcd(h,d))
        require(H == h and W == k+int(d+t < h), "exact shift cost")
        require(W-optimum == int(d+t < h <= (32//h)*d+gcd(h,d)), "excess width")
        if W > optimum:
            gap_cases.append([h, p, W, optimum])
    require((eligible, excluded, len(gap_cases)) == (178, 14, 56), "shift saturation counts")
    require([16, 35, 4, 3] in gap_cases, "concrete obstruction")
    return dict(tiles=layouts, interval_stencil=stat, eligible=eligible,
                excluded=excluded, excess_h_p_width_min=gap_cases, attained=eligible-len(gap_cases),
                scope="interval threshold, four layouts, hardware shift versus balanced minimum")


def css():
    # Published P17 first lift rows (data only, from certificates/P17.json).
    x = [[0,17,34,51,68,85],[0,21,49,102,119,136],[17,64,78,104,153,170],
         [34,64,116,120,168,187],[68,87,132,145,170,197]]
    z = [[0,21,51,89,155,172],[0,49,83,85,175,202],[0,34,102,138,168,190],
         [17,68,111,132,145,170],[51,85,126,143,157,191]]
    def orbit(rows):
        return [sum(1 << (17*(a//17)+(a-t) % 17) for a in row)
                for t in range(17) for row in rows]
    def rank(rows):
        pivots = {}
        for r in rows:
            while r:
                j = r.bit_length()
                if j not in pivots:
                    pivots[j] = r
                    break
                r ^= pivots[j]
        return len(pivots)
    def failures(xs, zs):
        return sum((a & b).bit_count() % 2 for a in xs for b in zs)
    X, Z = orbit(x), orbit(z)
    require(rank(X) == rank(Z) == 85 and failures(X, Z) == 0, "P17 orthogonality")
    x[0][0] += 1
    changed = orbit(x)
    require(all(a.bit_count() == 6 for a in changed), "row weights unchanged")
    defects = failures(changed, Z)
    require(defects == 102, "single circulant shift mutation")
    return dict(n=204, ranks=[rank(X), rank(Z)], logical=204-rank(X)-rank(Z),
                pairs=len(X)*len(Z), mutated_odd_pairs=defects)


def depth():
    # Count cokernel cosets of x -> 12 x mod p^n, independent of valuation formula.
    indices = {}
    for p, v in [(2, 2), (3, 1), (5, 0)]:
        profile = []
        for n in range(6):
            m = p**n
            size = m//len({12*x % m for x in range(m)})
            require(size == p**min(v, n), "truncated index")
            profile.append(size)
        indices[p] = profile
    require(prod(s[-1] for s in indices.values()) == 12, "length to determinant")
    require(prod(norms(12).values()) == 1, "normalized product")
    return dict(cokernel_sizes=indices, total_index=12, product=1)


def boundary():
    # Schur elimination is a graph of a linear map, not coordinate restriction.
    m = ((2, -1), (-1, 2))
    proj = ((1, 0), (0, 0))
    require(mm(proj, m) != mm(m, proj), "boundary fails commutation")
    S = m[0][0]-Q(m[0][1]*m[1][0], m[1][1])
    require(S == Q(3, 2) and m[0][0] != S, "shadow")
    # A cyclic Laplacian on four sites. Translation by two commutes.
    lap = tuple(tuple(2 if i == j else -(abs(i-j) % 2) for j in range(4)) for i in range(4))
    t = eye(4)[2:]+eye(4)[:2]
    require(mm(t, lap) == mm(lap, t) and mm(t, t) == eye(4), "Bloch reduction")
    vals = []
    signs = []
    for v in [(1,1,1,1), (1,-1,1,-1), (1,0,-1,0), (0,1,0,-1)]:
        y = tuple(dot(row, v) for row in lap)
        lam = Q(dot(v, y), dot(v, v))
        require(y == tuple(lam*x for x in v), "sector eigenvalue")
        moved = tuple(dot(row, v) for row in t)
        sign = Q(dot(v, moved), dot(v, v))
        require(moved == tuple(sign*x for x in v), "sector action")
        signs.append(sign)
        vals.append(lam)
    require(signs == [1, 1, -1, -1], "sector sign")
    require(vals == [0, 4, 2, 2], "periodic split")
    # Detect a failed lift of a safety claim through mean-only projection.
    bad = (116, 90, 90, 90, 90, 90)
    mean = Q(sum(bad), len(bad))
    require(mean < 95 and max(bad) > 115, "hidden hotspot")
    # Terminal certificate on [0,1]: x'=-x, reward=x, V=x.
    for x in (0, 1):
        require(x + 1*(-x) == 0 and x >= 0, "barrier at vertices")
    # On [0,1] with x'=0, reward x(1-x), V=0, both endpoints pass.
    reward = lambda x: x*(1-x)
    require(reward(0) == reward(1) == 0 < reward(Q(1, 2)), "missing interior")
    return dict(schur=S, raw=2, spectra=vals, signs=signs,
                mean=mean, missed_reward=reward(Q(1, 2)))


def operating_domain():
    # Margins on a scaled integer grid, omit only the third coordinate.
    # This models the safety inequality, without any budget or policy claim.
    base = (8, 7, 6)
    limit = 10
    radius = limit-max(base)
    exact = compressed = unsafe = 0
    for delta in product(range(-5, 6), repeat=3):
        candidate = tuple(x+y for x, y in zip(base, delta))
        keep = dot(delta[:2], delta[:2])
        if keep <= radius**2:
            compressed += 1
            unsafe += max(candidate) > limit
        if keep+delta[2]**2 <= radius**2:
            exact += 1
            require(max(candidate) <= limit, "headroom with residual")
    require((exact, compressed, unsafe) == (33, 143, 13), "omitted margin")
    # An induced ball restriction is safe on the range. Radial clipping,
    # even though idempotent, need not commute with a linear averaging map.
    clip = lambda v: tuple(max(-1, min(x, 1)) for x in v)
    v = (3, -1)
    require(clip(clip(v)) == clip(v) and Q(sum(clip(v)), 2) != clip((Q(sum(v), 2),))[0],
            "nonlinear projection")
    # GFM at u=I=1 on the real axis, with the state held fixed.
    inward = lambda f: f-max(0, f)
    before = Q(sum(map(inward, v)), 2)
    after = inward(Q(sum(v), 2))
    require(all(inward(inward(f)) == inward(f) for f in v) and
            (before, after) == (-Q(1, 2), 0), "outward drive vs averaging")
    return dict(full=exact, projected=compressed, unsafe=unsafe, radius=radius,
                inward_before_after=[before, after])


def historical():
    def mat_power(a, n):
        v = eye(2)
        for _ in range(n):
            v = mm(v, a)
        return v
    for word in product([((1, 1), (0, 1)), ((1, 0), (1, 1))], repeat=8):
        a = eye(2)
        for op in word:
            a = mm(a, op)
        require(det2(a) == 1 and det2(mm(transpose(a), a)) == 1, "unimodular word")
    clock = {}
    for m in (1, 2, 3):
        u, v = 0, 1
        for n in range(1, 25):
            u, v = v, m*v+u
            g = gcd(u, v-m*u-1)
            a = mat_power(((m, 1), (1, 0)), n)
            require(det2(a) == (-1)**n, "clock determinant")
            D = add(a, eye(2), -1)
            require(gcd(*(i for row in D for i in row)) == g, "matrix content")
            for b in range(2, 34):
                require(all(i % b == 0 for row in D for i in row) == (g % b == 0),
                        "return vs content")
            if m == 1 and n in (2, 4, 6, 12, 24):
                clock[n] = g
    require(clock[24] == 144 and clock[2] != clock[6], "norm misses return")
    # B=2 companion M=I+2A has eigenvalues 3 +- 2 sqrt(2).
    M = ((1, 2), (2, 5))
    require(det2(M) == 1 and M[0][0]+M[1][1] == 6, "Perron polynomial")
    require(2828**2 < 8*1000**2 < 2829**2, "lambda_2 bracket")
    # Homogenized Khayyam cubic in the Bayt file.
    require(all((a**3-3*a*b*b-b**3) % 2 for a, b in [(0,1), (1,0), (1,1)]),
            "no primitive mod-two root")
    return dict(words=256, golden_content=clock, lambda2="3+2sqrt(2)", primitive_pairs=3)


def coherence():
    intervals = [(1, 1), (1, 2), (2, 2)]
    def overlap(i, j):
        x, y = intervals[i], intervals[j]
        return max(x[0], y[0]) <= min(x[1], y[1])
    require(overlap(0, 1) and overlap(1, 2) and not overlap(0, 2), "shared middle")
    # Reduced costs on a three-cycle for two successive potential lifts.
    old = (2, 2, 2)
    potentials = [(Q(1), Q(1), Q(0)), (Q(1, 2), Q(0), Q(0))]
    for h in potentials:
        new = tuple(v+h[(i+1) % 3]-h[i] for i, v in enumerate(old))
        require(min(new) >= 0 and sum(new) == sum(old), "cycle telescoping")
        old = new
    require(sum(old)+Q(1, 256) != 6, "mismatched gauge")
    # A possible dual certificate on an edge u -> goal with demand 1.
    # Reducing h(u) by 1/b preserves feasibility, changes the gap by a mesh.
    for b in (2, 4, 16, 128, 256):
        feasible = [Q(k, b) for k in range(2*b+1)]
        require([h for h in feasible if 2-h < Q(1, b)] == [2], "strict dual mesh")
        require(2-feasible[-2] == Q(1, b), "dual endpoint")
    return dict(intervals=intervals, residual=old, cycle=6, corrupted=Q(1537, 256),
                strict_dual_meshes=[2, 4, 16, 128, 256])


def main():
    global checks
    tests = [determinant, curve389, columns, prime_graph, parameters, transport, fixed_level,
             gluing, walsh_glue, trace_norm, hadamard, weft, bank, css, depth,
             boundary, operating_domain, historical, coherence]
    results = {}
    for test in tests:
        checks = 0
        detail = test()
        if not checks:
            raise RuntimeError("empty case")
        results[test.__name__] = dict(checks=checks, results=detail)
    print(json.dumps(dict(experiments=len(results), checks=sum(v["checks"] for v in results.values()),
                          cases=results), default=str, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
