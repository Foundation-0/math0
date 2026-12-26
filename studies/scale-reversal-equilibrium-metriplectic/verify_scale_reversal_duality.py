#!/usr/bin/env python3
"""Exact, deterministic scale reversal certificates. Run with python3 -I -B.

The Padé cases are separate rational models. No inference uses an estimate
of the error between a rational function and an exponential. Window lower
bounds are polynomial identities valid on the entire positive half-line.
"""
from fractions import Fraction as Q
from math import isqrt
import hashlib
import json


def check(condition, label):
    if not condition:
        print("FAILED", label)
        raise SystemExit(1)


def sign(x):
    return (x > 0) - (x < 0)


def changes(seq):
    s = [sign(x) for x in seq if x]
    return sum(a != b for a, b in zip(s, s[1:]))


def rational_sqrt(x):
    check(x >= 0, "negative radicand")
    root = Q(isqrt(x.numerator), isqrt(x.denominator))
    check(root * root == x, ("non-square", x))
    return root


# Polynomial tuples list coefficients in ascending powers.
def mul(a, b):
    c = [Q(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return tuple(c)


def value(poly, x):
    return sum((a * x**i for i, a in enumerate(poly)), Q(0))


def numerator(weights, rates):
    # Powers r^(-m),...,r^(-1) share the positive denominator r^m.
    if not rates:
        return weights
    # [0/1] kernels 1/(1+lambda*r) share a product of positive factors.
    terms = []
    for j, w in enumerate(weights):
        term = (w,)
        for i, rate in enumerate(rates):
            if i != j:
                term = mul(term, (1, rate))
        terms.append(term)
    return tuple(map(sum, zip(*terms)))


def kernel_case(weights, rates, expected, probes):
    w = tuple(map(Q, weights))
    poly = numerator(w, rates)
    check(poly[0] != 0 and poly[-1] != 0, ("boundary root", w))
    if len(poly) == 2:
        a, b = poly
        roots = [-a / b]
    else:
        a, b, c = poly
        disc = b*b - 4*a*c
        if disc < 0 or changes(poly) == 0:
            # Same-sign coefficients can give irrational negative roots.
            # Descartes excludes every positive root without approximating.
            roots = []
        else:
            u = rational_sqrt(disc)
            roots = [(-b - u)/(2*c), (-b + u)/(2*c)]
    positive = sorted(x for x in roots if x > 0)
    check(positive == expected, ("positive roots with multiplicity", w, positive))
    check(all(value(poly, x) == 0 for x in roots), ("root substitution", w))
    if len(positive) == 2 and positive[0] == positive[1]:
        check(poly[1] + 2*poly[2]*positive[0] == 0 and poly[2] > 0, "tangency")
    samples = []
    for x in sorted(set(map(Q, probes)) | set(positive)):
        den = Q(1)
        if rates:
            for rate in rates:
                den *= 1 + rate*x
            y = sum(t/(1 + rate*x) for t, rate in zip(w, rates))
        else:
            den = x**len(w)
            y = sum(t*x**(j-len(w)) for j, t in enumerate(w))
        check(x > 0 and den > 0 and y*den == value(poly, x), ("clearing", w, x))
        samples.append(y)
    flips = sum(positive.count(x) % 2 for x in set(positive))
    check(changes(samples) == flips, ("missing sign interval", w))
    check(flips <= len(positive) <= changes(poly) <= len(w)-1, ("Descartes", w))
    check(len(positive) <= changes(w), ("ordered kernel variation", w))
    return dict(weights=w, rates=rates, numerator=poly, roots=positive, flips=flips)


def kernels():
    probes = [Q(1, 10), Q(3, 4), Q(3, 2), 4, 10]
    cases = []
    for rates, a, b in [((), 1, 1), ((2, 1), 3, 2)]:
        for s in [-1, 1]:
            cases.append(kernel_case((a, s*b), rates, [1] if s < 0 else [], probes))
    for B, roots in [(Q(5, 2), [Q(1, 2), 2]), (2, [1, 1]),
                     (Q(3, 2), []), (-Q(5, 2), [])]:
        cases.append(kernel_case((1, -B, 1), (), roots, probes))
    for B, roots in [(Q(91, 10), [Q(3, 7), 3]), (9, [1, 1]),
                     (Q(89, 10), []), (-Q(91, 10), [])]:
        case = kernel_case((8, -B, 2), (3, 2, 1), roots, probes)
        d = B - 9
        check(case["numerator"] == (1-d, -2-4*d, 1-3*d), "Pade bifurcation")
        cases.append(case)
    return cases


def exponentials():
    # t=e^r>1. Divide the kernels by the fastest exponential. Using s=t-1
    # as the polynomial variable excludes roots at r<=0, including r=0.
    rows = []
    for B, flips in [(Q(9, 2), 2), (4, 0), (Q(7, 2), 0), (-Q(9, 2), 0),
                     (5, 1), (6, 1)]:
        poly = (5-B, 2-B, 1)
        grid = [Q(9, 8), Q(2), Q(4), Q(8)]
        samples = [4/t**3-B/t**2+1/t for t in grid]
        for t, y in zip(grid, samples):
            check(y*t**3 == value(poly, t-1), "exponential reduction")
        if B == 4:
            check(poly == mul((-1, 1), (-1, 1)), "tangent at log 2")
        elif B == Q(7, 2):
            check(B**2-16 < 0, "no real exponential roots")
        else:
            # A sign bracket gives a lower bound, Descartes the matching upper.
            check(changes(poly) == flips, ("exponential root bound", B))
        check(changes(samples) == flips <= changes([4, -B, 1]), "exponential signs")
        rows.append(dict(B=B, shifted=poly, flips=flips))
    for s in (-1, 1):
        samples = [2/t**2+s/t for t in (Q(3, 2), Q(2), Q(3))]
        check(changes(samples) == changes([2+s, s]) == (1 if s < 0 else 0),
              "two exponentials")
    return rows


def well_controls():
    # For the [0/1] well, t = (1+3r)/(1+r).  The rational identity
    # H = 5+4/t+t is independently tested against the original kernels.
    A, C = Q(8), Q(2)
    for r in (Q(0), Q(3, 7), Q(1), Q(3), Q(12)):
        t = (1+3*r)/(1+r)
        H = (1+2*r)*(A/(1+3*r)+C/(1+r))
        check(1 <= t < 3 and H-9 == (t-2)**2/t, "Pade chart")
        check((H == 9) == (r == 1), "Pade critical point")
    tail = 2*(A/3+C)
    check(9 < Q(91, 10) < tail == Q(28, 3) < A+C, "Pade open endpoints")
    # F = (1-B*r+r^2)/r^4, potential = (1/3-B*r/2+r^2)/r^3.
    # A minimum with negative potential requires a second threshold.
    rows = []
    for B, signs in ((Q(2), (0, 1)), (Q(9, 4), (-1, 1)), (Q(5, 2), (-1, -1))):
        potential = (Q(1, 3), -B/2, Q(1))
        force = tuple((3-j)*v for j, v in enumerate(potential))
        check(force == (1, -B, 1), "negative radial derivative")
        mins = (value(force, B/2), value(potential, B/4))
        check(mins == (1-B**2/4, Q(1, 3)-B**2/16), "two completed squares")
        check(tuple(map(sign, mins)) == signs, "force vs potential")
        rows.append(dict(B=B, numerator_minima=mins))
    return dict(pade_upper=tail, power=rows)


def shrinkage():
    A, B = Q(3), Q(1)
    optimum = B/A
    crossing = 2*B/(A-B)

    def risk(a):
        return (A*a*a + B)/(1+a)**2

    levels = [Q(0), Q(1, 6), optimum, Q(1, 2), crossing, Q(2)]
    risks = [risk(a) for a in levels]
    for a in levels:
        excess = (A*a-B)**2/((A+B)*(1+a)**2)
        check(risk(a)-risk(optimum) == excess, ("excess", a))
        check(risk(a)-B == a*((A-B)*a-2*B)/(1+a)**2, ("baseline", a))
    check([sign(y-x) for x, y in zip(risks, risks[1:])] == [-1,-1,1,1,1], "turn")
    check([sign(x-B) for x in risks] == [0,-1,-1,-1,0,1], "level crossing")
    return dict(A=A, B=B, optimum=optimum, crossing=crossing, risks=risks)


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def norm_inf(a):
    return max(sum(map(abs, row)) for row in a)


def transient(g):
    # r is the repeated eigenvalue. For k >= 4 the successive norm ratio
    # is <= r*(1+1/k) <= 5/6, so the exact peak is also a global one.
    r = Q(2, 3)
    d = 1-r
    A = ((r, g), (0, r))
    I = ((1, 0), (0, 1))
    power = I
    norms = []
    for k in range(17):
        y = norm_inf(power)
        check(y == r**(k-1)*(r+k*g), ("power", g, k))
        if k:
            j = k-1
            check(y - norms[-1] == r**(j-1)*(r*(g-d)-j*d*g), ("increment", g, j))
        norms.append(y)
        power = matmul(power, A)
    peaks = [k for k, y in enumerate(norms) if y == max(norms)]
    check((max(norms) > 1) == (g > d) and norms[-1] < 1, ("growth", g))
    if g > d:
        turn = r*(g-d)/(d*g)
        first = -((-turn) // 1)
        check(peaks == ([first, first+1] if turn == first else [first]), "peak time")
    else:
        check(peaks == ([0, 1] if g == d else [0]), "contractive control")
    # At fixed |z| the minimum of |z-r| occurs on the positive real ray.
    # For t=z-1>0, the gap from the supremum below is globally nonnegative.
    K = (g+d)**2/(4*g*d) if g > d else Q(1)
    t_star = d*(g+d)/(g-d) if g > d else None
    for t in [Q(1, 7), Q(1), Q(100)] + ([t_star] if t_star else []):
        u = t+d
        resolvent = ((1/u, g/u**2), (0, 1/u))
        check(matmul(((u, -g), (0, u)), resolvent) == I, "resolvent inverse")
        gap = K - t*norm_inf(resolvent)
        num = ((g-d)*t - d*(g+d))**2/(4*g*d) if g > d else d*d+(d-g)*t
        check(gap == num/u**2 and (gap == 0) == (t == t_star), "Kreiss gap")
    check((K > 1) == (g > d) and K <= max(norms), "Kreiss threshold")
    return dict(r=r, g=g, peaks=peaks, peak=max(norms), norms=norms[:5], K=K)


def metric_control():
    # I-A* A has a negative determinant although the Euclidean Kreiss
    # constant is one. Compare the coefficients of the resolvent defect
    # ((t+d)^2-t^2)^2 - g^2*t^2, which is positive for every t>0 here.
    r, g = Q(2, 3), Q(3, 5)
    d = 1-r
    A = ((r, g), (0, r))
    gram = matmul(tuple(zip(*A)), A)
    defect = (1-gram[0][0], 1-gram[1][1], -gram[0][1], 0)
    check(det(defect) == (1-r*r)**2-g*g < 0, "Euclidean power growth")
    coeff = mul((d*d, 2*d-g), (d*d, 2*d+g))
    check(coeff == (d**4, 4*d**3, 4*d*d-g*g) and min(coeff) > 0,
          "Euclidean resolvent defect")
    return dict(g=g, power_defect=det(defect), resolvent_numerator=coeff)


def dither(delta):
    # The observation is (U,K). Partition U in [0,delta) wherever either
    # code changes and integrate each affine reconstruction error exactly.
    law = {Q(0): Q(2, 3), Q(2): Q(1, 3)}
    bias = sum(p*(x/2-x) for x, p in law.items())
    baseline = sum(p*(x/2-x)**2 for x, p in law.items())
    check(bias == -Q(1, 3) and baseline == Q(1, 3), "baseline")
    cuts = sorted({Q(0), delta} | {(-x) % delta for x in law})
    moments = {x: [Q(0), Q(0)] for x in law}
    collisions = bayes = Q(0)
    for lo, hi in zip(cuts, cuts[1:]):
        codes = {x: (x+lo)//delta for x in law}
        for x, k in codes.items():
            check(k*delta <= x+lo < x+hi <= (k+1)*delta, "quantizer cell")
            c = (k+Q(1, 2))*delta-x
            for n in (1, 2):
                moments[x][n-1] += ((c-lo)**(n+1)-(c-hi)**(n+1))/((n+1)*delta)
        mass = (hi-lo)/delta
        if len(set(codes.values())) == 1:
            collisions += mass
            check((max(law)-min(law))/2 == 1, "fiber minimax radius")
        for k in set(codes.values()):
            fiber = [x for x in law if codes[x] == k]
            mean = sum(law[x]*x for x in fiber)/sum(law[x] for x in fiber)
            bayes += mass*sum(law[x]*(x-mean)**2 for x in fiber)
    for m in moments.values():
        check(m == [0, delta**2/12], ("dither moments", delta))
    mse = sum(law[x]*m[1] for x, m in moments.items())
    check(sign(mse-baseline) == sign(delta-2), "dither crossover")
    check(collisions == max(Q(0), 1-2/delta), "collision measure")
    check(bayes == Q(8, 9)*collisions, "fiber Bayes loss")
    check(sign(bayes-baseline) == sign(delta-Q(16, 5)), "different Bayes crossover")
    return dict(delta=delta, mse=mse, collision_probability=collisions, bayes=bayes)


def amgm_polynomial(p, q):
    # t = (macro term)/(micro term). Exact long division certifies
    # p^p q^q (1+t)^n - n^n t^p = (p-qt)^2 H(t), H(t)>0 for every t>0.
    n = p+q
    poly = (Q(p**p*q**q),)
    for _ in range(n):
        poly = mul(poly, (1, 1))
    remainder = list(poly)
    remainder[p] -= n**n
    target = tuple(remainder)
    square = mul((p, -q), (p, -q))
    H = [Q(0)] * (n-1)
    for k in reversed(range(n-1)):
        H[k] = remainder[k+2]/square[2]
        for j, a in enumerate(square):
            remainder[k+j] -= H[k]*a
    check(all(x > 0 for x in H), ("global positive quotient", p, q))
    check(not any(remainder) and mul(square, H) == target, "AM-GM coefficient identity")
    return H


def windows(p, q):
    n = p+q
    H = amgm_polynomial(p, q)
    c1, c2 = Q(q*2**p, n), Q(p*2**q, n)
    theta_power = n**n*c1**q*c2**p/(p**p*q**q)
    check(theta_power == 4**(p*q), "separation threshold")
    witnesses = []
    for h in (Q(3, 4), Q(1), Q(5, 4)):
        ratio, x_star = 4*h**n, 2*h**q
        lower_power = theta_power/ratio**(p*q)
        check(x_star**n == p*c1*ratio**q/(q*c2), "unique positive optimizer")
        micro, macro = c1/x_star**p, c2*(x_star/ratio)**q
        minimum = micro+macro
        check(p*micro == q*macro and minimum**n == lower_power, "equality")
        check(minimum == h**(-p*q) and sign(minimum-1) == sign(4-ratio), "window")
        # For all x>0, multiplying the polynomial certificate by micro^n
        # leaves the cross term micro^q macro^p independent of x.
        check(-p*q+q*p == 0 and p**p*q**q*lower_power ==
              n**n*c1**q*(c2/ratio**q)**p, "lower bound invariant")
        for x in (x_star/2, x_star, 2*x_star):
            u, v = c1/x**p, c2*(x/ratio)**q
            t = v/u
            check(p**p*q**q*((u+v)**n-lower_power) ==
                  u**n*(p-q*t)**2*value(H, t), "gap identity")
            check((u+v == minimum) == (x == x_star), "strict away from optimizer")
        witnesses.append(dict(ratio=ratio, x=x_star, minimum=minimum))
    return dict(p=p, q=q, H=H, cases=witnesses)


def codebook(fee, budget, optimum, cutoff, allowed):
    # X uniform on [0,1]. Past the cutoff the linear fee alone rules out
    # every larger codebook. At fee zero, 1/(12*m^2) decreases indefinitely.
    check(fee*cutoff > budget, "codebook tail")
    check(fee*optimum**3 == Q(1, 6), "continuous optimizer")
    minimum = Q(1, 12*optimum**2) + fee*optimum
    costs, accepted = [], []
    for m in range(1, cutoff):
        distortion = Q(0)
        for j in range(m):
            lo, mid, hi = Q(j, m), Q(2*j+1, 2*m), Q(j+1, m)
            distortion += ((hi-mid)**3-(lo-mid)**3)/3
        check(distortion == Q(1, 12*m*m) > Q(1, 12*(m+1)**2), "no-fee control")
        cost = distortion + fee*m
        check(cost-minimum == fee*(m-optimum)**2*(2*m+optimum)/(2*m*m),
              "codebook excess")
        costs.append(cost)
        if cost < budget:
            accepted.append(m)
    check(accepted == allowed, "integer codes")
    dyadic = [m for m in accepted if (m & (m-1)) == 0]
    check(dyadic == ([2] if optimum == 2 else []), "dyadic restriction")
    return dict(fee=fee, budget=budget, costs=costs, integer=accepted, dyadic=dyadic)


# Hermitian matrix is stored as (top diagonal, bottom diagonal, Re z, Im z).
def det(matrix):
    x, y, u, v = matrix
    return x*y-u*u-v*v


def psd(matrix):
    return matrix[0] >= 0 and matrix[1] >= 0 and det(matrix) >= 0


def pinch(matrix):
    # P_i M P_i for the two diagonal coordinate projectors, summed.
    x, y, u, v = matrix
    blocks = [(i*i*x, j*j*y, i*j*u, i*j*v) for i, j in [(1, 0), (0, 1)]]
    return tuple(map(sum, zip(*blocks)))


def dephase(matrix, eta):
    return tuple(eta*x+(1-eta)*y for x, y in zip(matrix, pinch(matrix)))


def duality(eta):
    p, q = Q(4, 5), Q(1, 5)
    pure = (p, q, Q(6, 25), Q(8, 25))
    opposite = (p, q, -pure[2], -pure[3])
    check(psd(pure) and psd(opposite) and det(pure) == 0, "pure states")
    check(pure != opposite and pinch(pure) == pinch(opposite) == (p, q, 0, 0),
          "phase collision")
    check(not psd(dephase(pure, Q(6, 5))), "inadmissible gain")
    rho = dephase(pure, eta)
    x, y, u, v = rho
    check(psd(rho) and x+y == 1 and pinch(rho) == pinch(pure), "trace and PSD")
    visibility2 = 4*(u*u+v*v)
    prior2 = (x-y)**2
    check(1-prior2-visibility2 == 4*det(rho) >= 0, "path predictability")
    check((visibility2 == 0) == (eta == 0), "complete dephasing")
    # Pure detector states (1,0), (eta,s) with priors p,q. Opposite signs
    # of the Helstrom eigenvalues give trace norm squared tr^2 - 4 det.
    s = rational_sqrt(1-eta**2)
    helstrom = (p-q*eta**2, -q*s**2, -q*eta*s, Q(0))
    check(det(helstrom) == -p*q*s**2 <= 0, "detector matrix")
    detector2 = (helstrom[0]+helstrom[1])**2 - 4*det(helstrom)
    check(detector2+visibility2 == 1 and detector2 >= prior2, "detector equality")
    a, b = Q(3, 5), Q(4, 5)
    covariance = dephase((1-a*a, 1-b*b, Q(12, 25), Q(0)), eta)
    l, r, c, _ = covariance
    check(psd(covariance) and c*c <= (1-a*a)*(1-b*b), "uniform update PSD")
    check((c*c == l*r) == (eta == 1) and (c == 0) == (eta == 0), "covariance loss")
    check(1-((l-r)/(l+r))**2-(2*c/(l+r))**2 == 4*det(covariance)/(l+r)**2,
          "normalization")
    return dict(eta=eta, prior2=prior2, visibility2=visibility2, detector2=detector2,
                covariance=c, determinant=det(rho))


def geometric_grid():
    # At a tie of adjacent grid costs, compute f(u)^n via u^n alone.
    rows = []
    for p, q in [(1, 1), (1, 2), (2, 2), (2, 1), (1, 3)]:
        n = p+q
        for h in (Q(3, 2), Q(2), Q(3)):
            w = q*(1-h**(-p))/(p*(h**q-1))
            check(h**(-n) < w < 1, "tie brackets optimizer")
            # q+p*w and its upper-neighbor expression equal n*u^p*f.
            check(q+p*w == q*h**(-p)+p*h**q*w, "equal adjacent costs")
            power = (q+p*w)**n/(n**n*w**p)
            check(power > 1, "positive grid penalty")
            for z in (h**(-n), (h**(-n)+w)/2, (w+1)/2, Q(1)):
                neighbors = [(q+p*y)**n/(n**n*y**p) for y in (z, h**n*z)]
                check(min(neighbors) < power, "strictly less away from tie")
            if h == 2:
                rows.append((p, q, w, power))
    check(rows[3] == (2, 1, Q(3, 8), Q(343, 243)), "two to one dyadic cost")
    return rows


def marker_controls():
    # A path-controlled real rotation of a mixed marker with equal path priors.
    # For a traceless Hermitian 2x2 difference, (trace norm/2)^2 = -det.
    rows = []
    for c, s in ((Q(3, 5), Q(4, 5)), (Q(0), Q(1))):
        R = ((c, -s), (s, c))
        RT = tuple(zip(*R))
        for polarization in (Q(0), Q(1, 2), Q(1)):
            a, b = (1+polarization)/2, (1-polarization)/2
            m = ((a, 0), (0, b))
            y = matmul(R, m)
            n = matmul(y, RT)
            check(psd((n[0][0], n[1][1], n[0][1], 0)), "conditional marker PSD")
            diff = (a-n[0][0], b-n[1][1], -n[0][1], 0)
            check(diff[0]+diff[1] == 0 and n[0][1] == n[1][0], "marker trace")
            D2 = -det(diff)
            V = abs(y[0][0]+y[1][1])
            check(V == c and D2 == (polarization*s)**2, "marker observables")
            check(1-D2-V**2 == (1-polarization**2)*s**2 >= 0, "mixed marker slack")
            rows.append((V, D2))
    check(rows[-3] == (0, 0) and rows[-1] == (0, 1), "same marginal, unequal D")
    # The physical B1 swap block is a contraction exactly up to the PSD cap.
    a, b = Q(3, 5), Q(4, 5)
    for c in (Q(0), Q(12, 25), Q(1, 2)):
        swap = ((c, a), (b, 0))
        gram = matmul(tuple(zip(*swap)), swap)
        defect = (1-gram[0][0], 1-gram[1][1], -gram[0][1], 0)
        check(det(defect) == (1-a*a)*(1-b*b)-c*c, "swap determinant")
        check(psd(defect) == (c <= Q(12, 25)), "swap threshold")
    return rows


def modes_and_attractors():
    # Four exact roots of unity as integer pairs. Frequencies 1 and 5 alias.
    roots = ((1, 0), (0, 1), (-1, 0), (0, -1))
    def samples(k):
        return tuple(roots[(j*k) % 4] for j in range(4))
    def fourier(k):
        return [tuple(sum(v) for v in zip(*samples(k-j))) for j in range(4)]
    check(samples(1) == samples(5) != samples(2), "frequency quotient")
    check(fourier(1) == fourier(5) == [(0, 0), (4, 0), (0, 0), (0, 0)], "DFT")
    # Chord ratio between opposite chart points z=+-R. Direct rational
    # inverse stereographic projection avoids a numerical angle or norm.
    r = Q(1, 2)
    def sphere(x):
        return (2*x/(1+x*x), (1-x*x)/(1+x*x))
    def chord2(x):
        return sum((a-b)**2 for a, b in zip(sphere(x), sphere(-x)))
    gains = []
    for radius2 in (Q(1), Q(2), Q(4)):
        gain = r*(1+radius2)/(1+r*r*radius2)
        check(sign(gain-1) == sign(r*radius2-1), "LLG cap")
        if radius2 != 2:
            x = rational_sqrt(radius2)
            check(chord2(r*x) == gain**2*chord2(x), "rim witness")
        gains.append(gain)
    check(gains == [Q(4, 5), 1, Q(5, 4)], "bounded with expanding chords")
    return dict(aliased_modes=[1, 5], rim_gains=gains)


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), default=str)


def main():
    report = {
        "kernels": kernels(),
        "exponentials": exponentials(),
        "wells": well_controls(),
        "shrinkage": shrinkage(),
        "transient": [transient(g) for g in (Q(0), Q(1, 4), Q(1, 3), Q(2, 3), Q(1))],
        "metric": metric_control(),
        "dither": [dither(d) for d in (Q(1, 3), Q(7, 6), Q(2), Q(5, 2), Q(16, 5), Q(4))],
        "windows": [windows(p, q) for p, q in [(1,1), (1,2), (2,2), (2,1), (1,3)]],
        "codebooks": [codebook(Q(1, 48), Q(1, 13), 2, 4, [2, 3]),
                      codebook(Q(1, 162), Q(25, 864), 3, 5, [3])],
        "duality": [duality(eta) for eta in (Q(1), Q(3, 5), Q(0))],
        "grid": geometric_grid(),
        "mixed_markers": marker_controls(),
        "modes_and_attractors": modes_and_attractors(),
    }
    digest = hashlib.sha256(encode(report).encode("ascii")).hexdigest()
    print(encode(dict(status="PASS", certificates=report, certificates_sha256=digest)))


if __name__ == "__main__":
    main()
