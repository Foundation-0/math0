"""Independent rational checks of the proof and small labelled graph kernels."""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path
import hashlib
import sys


@dataclass(frozen=True)
class Witness:
    five: Q = Q(14554831, 10**12)
    six: Q = Q(8280981029, 250000000000000)
    inner: Q = Q(33828353, 10**14)
    p: Q = Q(534210334, 10**9)
    d: Q = Q(10304, 100000)
    rate: Q = Q(1, 10**9)
    drop: Q = Q(1, 10**23)
    goal: Q = Q(10336, 10**12)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)



def old_endpoint(five):
    """An upper bound on Gupta's minimum via one endpoint of piece 24."""
    t = Q(179, 400)
    eta = Q(198471, 1250000000000)
    six = Q(8280981029, 250000000000000)

    def term(x, lo, beta, s):
        # Expand g(s+u) directly. Drop its constant and linear terms,
        # then convert the quotient in the original variable to Bernstein.
        a = [(1-beta)*five*comb(7, j)*s**(7-j)
             + six*(-1)**j*sum(w*comb(k, j)*(1-s)**(k-j)
                               for k, w in ((6, beta), (7, 1-beta)) if k >= j)
             for j in range(8)]
        q = [sum(a[j+2]*comb(j, i)*(-s)**(j-i) for j in range(i, 6)) for i in range(6)]
        floor = min(sum(q[i]*comb(k, i)/comb(5, i) for i in range(k+1)) for k in range(6))
        check(floor > 0, "old curvature")
        return x**7*a[0]+eta*x*x*s-(x**7*a[1]+eta*x*x)**2/(4*floor*lo**7)

    left = term(t, t, Q(1), Q(4654051, 10**7))
    right = term(1-t, Q(11, 20), Q(7138991, 10**7), Q(5337063, 10**7))
    return left + right - eta*(Q(1, 4)+3*(t-Q(1, 2))**2)


def certificate(w):
    # All three polynomials are convex on their respective nonnegative domains.
    # Check the universal power tangent identity in the ratio variable X.
    for n in (2, 3, 6, 7):
        a = [0]*(n+1)
        for j in range(n-1):
            for k, f in enumerate((1, -2, 1)):
                a[j+k] += (n-j-1)*f
        check(a == [n-1, -n]+[0]*(n-2)+[1], "tangent factorisation")
    check(0 < w.five <= Q(14554831, 10**12) and
          0 < w.six <= Q(8280981029, 250000000000000), "flag inputs")
    check(0 < w.p < 1 and 0 < w.d < Q(1, 2), "contact points")
    check(0 < w.rate < Q(1, 2) and w.drop > 0, "descent parameters")
    y = 1 - w.p
    at = w.five*w.p**7 + w.six*y**7
    slope = 7*(w.five*w.p**6 - w.six*y**6)
    inner_gap = min(at+slope*(x-w.p) for x in (0, 1))-w.inner
    check(inner_gap >= 0 and w.inner > 0, "inner support line")
    # Even powers in (1/2 +/- sqrt(z))^7. Positive coefficients give
    # a nondecreasing convex polynomial on z >= 0.
    coeff = [Q(2*comb(7, k), 2**(7-k)) for k in range(0, 8, 2)]
    check(coeff == [Q(1, 64), Q(21, 16), Q(35, 4), 7], "even terms")
    high = w.inner * sum(a*w.d**(2*i) for i, a in enumerate(coeff))
    check(high >= w.goal, "high dispersion")
    # g(1/2+x)-(1/2 +/- x) = (x -/+ d)^2/(2d).
    cap = Q(1, 2) + w.d
    check(Q(1, 2)+w.d/2+Q(1, 8)/w.d <= 2, "cost ceiling")
    low = w.six * (Q(1, 4)-w.d**2)**6
    step = 7*w.rate*((1-2*w.rate)**6*low-cap*w.goal)
    check(step >= w.drop, "descent margin")
    check(w.goal == 1033600000000000*w.drop, "iteration count")
    listed = Q(77755207, 10**16)
    comparison = Q(77760569514, 10**19)
    check(listed < comparison and 1000*w.goal > 1329*comparison, "strict comparison")
    check(10000*w.goal > 13293*listed, "gain over table")
    return inner_gap, high-w.goal, step-w.drop


def count(a, weights, k, mark=None):
    # Enumerate vertex multisets, restoring all orders. Equal labels still
    # contribute their edge probability for every pair of sample positions.
    ans = Q(0)
    for v in combinations_with_replacement(range(len(weights)), k):
        mult = factorial(k)//prod(factorial(v.count(x)) for x in set(v))
        p = prod(weights[x] for x in v)*prod(a[i][j] for i, j in combinations(v, 2))
        if mark is not None:
            p *= sum(mark[x] for x in v)/Q(k)
        ans += mult*p
    return ans


def graph(a, weights, w):
    v = range(len(weights))
    check(sum(weights) == 1 and min(weights) >= 0, "mass")
    check(all(0 <= a[i][j] <= 1 and a[i][j] == a[j][i] for i in v for j in v), "kernel")
    b = [[1-x for x in r] for r in a]
    t = [sum(weights[j]*r[j] for j in v) for r in a]
    z = [(x-Q(1, 2))**2 for x in t]
    cost = [Q(1, 2) + w.d/2 + x/(2*w.d) for x in z]
    var = sum(i*j for i, j in zip(weights, z))
    new = [i*(1-w.rate*j) for i, j in zip(weights, cost)]
    u, mix, sixth = Q(0), Q(0), Q(0)
    for x in v:
        for y in v:
            r = [weights[i]*a[x][i]*b[y][i] for i in v]
            mass = weights[x]*weights[y]
            u += mass*sum(r)
            sixth += mass*sum(r)**6
            mix += mass*sum(count(c, r, 6) for c in (a, b))
    check(u+var == Q(1, 4) and sixth >= u**6, "mixed mean")
    red = count(a, weights, 7, [1-x for x in t])
    blue = count(b, weights, 7, t)
    check(w.six*sixth <= mix <= red+blue, "mixed bound")
    for c in (a, b):
        k = count(c, weights, 7)
        mark = count(c, weights, 7, cost)
        check(k - count(c, new, 7) >= 7*w.rate*(1-2*w.rate)**6*mark, "tilt")
    total = sum(count(c, weights, 7) for c in (a, b))
    check(total >= w.inner*sum(weights[i]*(t[i]**7+(1-t[i])**7) for i in v), "outer estimate")
    return total


def controls(w):
    changes = [
        dict(five=w.five+Q(1, 10**15)), dict(six=w.six+Q(1, 10**15)),
        dict(inner=w.inner+Q(1, 10**12)), dict(p=w.p+Q(1, 1000)),
        dict(d=Q(1, 10)), dict(d=Q(11, 100)), dict(d=Q(0)),
        dict(rate=Q(1, 100)), dict(rate=Q(0)), dict(drop=4*w.drop),
        dict(goal=w.goal+Q(1, 10**14)), dict(goal=w.goal-w.drop)]
    trials = [lambda c=c: certificate(replace(w, **c)) for c in changes]
    trials += [lambda: graph([[0, 0], [1, 1]], [Q(1, 2)]*2, w),
               lambda: graph([[0]], [Q(2)], w), lambda: graph([[2]], [Q(1)], w)]
    for i, run in enumerate(trials):
        try:
            run()
        except ValueError:
            continue
        raise ValueError(f"mutation {i} passed")
    return len(trials)


def reference(directory):
    page = (directory/'constants'/'89d.md').read_bytes()
    check(hashlib.sha256(page).hexdigest() ==
          '8fb78614fc3b9e3aa1effd91405c83c8c89be6f44d08223a92fabd5ffde0d49b', "page digest")
    row = next(r for r in page.decode().splitlines() if r.startswith('|') and '[Gup2026-89d]' in r)
    check('77755207/10^{16}' in row and '7.7760569513' in row, "comparison row")


if __name__ == '__main__':
    w = Witness()
    if len(sys.argv) == 2:
        reference(Path(sys.argv[1]))
    elif len(sys.argv) > 2:
        raise ValueError("supply at most one reference directory")
    old = old_endpoint(w.five)
    variant = old_endpoint(Q(14564283, 10**12))
    check((old*10**22)//1 == 77755207377445, "old endpoint")
    check((variant*10**22)//1 == 77760569513054, "variant endpoint")
    check(old < variant < Q(77760569514, 10**19), "prior ceiling")
    gaps = certificate(w)
    check(all(g > 0 for g in gaps), "positive slack")
    print("Bound", w.goal, "strict slack in all three estimates")
    check(graph([[Q(1, 2)]], [Q(1)], w) == Q(1, 2**20), "fair coin")
    check(graph([[Q(1)]], [Q(1)], w) == 1, "all red")
    for mask in range(8):
        x, y, z = [Q((mask >> j) & 1) for j in range(3)]
        graph([[x, y], [y, z]], [Q(2, 5), Q(3, 5)], w)
    graph([[Q(x, 7) for x in r] for r in ((2, 5, 6), (5, 0, 4), (6, 4, 7))],
          [Q(1, 2), Q(1, 3), Q(1, 6)], w)
    print("11 labelled kernels checked,", controls(w), "negative controls rejected")
