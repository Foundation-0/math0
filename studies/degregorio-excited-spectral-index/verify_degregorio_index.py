#!/usr/bin/env python3
"""Exact algebra and interval checks for the periodic De Gregorio index.

Run with python3 -I -B verify_degregorio_index.py. The README describes the
analytic assumptions behind the spectral count and infinite tail.
"""

from fractions import Fraction as Q
from math import ceil, comb, floor


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


# A monomial is a sorted word of single-letter variables. The empty word
# is the constant. Sparse polynomial operations discard every zero.
def add(a, b):
    out = a.copy()
    for word, value in b.items():
        out[word] = out.get(word, 0) + value
        if not out[word]:
            del out[word]
    return out


def mul(a, b):
    out = {}
    for u, v in a.items():
        for x, y in b.items():
            word = ''.join(sorted(u + x))
            out[word] = out.get(word, 0) + v * y
    return {word: value for word, value in out.items() if value}


class R:
    """Rational function over Q. Equality uses cross multiplication."""

    def __init__(self, n, d=None):
        if isinstance(n, str):
            require(len(n) == 1, "indeterminate")
            n = {n: 1}
        elif isinstance(n, (int, Q)):
            n = {'': n} if n else {}
        require(isinstance(n, dict), "polynomial numerator")
        self.n = n
        self.d = {'': 1} if d is None else d
        require(self.d, "zero denominator")

    def __add__(self, b):
        b = rat(b)
        if self.d == b.d:
            return R(add(self.n, b.n), self.d)
        return R(add(mul(self.n, b.d), mul(b.n, self.d)), mul(self.d, b.d))

    __radd__ = __add__

    def __neg__(self):
        return R({k: -v for k, v in self.n.items()}, self.d)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        b = rat(b)
        return R(mul(self.n, b.n), mul(self.d, b.d))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = rat(b)
        return self * R(b.d, b.n)

    def __rtruediv__(self, b):
        return rat(b) / self

    def __pow__(self, n):
        require(type(n) is int and n >= 0, "power")
        result = R(1)
        for _ in range(n):
            result *= self
        return result

    def derivative(self):
        def diff(p):
            require(all(not k.strip('x') for k in p), "univariate derivative")
            return R({k[1:]: len(k) * v for k, v in p.items() if k})
        return (diff(self.n) * R(self.d) - R(self.n) * diff(self.d)) / R(self.d)**2

    def coefficients(self, degree):
        require(self.d == {'': 1} and
                all(not k.strip('x') and len(k) <= degree for k in self.n),
                "univariate polynomial of bounded degree")
        return tuple(self.n.get('x' * i, 0) for i in range(degree + 1))


def rat(a):
    return a if isinstance(a, R) else R(a)


def identity(a, b, label):
    require(not (rat(a) - b).n, label)


def nonnegative(expr, label):
    """All variables are nonnegative, and the denominator has positive constant."""
    require(expr.d.get('', 0) > 0 and
            all(c >= 0 for p in (expr.n, expr.d) for c in p.values()), label)


def positive(expr, low, high, label, closed=False):
    """Prove strict positivity by checking numerator and denominator separately.

    Substitute x=(low+high*t)/(1+t) for t>0, or x=low+t on a half-line.
    Clear (1+t)^degree in the first case. For a closed interval also check
    the constant and leading coefficients, which give the endpoint values.
    """
    require(high is None or high > low, label)
    for part in (expr.n, expr.d):
        require(part and all(not k.strip('x') for k in part), label)
        degree = max(map(len, part))
        c = [0] * (degree + 1)
        for k, v in part.items():
            j = len(k)
            for r in range(j + 1):
                u = v * comb(j, r) * low**(j - r)
                if high is None:
                    c[r] += u
                else:
                    u *= high**r
                    for i in range(degree - j + 1):
                        c[r + i] += u * comb(degree - j, i)
        require(min(c) >= 0 and max(c) > 0, label)
        if closed:
            require(c[0] > 0 and (high is None or c[-1] > 0), label)


def w(s):
    return (s - 1)**2 * (s + 1)


def f(s):
    return w(s) / (2 * s**2)


def C(s):
    return (s - 1)**2 * (s + 2) / (s + 1)


def Cp(s):
    return (s - 1) * (2*s**2 + 5*s + 5) / (s + 1)**2


def out(s):
    return -(s - 1)**2 / (2*s)


def inward(s):
    return (s**2 - 1) / (2*s)


def fourier():
    x = R('x')
    y, p = 1 - x, x * (1 - x)
    # The four terms come from cos(nx), -sin(nx)H, transport and velocity.
    # The signed Fourier frequency is sign*n*x, the shift is step*n.
    for sign in (-1, 1):
        for step in (-1, 1):
            raw = (1 + step*sign - step*sign*x - 1/x) / 2
            identity(raw, out(x) if step == sign else inward(x), "Fourier link")
    require(out(Q(1)) == inward(Q(1)) == 0, "zero class")
    identity(w(x+1)*out(x) + w(x)*inward(x+1), 0, "skew cancellation")
    identity(-out(x)*inward(x+1), C(x)/4, "link squared")
    identity(f(x)*f(x+1), C(x)/4, "tail factorisation")
    positive(f(x), 1, None, "positive tail scaling")
    positive(f(x), 0, 1, "positive centre scaling")
    D = (2+p)/4
    identity(inward(x)*inward(y), D, "central product")
    identity(f(x)*f(y), D, "central factorisation")
    a, b = C(x)/4, C(y)/4
    A, B = f(x+1), f(y+1)
    identity(a*b, D*A*B, "zero resonance")
    first = x**5 + 6*x**4 + 12*x**3 + 10*x**2 + 5*x + 3
    second = x*(4+p)
    identity(x-A/f(x+2), x*first/((x+1)**4*(x+3)), "tail ratio")
    identity(1-a/D-x, y*second/((2+p)*(x+1)), "central surplus")
    for expr in (first, second, x-A/f(x+2), 1-a/D-x,
                 D-a-D*A/f(x+2), 1-A/f(x+2)):
        positive(expr, 0, 1, "imaginary-axis margin")
    h = 5*p/4
    slack = D-h-a-b-a*b/h
    identity(slack, p*(4-11*p)/(20*(2+p)), "real root slack")
    positive(slack, 0, 1, "uniform lower bound")
    positive(h-Q(1, 4), Q(3, 10), Q(1, 2), "middle sector", closed=True)
    identity(Q(1, 4)-p, (x-Q(1, 2))**2, "central maximum")
    for term in (D-a-Q(3, 2)*x, A, b):
        require(term.d.get('', 0) and all(len(k) >= 2 for k in term.n),
                "small residue expansion")
    identity(f(R(2)), Q(3, 8), "limiting second link")
    print("PASS Fourier links, skew weights, resonance, axis margins and root bounds")


def outgoing():
    x, z = R('x'), R('z')
    v = 1/f(x)
    identity(v, 1/(x-1)**2 + 3/(2*(x-1)) + 1/(2*(x+1)), "moment factors")
    positive(v, 1, None, "positive moments")

    # From here x=1/s. Test divisibility at x=0, keeping z symbolic.
    def order(expr, k, label):
        require(expr.d.get('', 0) and
                all(word.count('x') >= k for word in expr.n), label)

    def trial(t):
        return 1-z*t+(z*z-3*z)*t*t/2

    vs = 2*x/((1-x)**2*(1+x))
    identity(vs, 1/f(1/x), "reciprocal change")
    den = z*vs + trial(x/(1+x))
    order(vs-2*x-2*x**2, 3, "moment decay")
    order(den-1-z*x, 2, "outgoing denominator")
    order(trial(x)*den-1, 3, "outgoing residual")
    order(x*x-(1+x)*(x/(1+x))**2-x**3, 4, "tube slack")
    identity(1/(1+x)+x/(1+x), 1, "alternating inverse")
    identity(1/(1-x*x)-x*x/(1-x*x), 1, "two-step sum")
    positive(1/(1+x), 0, 1, "moment inverse", closed=True)
    positive(1-x, 0, 1, "moment difference")
    positive(1/(1-x*x), 0, 1, "even sum")

    # U=V_j, K=J_{j+1}, W=V_{j+1}, c=tau*v_j. Then T=V_{j-1}.
    U, K, W, c = map(R, 'UKWc')
    J = c*U-K
    T = W+c*(J-K)
    identity(T, W+c*c*U-2*c*K, "norm recurrence")
    identity(T*U-J*J, U*W-K*K, "flux invariant")
    identity((1+J**2)/U, T+(1+K**2-U*W)/U, "ratio modulus")
    identity(J/U+K/U, c, "imaginary recurrence")
    identity((1+J*J)/T**2, U/T+(1+K*K-U*W)/T**2, "axis ratio")
    print("PASS outgoing expansion, moment factors, flux and ratio recovery")


def prod(a, b):
    """Complex multiplication in real coordinates."""
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def determinant():
    t, A, B, a, b, D, u, v, r, s = map(R, 'tABabDuvrs')
    # Direct numerator at z=i*t, X=u+i*v, Y=r+i*s.
    L = (A*u, t+A*v)
    M = (B*r, t+B*s)
    P = prod((a-t*L[1], t*L[0]), (b-t*M[1], t*M[0]))
    J = P[1]-D*prod(L, M)[1]
    cross = -(u*s+v*r)
    diag = -(t*t+D-b)*A*u-(t*t+D-a)*B*r
    identity(J, t*diag+A*B*(t*t+D)*cross, "imaginary-axis expansion")
    require((J-t*diag-A*B*(t*t-D)*cross).n, "wrong cross sign accepted")
    G, H = R('G'), R('H')  # reciprocals of f(x+2), f(y+2)
    bound = diag + A*B*(t*t+D)*(u*H+r*G)
    identity(bound, -A*u*((1-B*H)*(t*t+D)-b)
             -B*r*((1-A*G)*(t*t+D)-a), "axis domination")
    z, X, Y = map(R, 'zXY')
    det = (z*(z+A*X)+a)*(z*(z+B*Y)+b)-D*(z+A*X)*(z+B*Y)
    identity(det, ((z+a/(z+A*X))*(z+b/(z+B*Y))-D)*(z+A*X)*(z+B*Y),
             "Schur elimination")
    require(det.n['zzzz'] == 1 and
            all(k.count('z') < 4 for k in det.n if k != 'zzzz'), "large arc")
    print("PASS Schur determinant, boundary sign decomposition and leading term")


def monotonicity():
    x = R('x')
    y = 1-x
    identity(C(x).derivative(), Cp(x), "C derivative")
    ell = 2/(x-1)-1/((x+1)*(x+2))
    identity(Cp(x)/C(x), ell, "log slope")
    positive(ell, 1, None, "log slope positive")
    positive(-ell.derivative(), 1, None, "log slope decreasing")
    positive(-Cp(x), 0, 1, "centre slope")

    # u=C, b=C', r=h_k(s+1), k=h_k'(s+1). The log slope induction
    # yields k>=0 on the tail. The quotient rule gives the upper bound
    # using r=1+t >= 1, so every term in b-h_{k+1}' is nonnegative.
    u, b, t, k = map(R, 'ubtk')
    r = 1+t
    dh = (b*r-u*k)/r**2
    identity(dh, b/r-u*k/r**2, "quotient rule")
    identity(dh/(1+u/r), u/(r+u)*(b/u-k/r), "log induction")
    identity(b-dh, b*t/r+u*k/r**2, "tail slope gap")
    nonnegative(b-dh, "h' <= C' on the tail")
    positive(x/(1+x), 0, None, "positive logarithmic contraction")
    positive(1-x/(1+x), 0, None, "logarithmic contraction below one")

    # On the centre interval b now denotes -C'. Write 1+C(s+1)=r+d
    # and C'(s+1)=k+m. Each of b,d,m is nonnegative.
    d, m = R('d'), R('m')
    dh = (-b*r-u*k)/r**2
    nonnegative(dh+b+u*(k+m), "lower bound on centre slope")
    nonnegative(-b/(r+d)-dh, "upper bound on centre slope")
    nonnegative(1+u/r-(1+u/(r+d)), "lower bound on centre value")
    nonnegative(1+u-(1+u/r), "upper bound on centre value")

    # For depth >= 1 retain the lower bound for h_k(y) in the negative
    # first term. Using just h_k(y)>=1 loses the requested rational margin.
    lower_y = 1+C(y)/(1+C(1+y))
    upper = (Cp(x)/(1+C(1+x))*lower_y
             + (1+C(x))*(-Cp(y)+C(y)*Cp(1+y)) - (1-2*x))
    positive(-upper-Q(649, 1250), 0, Q(3, 10), "cutoff slope", closed=True)
    print("PASS quotient rule and F_k' <= -649/1250 on [0,3/10] for k >= 1")


# In descending powers of s. The central approximation is P/(32768*s^8).
P = (32768, -16384, -20480, 45056, 21248, -18176, -71776, -18400, 321907, 359461)


def laurent():
    """Solve (h(s)-1)h(s+1)=C(s) for g(u)=u*h(1/u) modulo u^16."""
    u = R('x')
    a = [Q(1)] + [Q(0)]*15

    def residual():
        # Substitute u/(1+u) into g for the shift s -> s+1.
        # Clear denominators before comparing the first 16 coefficients.
        g = sum(c*u**j for j, c in enumerate(a))
        shifted = sum(c*u**j*(1+u)**(15-j) for j, c in enumerate(a))
        rhs = (1-u)**2*(1+2*u)*(1+u)**13
        return ((g-u)*shifted-rhs).coefficients(30)

    # Each successive coefficient a_j appears with multiplier 2 from
    # the constant term of the other factor. Higher terms do not enter.
    for j in range(1, 16):
        a[j] = -Q(residual()[j], 2)
    require(residual()[:16] == (0,)*16, "Laurent residual")
    require(tuple(c*32768 for c in a[:10]) == P, "Laurent polynomial")
    require(tuple(c*33554432 for c in a[10:]) == (
        -2432208000, -4999084160, 28018067704, 85638410408,
        -464759413819, -1907817552495), "remaining Laurent coefficients")
    print("PASS 16 Laurent coefficients, first ten equal P/32768")


def numerator(s, sign, width=32):
    value = 0
    for c in P:
        value = value*s+c
    return value + sign*32768*width


def barrier(width=32):
    s = 4+R('x')
    den = 32768*s**8
    above_one = numerator(s, -1, width)-den
    require(min(above_one.coefficients(9)) > 0, "lower barrier above one")
    for sign in (-1, 1):
        here = numerator(s, sign, width)
        there = numerator(s+1, -sign, width)
        # Multiply by 32768^2*s^8*(s+1)^8. One factor s+1 cancels in C.
        cleared = den*32768*(s+1)**7*(s-1)**2*(s+2)
        defect = sign*((here-den)*there-cleared)
        identity(defect, sign*((here/den-1)*there/(32768*(s+1)**8)-C(s))
                 * den*32768*(s+1)**8, "barrier clearing")
        coeffs = defect.coefficients(18)
        require(coeffs[9:] == (0,)*10, "high-degree cancellation")
        require(min(coeffs[:9]) > 0, "barrier residual")


def enclose(s, depth):
    require(isinstance(s, Q) and 0 < s < 1 and depth >= 4, "tail start")
    end = s+depth
    lo = numerator(end, -1)/(32768*end**8)
    hi = numerator(end, 1)/(32768*end**8)
    require(1 < lo < hi, "terminal bounds")
    for j in reversed(range(depth)):
        c = C(s+j)
        # The backwards step is decreasing, so it exchanges endpoints.
        lo, hi = 1+c/hi, 1+c/lo
        require(1 < lo < hi, "positive oriented enclosure")
    return lo, hi


def determinant_interval(x, depth=128):
    left, right = enclose(x, depth)
    low, high = enclose(1-x, depth)
    return left*low-2-x*(1-x), right*high-2-x*(1-x)


def certify():
    k, scale = 222056183900900592, 10**18
    low, high = Q(k, scale), Q(k+1, scale)
    require(0 < low < high < Q(3, 10), "cutoff range")
    for j, expected in ((k, (319, 324)), (k+1, (-2756, -2751))):
        left, right = determinant_interval(Q(j, scale), 128)
        require(0 < right-left < Q(1, 10**19), "determinant interval width")
        require(left > 0 if j == k else right < 0, "cutoff orientation")
        bounds = floor(left*10**21), ceil(right*10**21)
        require(bounds == expected, "scaled determinant bounds")
        print(f"PASS 128 steps at {j}/10^18, propagated 10^21 F interval [{bounds[0]}, {bounds[1]}]")
    print(f"PASS candidate crossing bracket {k}/10^18 < theta_* < {k+1}/10^18 (conditional on analytic premises)")
    return low, high


def dimensions(low, high):
    counts = []
    for n in range(2, 10):
        # The true cutoff lies strictly between these two rationals.
        k = floor(n*low)
        require(k == ceil(n*high)-1, "ambiguous floor")
        included = []
        for r in range(1, n):
            x = Q(r, n)
            left, right = determinant_interval(x)
            require(right < 0 or left > 0, "ambiguous residue")
            require((right < 0) == (k < r < n-k), "residue classification")
            if right < 0:
                included.append(r)
        require(len(included) == n-1-2*k, "strict dimension count")
        counts.append(len(included))
    require(counts == [1, 2, 3, 2, 3, 4, 5, 6], "dimension table")
    print("PASS conditional residue counts for n=2..9", counts)


def challenge(low, high):
    # A hard wall at depth one reverses the certified sign at 2/9.
    def hard(s, n):
        h = Q(1)
        for j in reversed(range(n)):
            h = 1+C(s+j)/h
        return h

    x = Q(2, 9)

    def finite(n):
        return hard(x, n)*hard(1-x, n)-2-x*(1-x)

    require(finite(1) > 0 > finite(2) and determinant_interval(x, 16)[1] < 0,
            "finite truncation")
    eps = Q(1, 10**32)
    probes = (eps, Q(1, 1000), Q(1, 5), low, high, x, Q(3, 10),
              Q(1, 3), Q(1, 2)-eps, Q(1, 2))
    for t in probes:
        d = determinant_interval(t)
        require(d == determinant_interval(1-t), "reflection")
        require(d[0] > 0 if t <= low else d[1] < 0, "probe sign")
    require(high < x, "nearby fraction")
    D = (2+x*(1-x))/4
    require(all(C(x)*C(1-x)/16 != (D+e)*f(x+1)*f(2-x)
                for e in (-eps, eps)), "perturbed resonance")
    require((w(x+1)+eps)*out(x) + w(x)*inward(x+1) != 0, "perturbed weight")
    try:
        barrier(0)
    except ArithmeticError as err:
        require(str(err) == "barrier residual", "wrong failure")
    else:
        raise ArithmeticError("zero width barrier accepted")
    print("PASS reflection, finite truncation and perturbation checks")


if __name__ == '__main__':
    fourier()
    outgoing()
    determinant()
    monotonicity()
    laurent()
    barrier()
    print("PASS both barriers at s=4+t, degrees 0..8 positive and 9..18 zero")
    endpoints = certify()
    dimensions(*endpoints)
    challenge(*endpoints)
    print("VERIFIED")
