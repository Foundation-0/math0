"""Exact Bessel identities and a bounded binary64 recurrence experiment."""

from fractions import Fraction as F
from functools import cache
from itertools import zip_longest
from math import comb, factorial, prod
from sys import float_info

M = 30
DEGREE = 12
ORDERS = tuple(F(2*m+1, 2) for m in range(DEGREE+1)) + tuple(
    F(k, 3) for k in (1, 2, 4, 5, 7)
)


def _require(condition, name):
    if not condition:
        raise ValueError(name)


def _term(n, k, sign=-1):
    return F(sign**k, (1 << (n+2*k)) * factorial(k) * factorial(n+k))


def _integer_series(n, sign):
    # Store just x^n, x^(n+2), ... . The derivative needs one guard degree.
    return [str(_term(n, k, sign)) for k in range((M+1-n)//2 + 1)]


@cache
def _expansion(sign):
    """Extract [x^j t^n] by the exponential's differential equation."""
    terms = {(0, 0): F(1)}
    # x^(-n) in Y_n needs J_n through x^(M+n), n <= M.
    for j in range(1, M+max(M, DEGREE)+1):
        for n in range(-j, j+1, 2):
            lo = terms.get((j-1, n-1), 0)
            hi = terms.get((j-1, n+1), 0)
            terms[j, n] = F(lo + sign*hi, 2*j)
    return terms


def _check_integer(n, sign, series):
    expansion = _expansion(sign)
    c = [F(0)] * (M+2)
    c[n::2] = map(F, series)
    for j in range(M+2):
        _require(c[j] == expansion.get((j, n), 0), "generating function")
        _require(sign**n * c[j] == expansion.get((j, -n), 0), "negative order")
        previous = c[j-2] if j >= 2 else 0
        _require((j*j-n*n)*c[j] == sign*previous, "Bessel ODE")
        # Compare at degree j-1 including the possible pole at -1.
        lo = expansion.get((j-1, n-1), 0)
        hi = expansion.get((j-1, n+1), 0)
        _require(lo - sign*hi == 2*n*c[j], "three-term recurrence")
        _require(lo + sign*hi == 2*j*c[j], "derivative ladder")
        _require(lo == (j+n)*c[j], "product derivative")
    if n == M:
        for order in (M+1, -M-1):
            phase = 1 if order > 0 else sign**(M+1)
            _require(expansion[M+1, order] == phase*_term(M+1, 0),
                     "generating function guard")

    if sign == -1:
        for j in range(2*n+1, M+1, 2):
            residual = sum(
                expansion.get((i, n+1), 0)*expansion.get((j-i, -n), 0)
                + c[i]*expansion.get((j-i, -n-1), 0) for i in range(j+1)
            )
            _require(residual == 0, "integer Lommel identity")


def _harmonic(k):
    return sum((F(1, i) for i in range(1, k+1)), F(0))


def _neumann(n):
    """Coefficients at x^(2k-n) in R_n = pi Y_n - 2(log(x/2)+gamma)J_n."""
    r = []
    for k in range(M//2+1):
        if k < n:
            r.append(-F(2**n * factorial(n-k-1), 4**k * factorial(k)))
        else:
            r.append(-(_harmonic(k-n)+_harmonic(k))*_term(n, k-n))
    return r


def _check_neumann(n, r):
    j = _expansion(-1)
    below = _neumann(n-1) if n else []
    above = _neumann(n+1)
    for k, value in enumerate(r):
        # [x^(2k)] pi x W(J_n,Y_n). Differentiating the logarithm adds 2J_n^2.
        w = 0
        for i in range(k+1):
            u = n + 2*i
            v = 2*k-u
            w += j[u, n]*((v-u)*r[k-i] + 2*j.get((v, n), 0))
        _require(w == (2 if k == 0 else 0), "Neumann Wronskian")

        d = 2*k-n
        a = j.get((d, n), 0)
        prev = r[k-1] if k else 0
        _require((d*d-n*n)*value + prev + 4*d*a == 0, "Neumann ODE")
        _require(d*value + 2*a == n*value - above[k], "Neumann ladder")
        if n:
            lower = below[k-1] if k else 0
            _require(lower + above[k] == 2*n*value, "Neumann recurrence")


def _addition():
    # J_0(sqrt((x-yt)(x-y/t))) as a Laurent series in t.
    lhs = {}
    for k in range(M//2+1):
        for r in range(k+1):
            for s in range(k+1):
                lhs[2*k-r-s, r+s, r-s] = (
                    _term(0, k)*(-1)**(r+s)*comb(k, r)*comb(k, s)
                )
    return lhs


def _check_addition(lhs):
    # RHS = sum_m J_m(x) J_m(y) t^m. Set y=x and t=1 for Parseval.
    rhs = {}
    square_sum = [F(0)] * (M+1)
    j = _expansion(-1)
    for m in range(M//2+1):
        for a in range(m, M+1-m, 2):
            for b in range(m, M+1-a, 2):
                value = j[a, m] * j[b, m]
                rhs[a, b, m] = rhs[a, b, -m] = value
                square_sum[a+b] += (2 if m else 1)*value
    _require(lhs == rhs, "Neumann addition")
    _require(square_sum == [1] + [0]*M, "Parseval")


def _lommel(m, nu):
    """R_{m,nu}(z) in ascending powers of z=1/x."""
    r = [0]*(m+1)
    for k in range(m//2+1):
        d = m-2*k
        r[d] = (-1)**k * comb(m-k, k) * 2**d * prod(range(nu+k, nu+m-k))
    return r


def _check_lommel(m, nu, r):
    older, current = [], [1]
    for i in range(m):
        nxt = [0] + [2*(nu+i)*a for a in current]
        for j, value in enumerate(older):
            nxt[j] -= value
        older, current = current, nxt
    _require(r == current, "Lommel polynomial recurrence")

    # Verify all negative powers too. The highest input degree is M+m.
    series = _expansion(-1)
    s = _lommel(m-1, nu+1) if m else []
    for j in range(-m, M+1):
        a = sum(v*series.get((j+k, nu), 0) for k, v in enumerate(r))
        b = sum(v*series.get((j+k, nu-1), 0) for k, v in enumerate(s))
        _require(a-b == series.get((j, nu+m), 0), "Lommel representation")


def _spherical(m):
    """Sine and cosine coordinates after removing sqrt(2/(pi*x))."""
    p, q = [], []
    for k in range(m+1):
        a = factorial(m+k) // (factorial(k)*factorial(m-k)*2**k)
        # Phase shift -(m-k)*pi/2.
        p.append(a*(1, 0, -1, 0)[(m-k) % 4])
        q.append(a*(0, -1, 0, 1)[(m-k) % 4])
    u = [(-1)**(m+1)*a for a in q]
    v = [(-1)**m*a for a in p]
    return [p, q], [u, v]


def _add(a, b, scale=1):
    return [x+scale*y for x, y in zip_longest(a, b, fillvalue=0)]


def _multiply(a, b):
    result = [0] * (len(a)+len(b)-1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            result[j+k] += x*y
    return result


def _derivative(pair):
    # d/dx = -z^2 d/dz on the polynomials, with sin' = cos, cos' = -sin.
    p, q = pair
    dp, dq = ([0] + [-j*c for j, c in enumerate(a)] for a in (p, q))
    return [_add(dp, q, -1), _add(dq, p)]


def _check_spherical(m, plus, minus):
    for sign, pair in ((1, plus), (-1, minus)):
        older, current = [[0], [1]], [[1], [0]]
        if sign < 0:
            older, current = current, older
        for j in range(m):
            nxt = [_add([0] + [sign*(2*j+1)*x for x in a], b, -1)
                   for a, b in zip(current, older)]
            older, current = current, nxt
        _require(pair == current, "spherical recurrence")
        for a, dda in zip(pair, _derivative(_derivative(pair))):
            residual = _add(_add(a, dda), [0, 0]+a, -m*(m+1))
            _require(not any(residual), "scaled spherical ODE")

    _check_spherical_w(m, plus, minus)


def _check_spherical_w(m, plus, minus):
    # W in the basis sin^2, sin*cos, cos^2. The common prefactor's
    # derivative cancels, and its square contributes 2/(pi*x).
    da, db = _derivative(plus), _derivative(minus)
    w = [[], [], []]
    for i in range(2):
        for j in range(2):
            w[i+j] = _add(w[i+j], _multiply(plus[i], db[j]))
            w[i+j] = _add(w[i+j], _multiply(da[i], minus[j]), -1)
    unit = [(-1)**(m+1)] + [0]*(2*m+1)
    _require(w == [unit, [0]*len(unit), unit], "spherical Wronskian")


def _frobenius(nu):
    # J_nu(x) = (x/2)^nu / Gamma(1+nu) times this series in x^2.
    return [str(F((-1)**k, 4**k * factorial(k) * prod(
        nu+j for j in range(1, k+1)))) for k in range(17)]


def _check_frobenius(nu, plus, minus):
    a, b = list(map(F, plus)), list(map(F, minus))
    _require(len(a) == len(b) == 17, "Frobenius truncation")
    for order, c in ((nu, a), (-nu, b)):
        _require(c[0] == 1, "Frobenius normalization")
        for k in range(1, 17):
            _require(4*k*(order+k)*c[k] == -c[k-1], "Frobenius ODE")
    # Coefficient of x^(2k) in Gamma(1+nu) Gamma(1-nu) x W.
    for k in range(17):
        coeff = sum((2*k-4*j-2*nu)*a[j]*b[k-j] for j in range(k+1))
        _require(coeff == (-2*nu if k == 0 else 0), "Frobenius Wronskian")


def _bracket(n):
    # Terms decrease in magnitude by a factor 1/(4 k (n+k)), k >= 1.
    total = term = F(1, 2**n * factorial(n))
    for k in range(1, 25):
        term /= -4*k*(n+k)
        total += term
    return total-term, total


def _binary64():
    _require((float_info.radix, float_info.mant_dig, float_info.max_exp,
              float_info.rounds) == (2, 53, 1024, 1), "binary64 required")
    f = [float(_bracket(n)[0]) for n in (0, 1)]
    for n in range(1, 25):
        f.append((2*n)*f[-1] - f[-2])
    b = [0.0]*52
    b[50] = 1.0
    for n in range(50, 0, -1):
        b[n-1] = (2*n)*b[n] - b[n+1]
    # At t=1 the generating function gives J_0 + 2 sum_{k>=1} J_{2k} = 1.
    scale = b[0]
    for n in range(2, 51, 2):
        scale += 2*b[n]
    return f, [x/scale for x in b[:26]]


def _experiment(n, f, b):
    lo, hi = _bracket(n)
    exact = sum(_term(n, k) for k in range(16))
    return dict(kind="binary64", n=n, lo=str(lo), hi=str(hi), taylor=str(exact),
                forward=f.hex(), miller=b.hex())


def _check_experiment(n, row):
    lo, hi = F(row["lo"]), F(row["hi"])
    _require(0 < lo < hi and float(lo) == float(hi), "ambiguous rounding")
    _require(lo == sum(_term(n, k) for k in range(24)) and
             hi == lo + _term(n, 24), "alternating bounds")
    f, b = (F.from_float(float.fromhex(row[key])) for key in ("forward", "miller"))
    for estimate in (F(row["taylor"]), b):
        for endpoint in (lo, hi):
            _require(abs(estimate-endpoint)*10**14 < endpoint, "relative error")
    if n <= 1:
        _require(f == F.from_float(float(hi)), "forward seed")
    _require((f < 0) == (n >= 10), "forward sign")
    if n >= 13:
        _require(hi-f > 10**9 * hi, "forward blowup")
    else:
        _require(max(abs(f-lo), abs(f-hi)) < 10**9 * lo, "early blowup")


def records():
    for n in range(M+1):
        yield dict(kind="bessel-series", n=n, J=_integer_series(n, -1),
                   I=_integer_series(n, 1))
    yield dict(kind="addition", degree=M, terms=len(_addition()))
    for nu in range(1, 5):
        for m in range(DEGREE+1):
            yield dict(kind="lommel", nu=nu, m=m, R=_lommel(m, nu))
    for m in range(DEGREE+1):
        plus, minus = _spherical(m)
        yield dict(kind="spherical", m=m, plus=plus, minus=minus)
    _require(len(set(ORDERS)) >= 18 and all(t.denominator > 1 for t in ORDERS),
             "insufficient Wronskian interpolation points")
    for nu in ORDERS:
        yield dict(kind="frobenius", nu=str(nu), plus=_frobenius(nu),
                   minus=_frobenius(-nu))
    forward, backward = _binary64()
    for n, (f, b) in enumerate(zip(forward, backward)):
        yield _experiment(n, f, b)


def _verify(row):
    kind = row["kind"]
    if kind == "bessel-series":
        n = row["n"]
        _require(n in range(M+1), kind)
        for sign, name in ((-1, "J"), (1, "I")):
            _require(row[name] == _integer_series(n, sign), name)
            _check_integer(n, sign, row[name])
        _check_neumann(n, _neumann(n))
    elif kind == "addition":
        lhs = _addition()
        _require(row == dict(kind=kind, degree=M, terms=len(lhs)), kind)
        _check_addition(lhs)
    elif kind == "lommel":
        m, nu = row["m"], row["nu"]
        _require(nu in range(1, 5) and m in range(DEGREE+1), kind)
        _check_lommel(m, nu, row["R"])
    elif kind == "spherical":
        m = row["m"]
        _require(m in range(DEGREE+1), kind)
        _check_spherical(m, row["plus"], row["minus"])
    elif kind == "frobenius":
        nu = F(row["nu"])
        _require(nu in ORDERS, kind)
        _check_frobenius(nu, row["plus"], row["minus"])
    elif kind == "binary64":
        n = row["n"]
        _require(n in range(26), kind)
        _check_experiment(n, row)
        f, b = _binary64()
        _require(row == _experiment(n, f[n], b[n]), kind)
    else:
        raise ValueError("unknown Bessel certificate")


def verify(row):
    try:
        _verify(row)
    except (ArithmeticError, KeyError, IndexError, TypeError) as exc:
        raise ValueError("malformed Bessel certificate") from exc


def mutations():
    # Inject faults into computed operands before the identity checks.
    j = _integer_series(1, -1)
    j[-1] = "0"
    addition = _addition()
    del addition[15, 15, 15]
    plus, minus = _spherical(5)
    minus[1][-1] += 1
    reversed_pair = tuple(reversed(_spherical(2)))
    singular = _neumann(30)
    singular[0] *= -1
    nu = F(1, 3)
    f, b = _binary64()
    faults = [
        (_check_integer, (1, -1, j)),                       # lost guard term
        (_check_integer, (2, 1, _integer_series(2, -1))),   # J in place of I
        (_check_neumann, (30, singular)),                  # wrong pole residue
        (_check_addition, (addition,)),                    # short angular cutoff
        (_check_lommel, (7, 2, _lommel(7, 3))),            # order offset
        (_check_spherical, (5, plus, minus)),              # polynomial bit error
        (_check_spherical_w, (2, *reversed_pair)),        # reversed Wronskian
        (_check_frobenius, (nu, _frobenius(nu), _frobenius(nu))),
        (_check_experiment, (25, _experiment(25, b[25], b[25]))),
        (_check_experiment, (25, _experiment(25, f[25], 2*b[25]))),
    ]
    for check, inputs in faults:
        try:
            check(*inputs)
        except ValueError:
            continue
        raise ValueError(f"surviving mutation in {check.__name__}")
    return len(faults)
