#!/usr/bin/env python3
"""Exact height bounds, binary-form witnesses and partition tails. Python 3.11+."""
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, lcm, prod

checks = {}
data = {}


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def check(label, ok):
    require(label not in checks and ok, label)
    checks[label] = True


def growth(n):
    return 530 * (84*n + 94 + max(n, 2000))


def envelope(a, s, n, b, upper):
    """Binary exponent bound for the height, given one for k, with k positive."""
    c = (2*s+3)*(4*s+2)*a
    radius = 2*isqrt((6*c*n).bit_length()) + 3
    x = 8*b + (12 if upper else 10)
    amp = x*((4*s+14)*c*n + 10*(s+2))
    aux = c*(n.bit_length()+1)*n*n*radius**2 + c*n*4*(4*s+12)*x
    if upper:
        aux += 2 + c*n*(7 + 3*n.bit_length() + 2*radius.bit_length()
                        + 4*(c*n).bit_length())
    inner = 600*(amp + 2*aux)
    if upper:
        inner += 600 + 1400 + 200*n*n
    return 2*(8*b + inner*growth(n) + amp + (16 if upper else 0))


def cutoff(j, upper):
    h = 4*j - j//11 - 2
    m = 1 << h
    n = m+1
    N = (40*h+177)*40*n*n
    if upper:
        cert = ((2*n+2)*N).bit_length() + 2*m*(h+1+(N+1).bit_length())
        other = ((600*j+2)**3*(N+1)+2).bit_length()
        b = max(cert+2, other)+1
    else:
        # Sum of floor(log2 i) through i=2m is (h-1)*2m+h+3.
        b = 2*m*(h-1+(N+1).bit_length()-1)
    return envelope(1800*j+5, 2, n, b, upper) + int(upper)


INTERCEPTS = (59, 67, 53)


def limits(j, c=INTERCEPTS):
    # (denominator of exponent, integer upper bound on that power)
    return [(1, 1 << (12*j+c[0])), (4, 1 << (47*j+4*c[1])),
            (11, j**33 << (129*j+11*c[2]))]


def gap_ok(a, c, bound):
    """LogGap claim: for x > bound, 0 < x-(a+c) < a*floor((x-c)/a)."""
    return all(0 < x-(a+c) < a*((x-c)//a)
               for i in range(1, 1500) for x in [bound+Q(i, 13)])


def tail_fits(c, window=2200):
    """2*2^54 j^2 (j+300) n^3 <= 2^(c+129j/11) j^3 for j >= 704, on a window."""
    for j in range(704, 704+window):
        n = (1 << (4*j - j//11 - 2)) + 1
        if (2**55*j**2*(j+300)*n**3)**11 > j**33 << (11*c+129*j):
            return False
    return True


def heights():
    uppers = {j: cutoff(j, True)+1 for j in range(2, 704)}

    def fits(c):
        out = [True]*3
        for j, e in uppers.items():
            for i, (b, bound) in enumerate(limits(j, c)):
                out[i] &= e**b <= bound
        return out

    check("three finite ranges with conversion bit", all(fits(INTERCEPTS)))
    lowered = [list(INTERCEPTS) for _ in range(3)]
    for i in range(3):
        lowered[i][i] -= 1
    check("reject lowered intercepts on the finite range",
          all(not fits(c)[i] for i, c in enumerate(lowered)))
    ends = {j: (cutoff(j, False), cutoff(j, True)) for j in (10, 142, 2)}

    def walls(c):
        return all((2*ends[j][0])**limits(j, c)[i][0] > limits(j, c)[i][1]
                   for i, j in enumerate([10, 142, 2]))

    walls_data = []
    for i, j in enumerate([10, 142, 2]):
        b, bound = limits(j)[i]
        lo, hi = ends[j]
        check(f"intercept at {j}", (2*lo)**b > bound and lo <= hi)
        walls_data.append(dict(j=j, lower=str(lo), upper=str(hi), power=b))
    raised = [list(INTERCEPTS) for _ in range(3)]
    for i in range(3):
        raised[i][i] += 1
    check("reject raised intercept witnesses",
          walls(INTERCEPTS) and not any(
              (2*ends[j][0])**limits(j, c)[i][0] > limits(j, c)[i][1]
              for i, (j, c) in enumerate(zip([10, 142, 2], raised))))
    data["height"] = dict(finite_indices=702, witnesses=walls_data)
    # HeightBound with K = 2^26 n, n >= 65.
    check("tail growth", 7*200 <= 65**2 and 801*growth(65) <= 2**26*65
          and 801*530*85 < 2**26 and 801*growth(2000) <= 2**26*2000)
    check("tail cubic with room for one bit",
          4*(704+300)*65**3 < 7*704*64**3 and 7**11 < 2**36
          and all(33*(4*j - j//11 - 2) <= 129*j - 36
                  for j in range(704, 704+2200))
          and not all(33*(4*j - j//11 - 2) <= 129*j - 37
                      for j in range(704, 704+2200))
          and tail_fits(INTERCEPTS[2]) and not tail_fits(INTERCEPTS[2]-1))
    check("affine domination at 704 and forward ratio",
          47*11-129*4 == 1 and 704 == 44*16 and 704**3 <= 2**30
          and 705**132 < 2*704**132 and 12*704+59 >= 47*704//4+67)
    check("reject smaller constants",
          cutoff(10, False) > 2**178 and cutoff(142, False)**4 > 2**(47*142+264)
          and cutoff(2, False)**11 > 2**(258+572+33))
    (a1, c1), (a2, c2) = (12, INTERCEPTS[0]), (Q(47, 4), INTERCEPTS[1])
    check("inverse and fixed index arithmetic",
          gap_ok(a1, c1, a1+c1) and gap_ok(a2, c2, a2+c2)
          and (a1+c1, a2+c2) == (71, Q(315, 4))
          and [a1*(n+2)+c1 for n in range(50)] == [12*n+83 for n in range(50)])
    check("reject lowered LogGap thresholds",
          not gap_ok(a1, c1, a1+c1-1) and not gap_ok(a2, c2, a2+c2-1)
          and [a1*(n+2)+c1 for n in range(50)] != [12*n+82 for n in range(50)])
    check("factorial lower sum",
          all(sum(i.bit_length()-1 for i in range(1, 2**(h+1)+1))
              == (h-1)*2**(h+1)+h+3 for h in range(1, 14)))
    for j in (2, 3, 4):
        h = 4*j-2
        m = 2**h
        n = m+1
        N = 2*(10*40*n*n*(2*h+5))+77*40*n*n
        k = (600*j+2)**3*(N+1)+4*(2*n+2)*N*factorial(2*m)*(N+1)**(2*m)+2
        check(f"exact size bracket {j}", cutoff(j, False)
              <= envelope(1800*j+5, 2, n, k.bit_length()-1, False)
              < envelope(1800*j+5, 2, n, k.bit_length(), True) <= cutoff(j, True))


def uniform_cost(r, d, k, outer):
    return 2*((600*(r+1+2*d)+1600)*k+r+outer+16)


def transfers():
    r = Q(1668542, 3)
    cost = uniform_cost(r, 2130000, Q(growth(26), 26), 360)
    check("Roth uniform upper", cost < 2**49 and growth(2000)*26 < growth(26)*2000
          and 530*85*26 < growth(26) and 26 <= 2**15)
    low = envelope(3, 2, 26, 45*3*26, False)
    check("Roth lower", low > 2**48*3**2*26**3)
    c = 35*2**14
    x = 2**20+6
    amp = x*(11*c+20)
    aux = c*(8192*1024+40*x+8500)
    sub = uniform_cost(amp, aux, growth(1), 2**20)
    check("subspace uniform upper", c == Q(7, 2)*5*2**15
          and 7+3*800+13+1+4*(20+805) <= 8500
          and 8*(3+20+805)+26 <= 8192 and sub < 2**77)
    sublow = envelope(2**15*2**3, 2, 1, 2**17*2, False)
    check("subspace lower", sublow > 2**76*2**7)
    data["normalised_cost_intervals"] = {
        "Roth": [str(Q(low, 3**2*26**3)), str(cost)],
        "subspace": [str(Q(sublow, 2**7)), str(sub)]}


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def plus(a, b, scale=1):
    out = list(a)+[0]*max(0, len(b)-len(a))
    for i, x in enumerate(b):
        out[i] += scale*x
    return out


def binomial(n):
    return [comb(n, i) for i in range(n+1)]


def swap(h):
    """Substitute (-X,X+Y), retaining the declared degree."""
    d = len(h)-1
    out = [0]*(d+1)
    for i, x in enumerate(h):
        out = plus(out, binomial(i), x*(-1)**(d-i))
    return out


def jet(h, target):
    out = []
    for i, x in enumerate(target):
        out.append(Q(x-sum(h[j]*out[i-j] for j in range(1, min(i+1, len(h)))), h[0]))
    return out


def witness(h, g, G):
    """h_i multiplies X^(delta-i)Y^i. Return both cofactors in the Y chart."""
    t = next(i for i, v in enumerate(h) if v)
    d = 2*g-len(h)+1
    target = [0]*g + binomial(g)
    q = [0]*(g-t) + jet(h[t:], binomial(g)[:G-g])
    require(not any(q[d+1:]), "unavailable quotient coefficient")
    q = q[:d+1]+[0]*max(0, d+1-len(q))
    residual = plus(target, mul(h, q), -1)
    require(not any(residual[:G]), "nonzero remainder")
    return q, residual[G:]


def valid(h, k, delta, G, pair, second=False):
    if not all(type(i) is int for i in (k, delta, G)):
        return False
    if not (0 <= delta <= k and len(h) == delta+1 and any(h)):
        return False
    g = 2*k+1
    q, r = pair
    if not (g < G <= 2*g and len(q) == 2*g-delta+1 and len(r) == 2*g-G+1):
        return False
    if not all(type(x) in (int, Q) for row in (h, q, r) for x in row):
        return False
    power = binomial(G) if second else [0]*G+[1]
    return plus(mul(h, q), mul(power, r)) == [0]*g+binomial(g)


def toeplitz(h, n):
    return [[h[i-j] if 0 <= i-j < len(h) else 0 for j in range(n)] for i in range(n)]


def det(m):
    if not m:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in m[1:]])
               for j, x in enumerate(m[0]) if x)


def divisor(m, size):
    return gcd(*(det([[m[i][j] for j in cols] for i in rows])
                 for rows in combinations(range(len(m)), size)
                 for cols in combinations(range(len(m[0])), size)))


def smith(m):
    ds = [1]+[divisor(m, k) for k in range(1, len(m)+1)]
    return [b//a if a else 0 for a, b in zip(ds, ds[1:])]


def denom(pair):
    return lcm(*(Q(x).denominator for row in pair for x in row))


def certificates():
    count = 0
    for k in range(1, 5):
        g = 2*k+1
        for delta in range(k+1):
            family = (product(range(-2, 3), repeat=delta+1) if delta <= 2
                      else product((-1, 0, 2), repeat=delta+1))
            for h in family:
                if not any(h):
                    continue
                G = 3*k+2
                for second in (False, True):
                    chart = swap(h) if second else list(h)
                    q, r = witness(chart, g, G)
                    pair = (swap(q), swap(r)) if second else (q, r)
                    require(valid(h, k, delta, G, pair, second), "binary certificate")
                    t = next(i for i, x in enumerate(chart) if x)
                    m = toeplitz(chart[t:], G-g)
                    top = abs(det(m))//divisor(m, G-g-1)
                    require(top == denom(pair), "Smith denominator")
                    count += 1
    check("both charts and independent minors", count > 1000)
    h = [2, 1]
    pair = witness(h, 3, 5)
    other = tuple(map(swap, witness(swap(h), 3, 5)))
    data["binary"] = dict(charts=count, h=h, kappa=1, G=5,
                          Y=[list(map(str, r)) for r in pair],
                          X_plus_Y=[list(map(str, r)) for r in other],
                          denominators=[denom(pair), denom(other)])
    check("asymmetric charts", [denom(pair), denom(other)] == [4, 1])
    changed = list(pair[0])
    changed[-1] += 1
    check("reject incorrect budget", not valid(h, 0, 1, 5, pair))
    check("reject altered coefficient", not valid(h, 1, 1, 5, (changed, pair[1])))
    check("reject false degree", not valid(h, 1, 2, 5, pair))
    check("reject zero form", not valid([0, 0], 1, 1, 5, pair))
    check("reject swapped chart", not valid(h, 1, 1, 5, pair, True))
    check("reject discarded cofactor", not valid(h, 1, 1, 5, (pair[0], [])))
    # Beyond the uniform degree range a jet can have an obstructing tail.
    check("tail criterion", jet([1, 0, 0], [1, 3, 3])[-1] == 3
          and jet([1, 2, 1], [1, 3, 3])[-1] == 0)


def vp(a, p):
    require(a != 0, "zero valuation")
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v


def soluble(m, y, modulus):
    # Equality of lattice indices after adjoining the target column.
    n = len(m)
    rows = [row + [modulus*int(i == j) for j in range(n)] for i, row in enumerate(m)]
    return divisor(rows, n) == divisor([row+[b] for row, b in zip(rows, y)], n)


def local_law():
    count = probes = 0
    for p, v, f, n in product((2, 3, 5), (1, 2), (1, 2, 3), range(1, 6)):
        h = [p**v]*f + [p+1, -1]
        m = toeplitz(h, n)
        predicted = [v*((i+f)//f) for i in range(n-1, -1, -1)]
        orders = [vp(x, p) for x in smith(m)]
        expected = sorted(v*((n-1-i)//f+1) if i < f else 0 for i in range(n))
        require(orders == expected, "local factors")
        for d in range(n):
            y = [0]*d + binomial(n)[:n-d]
            den = lcm(*(x.denominator for x in jet(h, y)))
            require(vp(den, p) == predicted[d], "local denominator")
            count += 1
            if n <= 4 and p != 5:
                threshold = v*(d//f)
                for e in {1, max(1, threshold), threshold+1}:
                    require(soluble(m, y, p**e) == (e <= threshold), "precision")
                    probes += 1
    check("prime power boundary", count == 270 and probes > 120)
    check("reject missing divisibility", smith(toeplitz([4, 2, 1], 2)) == [2, 8])
    check("modular re-solution", soluble(toeplitz([2, 1], 5), [0, 0, 0, 1, 3], 8)
          and not soluble(toeplitz([2, 1], 5), [0, 0, 0, 1, 3], 16))
    data["local"] = dict(denominators=count, precision_probes=probes)


def tail_rows(extra):
    """Normalised tails; extra=True moves every lattice threshold one step up."""
    rows = 0
    ok = True
    for p, m, y in product((2, 3), (1, 2, 3), (Q(2, 3), Q(9, 10))):
        weights = [p**k for k in range(1, m+1)]
        ratios = [y**(k*w) for k, w in enumerate(weights, 1)]
        Z = prod(1/(1-r) for r in ratios)
        C = prod((1-ratios[k])/(1-y**(k*weights[k])) for k in range(1, m))
        require(C <= m, "telescope")
        coeff = [Q(1)]+[Q(0)]*48
        for w, r in zip(weights, ratios):
            for i in range(w, len(coeff)):
                coeff[i] += r*coeff[i-w]
        mass = Q(0)
        last = Q(0)
        for g, term in enumerate(coeff):
            mass += term
            cut = p*(g//p+1+extra)
            normal = (1-mass/Z)/y**cut
            ok &= last <= normal <= C and (m > 1 or normal == 1)
            last = normal
            rows += 1
    return ok, rows


def partition():
    ok, rows = tail_rows(False)
    require(ok, "partition tail")
    check("strict lattice tail", rows == 588)
    check("reject extra lattice step", not tail_rows(True)[0])
    data["tail_thresholds"] = rows


def log_interval(x):
    """Integrate the geometric series for 2/(1-u^2), for x >= 1."""
    u = (x-1)/(x+1)
    require(0 <= u < 1, "log argument")
    low = sum(2*u**(2*i+1)/(2*i+1) for i in range(42))
    return low, low+2*u**85/(85*(1-u*u))


def dyadic():
    a = Q(840896415, 10**9)
    b = a + Q(1, 10**9)
    check("fourth root", a**4 < Q(1, 2) < b**4)
    l, u = log_interval(Q(2))
    x = log_interval(1/(1-a))[0]
    y = log_interval(1/(1-b))[1]
    H = sum(Q(1, i) for i in range(1, 1025))
    c, C = H-10*u-Q(1, 1024), H-10*l
    check("harmonic remainder", c > 0 and c < C)
    # s is reciprocal scale, including the limiting value zero.
    def bracket(s):
        lo = 65-20*C/l+2*s+60*a**10/u*(x+s/5)
        hi = 65-20*c/u+2*s+60*b**10/l*(y+s/5)
        return [lo*10**6//1, hi*10**6//1+1]
    bounds = {str(t): bracket(Q(1, t)) for t in (9, 10)}
    bounds["limit"] = bracket(Q(0))
    check("sharp scale", bounds["10"][1] < 77000000 < bounds["9"][0])
    check("sharp integer coefficient", bounds["limit"][0] > 76000000)
    data["required_coefficient_millionths"] = bounds


def study():
    heights()
    transfers()
    certificates()
    local_law()
    partition()
    dyadic()


def emit():
    print(json.dumps(dict(checks=checks, data=data), indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    study()
    emit()
