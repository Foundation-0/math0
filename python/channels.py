"""Finite-channel, divergence and decoder certificates in bits."""
from fractions import Fraction as F
from math import isqrt, prod

from bounds import LN2, log_bounds

KINDS = {"dmc", "dpi", "fano", "pinsker"}


def require(truth):
    if not truth:
        raise ValueError("channel certificate failed")


def nat(x, low, high):
    require(x.denominator == 1 and low <= x <= high)
    return int(x)


def probability(p, *, positive=False):
    require(sum(p) == 1 and min(p) >= 0 and (not positive or min(p) > 0))


def matrix(v, rows, cols):
    require(len(v) == rows * cols)
    return [v[i:i+cols] for i in range(0, len(v), cols)]


def push(p, w):
    return [sum(a*b for a, b in zip(p, col)) for col in zip(*w)]


def ratio_power(p, ref, b):
    # exp2(b D(p || ref)). The integrality test is essential.
    return prod(((x/y) ** nat(b*x, 1, b) for x, y in zip(p, ref) if x), start=F(1))


def dmc_claim(mode, p, w, b):
    probability(p, positive=True)
    for row in w:
        probability(row)
    a, c = w
    if mode == 0:
        require(len(a) == 2 and a == c[::-1])
    elif mode == 1:
        require(len(a) == 3 and a == c[::-1] and a[-1] == 0)
    else:
        require(mode in (2, 3) and a == [1, 0] and 0 < c[0] < 1)
    out = push(p, w)
    probability(out, positive=True)
    exp = [ratio_power(r, out, b) for r in w]
    if mode != 3:
        require(exp[0] == exp[1])
    intervals = [log_bounds(u) for u in exp]
    lower = sum(x*t[0] for x, t in zip(p, intervals)) / b
    upper = max(t[1] for t in intervals) / b
    require(0 <= upper - lower < F(1, 10**9))
    return [*out, *exp, lower, upper]


def fano_claim(rows, decode):
    # Integer counts for (truth, observation). Measure H(X|Y) directly.
    n = len(rows)
    total = sum(map(sum, rows))
    require(1 <= total <= 32)
    err = total
    lhs = F(1)
    for d, col in zip(decode, zip(*rows)):
        mass = sum(col)
        require(mass > 0 and col[d] == max(col))
        err -= col[d]
        for count in col:
            if count:
                lhs *= F(mass, count) ** count
    require(0 < err < total)
    rhs = F(total, total-err) ** (total-err) * F(total*(n-1), err) ** err
    require(lhs <= rhs)
    return [F(err, total), lhs, rhs, log_bounds(lhs)[0]/total, log_bounds(rhs)[1]/total]


def pinsker_claim(p, ref, b):
    probability(p)
    probability(ref, positive=True)
    exp = ratio_power(p, ref, b)
    delta = sum(abs(x-y) for x, y in zip(p, ref))
    lo, hi = (x/b for x in log_bounds(exp))
    require(lo * LN2[0] >= delta**2 / 2)
    return [exp, delta, lo, hi, *LN2]


def sqrtq(x):
    u = F(isqrt(x.numerator), isqrt(x.denominator))
    require(u*u == x)
    return u


def metrics(p, ref):
    probability(p, positive=True)
    probability(ref, positive=True)
    ratios = [x/y for x, y in zip(p, ref)]
    roots = list(map(sqrtq, ratios))
    tv = sum(abs(x-y) for x, y in zip(p, ref))/2
    chi = sum((r-1)**2*y for r, y in zip(ratios, ref))
    hell = 1 - sum(u*y for u, y in zip(roots, ref))
    return roots, [tv, chi, hell]


def dpi_claim(p, ref, stages):
    u, old = metrics(p, ref)
    result = [*u, *old]
    for w in stages:
        for row in w:
            probability(row)
        nxt, base = push(p, w), push(ref, w)
        v, new = metrics(nxt, base)
        tv = chi = hell = F(0)
        for j, col in enumerate(zip(*w)):
            pos = neg = F(0)
            for i, weight in enumerate(col):
                signed = weight * (p[i]-ref[i])
                pos += max(signed, 0)
                neg += max(-signed, 0)
                chi += weight*ref[i]*(u[i]**2-v[j]**2)**2
                hell += weight*ref[i]*(u[i]-v[j])**2/(2*v[j])
            tv += min(pos, neg)
        drops = [tv, chi, hell]
        require(min(drops) >= 0 and drops == [a-b for a, b in zip(old, new)])
        result.extend([*nxt, *base, *v, *new, *drops])
        p, ref, u, old = nxt, base, v, new
    return result


def verify(kind, name, values):
    v = values
    if kind == "dmc":
        mode, m, b = nat(v[0], 0, 3), nat(v[1], 2, 3), nat(v[2], 1, 32)
        end = 5 + 2*m
        require(v[end:] == dmc_claim(mode, v[3:5], matrix(v[5:end], 2, m), b))
    elif kind == "fano":
        n = nat(v[0], 2, 5)
        end = 1+n*n
        w = matrix([nat(t, 0, 32) for t in v[1:end]], n, n)
        decode = [nat(t, 0, n-1) for t in v[end:end+n]]
        require(len(decode) == n and v[end+n:] == fano_claim(w, decode))
    elif kind == "pinsker":
        n, b = nat(v[0], 2, 8), nat(v[1], 1, 64)
        require(len(v) == 2*n+8)
        require(v[2+2*n:] == pinsker_claim(v[2:2+n], v[2+n:2+2*n], b))
    elif kind == "dpi":
        x, y, z = (nat(v[i], 1, 8) for i in range(3))
        k = 3 + 2*x
        end = k+x*y+y*z
        stages = [matrix(v[k:k+x*y], x, y), matrix(v[k+x*y:end], y, z)]
        require(v[end:] == dpi_claim(v[3:3+x], v[3+x:k], stages))
    else:
        raise ValueError("unknown channel record")


def records():
    half = F(1, 2)
    # Equalizing Z(1/3) row divergences gives 3/(2 + 3 sqrt(3)).
    # Only the resulting feasible input is used by the dual bound.
    unit = 10**18
    z_mass = F(3*unit, 2*unit + 3*isqrt(3*unit**2)).limit_denominator(10**6)
    for name, mode, b, s, w in [
        ("bsc", 0, 4, half, [[3, 1], [1, 3]]),
        ("bec", 1, 3, half, [[2, 1, 0], [0, 1, 2]]),
        ("noiseless", 0, 1, half, [[1, 0], [0, 1]]),
        ("z_half", 2, 2, F(2, 5), [[2, 0], [1, 1]]),
        ("z_third", 3, 3, z_mass, [[3, 0], [1, 2]]),
    ]:
        p = [1-s, s]
        rows = [[F(t,b) for t in r] for r in w]
        yield ("dmc", name, mode, len(w[0]), b, *p, *sum(rows, []), *dmc_claim(mode,p,rows,b))
    for name, w in [
        ("binary", [[3,1], [1,3]]),
        ("ternary", [[2,1,1], [1,2,1], [1,1,2]]),
        ("strict", [[5,1,0], [1,4,1], [1,0,3]]),
    ]:
        d = list(range(len(w)))
        yield ("fano", name, len(w), *sum(w, []), *d, *fano_claim(w,d))
    for name, weights, other in [
        ("balanced", [9,7], [8,8]), ("equal", [1,3], [1,3]),
        ("ternary", [4,1,5], [1,4,5]), ("zero_mass", [1,0], [1,1]),
    ]:
        b = sum(weights)
        p = [F(t,b) for t in weights]
        ref = [F(t,sum(other)) for t in other]
        yield ("pinsker", name, len(p), b, *p, *ref, *pinsker_claim(p,ref,b))
    p = [F(2,5), F(1,10), half]
    ref = [p[1], p[0], half]
    erase = [[half,0,0,half], [0,half,0,half], [0,0,half,half]]
    merge = [[half,0,half], [0,half,half], [0,0,1], [0,0,1]]
    identity = [[1,0,0], [0,1,0], [0,0,1]]
    for name, a, b in [("erasures", erase, merge), ("reversible", identity, identity)]:
        yield ("dpi", name, 3, len(b), 3, *p, *ref, *sum(a, []), *sum(b, []),
               *dpi_claim(p, ref, [a,b]))
