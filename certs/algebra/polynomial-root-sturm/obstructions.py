"""Exact conditioning experiments tied to checked isolation rows."""

from fractions import Fraction as Q
from math import factorial

from exact import (derivative, evaluate, integer_chain, poly, require, variation)
from families import binary32


def _coefficients(row):
    return poly(map(Q, row["chain"][0]))


def wilkinson(index):
    p, q = (_coefficients(index[key]) for key in ("W20", "W20-perturbed"))
    require(len(p) == len(q) == 21 and p[-1] == q[-1] == 1, "degree or lead")
    require(all(c.denominator == 1 for c in p), "integer coefficients")
    require(all(evaluate(p, k) == 0 for k in range(1, 21)), "integer roots")
    require(p[0] == factorial(20) and p[19] == -210, "symmetric functions")
    delta = q[19] - p[19]
    require(delta == -Q(1, 2**23) and p[:19] == q[:19], "perturbation")
    relative = abs(delta / p[19])
    require(0 < relative < Q(1, 10**8), "relative perturbation too large")
    table = []
    for f, name in [(p, "W20"), (q, "W20-perturbed")]:
        rows = integer_chain(f)
        values = [variation(rows, x) for x in (0, 21)]
        require(all(evaluate(f, x) for x in (0, 21)), "endpoint root")
        require(values == index[name]["infinity"], "roots outside (0,21)")
        table.append(values)
    require(table == [[20, 0], [15, 5]], "Wilkinson count")
    return dict(name="W20", delta=str(delta), relative=str(relative),
                endpoints=[0, 21], variations=table, lost_real=10, new_pairs=5)


def _horner32(p, x):
    y = Q(0)
    for c in reversed(p):
        require(c == binary32(c), "coefficient must be representable")
        y = binary32(binary32(y*x) + c)
    return y


def _normal(bits):
    """Decode a positive normal finite binary32 into a rational."""
    e, fraction = divmod(bits, 1 << 23)
    require(0 < e < 255, "expected normal value")
    return (2**23 + fraction) * Q(2)**(e-150)


def _cell(left, right):
    lo, hi = 1 << 23, 0x7f7fffff
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if _normal(mid) <= left:
            lo = mid
        else:
            hi = mid
    k = lo if 2*left < _normal(lo) + _normal(hi) else hi
    x = _normal(k)
    require(_normal(k-1) + x < 2*left < 2*right < x + _normal(k+1),
            "pair crosses a rounding boundary")
    require(binary32(left) == binary32(right) == x, "rounding disagreement")
    return x, f"0x{k:08x}"


def mignotte(index, m, tangent):
    name = ("tangent-" if tangent else "integer-") + str(2*m)
    row = index[name]
    p = _coefficients(row)
    a = p[1] / 2
    require(p == tuple([-1, 2*a, -a*a] + [0]*(2*m-3) + [1]), "Mignotte form")
    i = 2 if tangent else 1
    (l, u), (v, r) = [list(map(Q, b)) for b in row["brackets"][i:i+2]]
    require(0 < l < u < v < r, "distinct positive roots")
    lower, upper, scale = v-u, r-l, 1/a**(m+1)
    x, word = _cell(l, r)
    result = dict(name=name, a=str(a), pair=[i, i+1], scale=str(scale),
                  gap_bounds=[str(lower), str(upper)], binary32=word, value=str(x))
    if tangent:
        step = Q(1, 2**96)
        require(a % step == 0 and (a-step)**m * (m-1)**(m-1) <= m**m
                < a**m * (m-1)**(m-1), "tangency threshold")
        require(a*l > 1 and upper < scale, "strict separation bound")
        counts = []
        for k in (1, 11):
            other = index[f"rounded-{2*m}-{k}"]
            require(_coefficients(other) == tuple(binary32(k*c) for c in p),
                    "coefficient rounding")
            counts.append(len(other["brackets"]))
        require(counts == [4 if m == 5 else 2, 2], "rounded real counts")
        result["rounded_counts"] = counts
    else:
        require(a == 1024 and u < x == 1/a < v, "central pair")
        require(2*scale < lower and upper < 3*scale, "integer gap bounds")
        exact = [evaluate(f, x) for f in (p, derivative(p))]
        rounded = [_horner32(f, x) for f in (p, derivative(p))]
        require(all(exact) and rounded == [0, 0], "false double root")
        result["exact_at_center"] = list(map(str, exact))
        result["horner32_at_center"] = list(map(str, rounded))
    return result


def witnesses(roots):
    index = {r["name"]: r for r in roots}
    return [wilkinson(index)] + [mignotte(index, m, flag)
                                 for m in (3, 4, 5) for flag in (False, True)]
