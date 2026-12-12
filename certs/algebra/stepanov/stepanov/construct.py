"""Build symbolic Stepanov systems without enumerating rational points."""

from functools import cache
from math import isqrt

from .algebra import Poly, check, dependency, hasse_weight
from .curves import Curve, finish, inspect_witness, validate_model


def basis(h, d, stop):
    """Normal monomials of strictly increasing weight h*i + d*j."""
    for w in range(stop):
        for j in range(h):
            if w >= d*j and (w - d*j) % h == 0:
                yield (w - d*j) // h, j


def system(C, m):
    """Columns of the global identities for orders 0,...,m-1.

    At an ordinary point replace the high factor b^q by b *after*
    differentiation. Clear denominators simultaneously at each order.
    """
    F, f = C.F, C.rhs
    one, zero = f**0, Poly(F, {})
    y = one.shift(j=1)
    if C.quad:
        # Y(X+T) = Y sum_k G_k T^k / f^k.
        powers, G = [one], [one]
        for k in range(1, m):
            r = f.hasse(k) * powers[-1]
            for i in range(1, k):
                r = r - G[i]*G[k-i]
            G.append(r.shift(scale=F.inv[2]))
            powers.append(powers[-1]*f)
    else:
        # (Y + H)^p - Y - H = f(X+T) determines each new H_k.
        Y = [y]
        for k in range(1, m):
            prev = Y[k//F.p].frobenius(F.p) if k % F.p == 0 else zero
            Y.append(prev - f.hasse(k))

    @cache
    def yjet(j, k):
        if j == 0:
            return one if k == 0 else zero
        if C.quad:
            return G[k].shift(j=1)
        if j == 1:
            return Y[k]
        return sum((Y[l]*yjet(j-1, k-l) for l in range(k+1)), zero)

    @cache
    def low(i, j, k):
        r = zero
        for l in range(min(i, k)+1):
            b = hasse_weight((i,), (l,), F.p)
            if b:
                a = yjet(j, k-l).shift(i-l, scale=b)
                r = r + (a*powers[l] if C.quad else a)
        return r

    def column(i, j, u, v):
        data = {}
        for k in range(m):
            reduced = C.reduce(low(i, j, k).shift(u, v))
            for (a, b), value in reduced.data.items():
                data[k, b, a] = value
            if C.quad and v == 0 and 2*k + j < m and i >= k:
                # At y=0, ord(x-alpha)=2. Force the folded coefficient
                # to vanish at every rational root by divisibility by f.
                b = hasse_weight((i,), (k,), F.p)
                rem = one.shift(i-k+u, scale=b).remainder(f)
                for (a, _), value in rem.data.items():
                    data[m+k, j, a] = value
        return data
    return column


def solve(C, m, *, square=False):
    """Return the first exact dependence ordered by pole at infinity."""
    q, h, d = C.F.q, C.h, C.d
    stride = isqrt(q) if square else 1
    check(not square or (q == m*m and m == stride and C.quad), "square construction")
    column = None if square else system(C, m)
    lows = list(basis(h, d, q//stride))
    labels = []

    def columns():
        for u, v in basis(h, d, 4096//q + 1):
            if C.c and v and not u:
                continue  # keep b regular above x = 0
            for i, j in lows:
                pole = (h*u+d*v)*q + (h*i+d*j)*stride
                if pole > 4096:
                    return
                if square:
                    # All positive orders < m vanish in a^m b^q. The
                    # constant identity is a^m b=0 after summation.
                    a = C.reduce(Poly(C.F, {(i*stride, j*stride): 1}))
                    labels.append((a, u, v))
                    yield C.reduce(a.shift(u, v)).data
                else:
                    labels.append((Poly(C.F, {(i, j): 1}), u, v))
                    yield column(i, j, u, v)

    kernel = dependency(columns(), C.F)
    check(kernel, "no symbolic dependence within pole budget")
    data = {}
    for index, coeff in kernel.items():
        a, u, v = labels[index]
        for (i, j), b in a.data.items():
            key = (i, j, u, v)
            data[key] = C.F.add[data.get(key, 0)][C.F.mul[coeff][b]]
    support = sorted((key for key in data if data[key]), key=C.weight)
    scale = C.F.mul[C.F.inv[data[support[-1]]]]
    return [[*key, scale[data[key]]] for key in support]


def construct(family, p, modulus, f, m, c=0, *, square=False):
    quad = family == "quad"
    h = 2 if quad else p
    result = dict(kind="curve", family=family, p=p, modulus=list(modulus), f=f,
                  c=c, m=m, genus=h-1 if c else (h-1)*(len(f)-2)//2,
                  base=1+int(bool(c)), twists=[])
    F, _ = validate_model(result)
    if quad:
        nonsquare = next(a for a in F.elements if F.power(a, (F.q-1)//2) == p-1)
        twists = [(1, 0), (nonsquare, 0)]
    else:
        twists = [(1, next(a for a in F.elements if F.trace(a) == t)) for t in range(p)]
    for factor, shift in twists:
        C = Curve(result, factor, shift)
        terms = solve(C, m, square=square)
        witness = inspect_witness(C, m, terms)
        result["twists"].append(dict(factor=factor, shift=shift, terms=terms, **witness))
    finish(result)
    return result
