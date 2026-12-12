"""Symbolic Stepanov search. No points or point counts enter the linear systems."""

from functools import lru_cache
from math import comb, gcd

from field import Field

PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
          61, 67, 71, 73, 79, 83, 89, 97, 101)


def _trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def _divide(p, f, g):
    rem = f.copy()
    # Sparse curve models often need division by X^d - X^e.
    support = [(i, c) for i, c in enumerate(g) if c]
    d = len(g) - 1
    if len(support) == 2 and g[-1] == 1 and support[0][1] == p - 1:
        shift = d - support[0][0]
        for i in range(len(f) - 1, d - 1, -1):
            rem[i - shift] = (rem[i - shift] + rem[i]) % p
        return rem[d:], _trim(rem[:d])
    quotient = [0] * (len(f) - len(g) + 1)
    inv = pow(g[-1], -1, p)
    while len(rem) >= len(g):
        k = len(rem) - len(g)
        factor = rem[-1] * inv % p
        quotient[k] = factor
        for i, c in support:
            rem[i + k] = (rem[i + k] - c * factor) % p
        _trim(rem)
    return quotient, rem


def _gcd(p, a, b):
    while b:
        a, b = b, _divide(p, a, b)[1]
    return [c * pow(a[-1], -1, p) % p for c in a]


def _power(p, f, n):
    terms = [(i, c) for i, c in enumerate(f) if c]
    result = [1]
    for _ in range(n):
        product = [0] * (len(f) + len(result) - 1)
        for i, c in terms:
            for j, r in enumerate(result):
                if r:
                    product[i + j] = (product[i + j] + c * r) % p
        result = product
    return result


@lru_cache(maxsize=4)
def _scalars(p):
    # Each byte stores one residue. Even the sum of two residues fits.
    if p > 127:
        raise ValueError("the packed solver requires p <= 127")
    return [bytes(k * i % p for i in range(256)) for k in range(p)]


def _axpy(v, w, multiply, reduce_mod):
    v += int.from_bytes(w.translate(multiply), "little")
    return int.from_bytes(v.to_bytes((v.bit_length() + 7) // 8, "little").translate(reduce_mod),
                          "little")


def _reduce(p, column, combination, pivots):
    """Column elimination carrying the combination of input columns."""
    table = _scalars(p)
    while column:
        length = (column.bit_length() + 7) // 8
        lead = column >> (8 * (length - 1))
        if length not in pivots:
            pivots[length] = (column.to_bytes(length, "little"),
                              combination.to_bytes((combination.bit_length() + 7) // 8, "little"),
                              -pow(lead, -1, p))
            break
        v, w, factor = pivots[length]
        mul = table[lead * factor % p]
        column = _axpy(column, v, mul, table[1])
        combination = _axpy(combination, w, mul, table[1])
    return column, combination


def _jets(p, f, step, b, j, order):
    """Numerators of Hasse jets of Z^b f(Z)^e, with e=j(p+1)/2."""
    e = j * ((p + 1) // 2)
    terms = [(i, c) for i, c in enumerate(f) if c]
    jet = {b: 1}
    for m in range(order):
        yield [(k // step, c) for k, c in jet.items()]
        if m + 1 == order:
            break
        # H_{m+1} = (f H'_m + (e-m) f' H_m)/(m+1), valid for m+1 < p.
        nxt = {}
        inv = pow(m + 1, -1, p)
        for k, value in jet.items():
            for i, c in terms:
                r = k + i - 1
                nxt[r] = (nxt.get(r, 0) + c * value * (k + (e - m) * i) * inv) % p
        jet = {k: v for k, v in nxt.items() if v}


def _square_kernel(p, jets, step, B, C, M):
    """Find the first dependence, trying successive x-degree caps A < p."""
    basis = [(b, 0) for b in range(B + 1)] + [(b, 1) for b in range(C + 1)]
    n = len(basis)
    columns = []
    for k, key in enumerate(basis):
        v = sum(c << (8 * (i * M + m))
                for m, jet in enumerate(jets[key][:M]) for i, c in jet)
        columns.append((v, 1 << (8 * (key[0] // step * n + k))))

    # Each column uses only x powers congruent to a+b mod step. Advancing
    # a multiplies the earlier reduced column and its combination by x.
    pivots = [{} for _ in range(step)]
    for a in range(p):
        for k, (b, j) in enumerate(basis):
            v, w = columns[k]
            r = (a + b) % step
            if a and r == 0:
                v <<= 8 * M
                w <<= 8 * n
            v, w = _reduce(p, v, w, pivots[r])
            if not v:
                terms = []
                for pos, coeff in enumerate(w.to_bytes((w.bit_length() + 7) // 8, "little")):
                    if coeff:
                        t, index = divmod(pos, n)
                        u, twist = basis[index]
                        terms.append([t * step + r - u, u, twist, coeff])
                return terms
            columns[k] = v, w
    return None


def _specialize(p, terms, sign, power):
    coeffs = [0] * (1 + max(a + p * b + j * power[-1][0] for a, b, j, c in terms))
    for a, b, j, c in terms:
        start = a + p * b
        if not j:
            coeffs[start] += c
        else:
            for i, v in power:
                coeffs[start + i] += sign * c * v
    return _trim([c % p for c in coeffs])


def _strip(p, coeffs, f):
    """Remove factors supported on the excluded branch locus."""
    if f[0] == 0:
        coeffs = coeffs[next(i for i, c in enumerate(coeffs) if c):]
    while True:
        factor = _gcd(p, coeffs, f)
        if len(factor) == 1:
            return coeffs
        coeffs = _divide(p, coeffs, factor)[0]


def _witness(target, coeffs, M, twist, deg_A, **info):
    if not coeffs or not coeffs[-1]:
        raise ValueError("zero or untrimmed witness")
    return dict(target=target, coeffs=coeffs, M=M, twist=twist, deg_A=deg_A,
                bound=(len(coeffs) - 1) // M, **info)


def _score(w):
    return w["bound"], len(w["coeffs"])


def _box(p, d, B, C, terms):
    """Degree budget and normalized leading term of the translated Wronskian."""
    A = max(t[0] for t in terms)
    h = (p - 1) // 2
    e = h + 1
    budget = A + max(p * B, p * C + d * h)
    leading = None
    if B < e and e + C < p:
        orders = [*range(B + 1), *range(e, e + C + 1)]
        leading = 1
        for j, value in enumerate(orders):
            for i in range(j):
                leading = leading * (value - orders[i]) * pow(j - i, -1, p) % p
    return dict(deg_A=A, B=B, C=C, terms=terms, budget=budget, wronskian=leading)


def square(p, g, f=None, max_shift=7):
    """Search an odd-degree smooth square cover over F_p, with ascending f."""
    field = Field(p)
    _scalars(p)
    if type(max_shift) is not int or max_shift < 0:
        raise ValueError("expected a nonnegative shift cap")
    if type(g) is not int or g < 1:
        raise ValueError("expected positive integral genus")
    d = 2 * g + 1
    f = list(f) if f is not None else [0, p - 1] + [0] * (d - 2) + [1]
    if (len(f) != d + 1 or not f[-1] or
            any(type(c) is not int or not 0 <= c < p for c in f)):
        raise ValueError("expected degree 2g+1 with canonical coefficients")
    df = _trim(field.hasse(f, 1))
    if len(_gcd(p, f, df)) != 1:
        raise ValueError("singular square cover")
    signs = (1, -1)
    frobenius = [0, p - 1] + [0] * (p - 2) + [1]
    branches = _gcd(p, f, frobenius)
    generic = _divide(p, frobenius, branches)[0]
    plain = [_witness(s, generic, 1, False, 1) for s in signs]

    # U = 2f + (Z-X)f', V = -2f. The formal diagonal jets of orders 0,1 vanish.
    tangent = [(i, 0, 0, (2 - i) * c) for i, c in enumerate(f) if c]
    tangent += [(i, 1, 0, c) for i, c in enumerate(df) if c]
    tangent += [(i, 0, 1, -2 * c) for i, c in enumerate(f) if c]
    tangent = [[a, b, j, c % p] for a, b, j, c in tangent if c % p]
    power = [(i, c) for i, c in enumerate(_power(p, f, (p - 1) // 2)) if c]
    raw = [_witness(s, _specialize(p, tangent, s, power), 2, True, d, terms=tangent)
           for s in signs]
    best = [min(pair, key=_score) for pair in zip(raw, plain)]

    step = gcd(*(i - 1 for i, c in enumerate(f) if c))
    limit = min(p - 1, max_shift)
    jets = {(b, j): list(_jets(p, f, step, b, j, min(p, 2 * limit + 1)))
            for b in range(limit + 1) for j in range(2)}
    collapsed = []
    for B in range(g, limit + 1):
        for C in range(max(0, B - g - 1), B - g + 1):
            for M in range(B + 1, min(p + 1, B + C + 2)):
                terms = _square_kernel(p, jets, step, B, C, M)
                if terms is None:
                    break  # all larger orders impose a superset of these constraints
                box = _box(p, d, B, C, terms)
                for k, s in enumerate(signs):
                    coeffs = _specialize(p, terms, s, power)
                    if not coeffs:
                        collapsed.append(dict(M=M, target=s, **box))
                        continue
                    coeffs = _strip(p, coeffs, f)
                    witness = _witness(s, coeffs, M, True, **box)
                    best[k] = min(best[k], witness, key=_score)
    return dict(kind="square", p=p, q=p, g=g, f=f, branches=len(branches) - 1,
                raw=raw, plain=plain, best=best, collapsed=collapsed)


def _trace_kernel(p, target, M):
    """Reduce the first M jets on the conic X²+Y²=target."""
    pivots = {}
    coordinates = {}
    q = p * p
    for degree in range(2 * p * M + 1):
        # At a point X, substitute X+T, Y+T^p and X+T^q. Here M <= p+1.
        c, ab = divmod(degree, q)
        b, a = divmod(ab, p)
        entries = {}
        for m in range(M):
            for j in range(min(m // p, b) + 1):
                k = m - j * p
                if k > a:
                    continue
                u = comb(b, j) * comb(a, k)
                half, odd = divmod(b - j, 2)
                for i in range(half + 1):
                    key = m, odd, a - k + c + 2 * i
                    coeff = u * comb(half, i) * (-1)**i * target**(half - i)
                    entries[key] = (entries.get(key, 0) + coeff) % p
        v = sum(value << (8 * coordinates.setdefault(key, len(coordinates)))
                for key, value in entries.items() if value)
        v, w = _reduce(p, v, 1 << (8 * degree), pivots)
        if not v:
            coeffs = list(w.to_bytes(degree + 1, "little"))
            A = max(i % p for i, u in enumerate(coeffs) if u)
            return _witness(target, coeffs, M, True, A, shift=degree // q)
    return None


def _split_conic(field, target, i):
    """Use the Frobenius action on X ± iY, where Y = X^p, i² = -1."""
    p = field.p
    fixed = field.power(i, p) == i
    if target == 0:
        # If Frobenius interchanges the two lines their only rational
        # intersection is zero. Otherwise X^(2p-1) + X vanishes.
        coeffs = [0, 1] if fixed else [0, 1] + [0] * (2 * p - 3) + [1]
    else:
        # Dickson polynomial D_n(2X,target) = u^n + v^n for u v = target.
        n = p + 1 if fixed else p - 1
        previous, coeffs = [2], [0, 2]
        for _ in range(2, n + 1):
            nxt = [0] + [2 * c % p for c in coeffs]
            for j, c in enumerate(previous):
                nxt[j] = (nxt[j] - target * c) % p
            previous, coeffs = coeffs, nxt
    A = max(j % p for j, c in enumerate(coeffs) if c)
    return _witness(target, coeffs, 1, True, A, split=True)


def artin_schreier(p):
    """Study y^p - y = x² over F_(p²) and all its additive twists."""
    field = Field(p, quadratic=True)
    q = field.q
    i = next(x for x in range(q) if field.mul(x, x) == p - 1)
    raw, plain, kernel, best = [], [], [], []
    for target in range(p):
        # T_t^p is an explicit order-p certificate, T_t = X^(2p)+X²-t.
        coeffs = [0] * (2 * q + 1)
        coeffs[0], coeffs[2 * p], coeffs[2 * q] = (-target) % p, 1, 1
        raw.append(_witness(target, coeffs, p, True, 0))
        plain.append(_witness(target, [0, p - 1] + [0] * (q - 2) + [1], 1, False, 1))
        choices = [_trace_kernel(p, target, m) for m in range(1, p + 2)]
        kernel.append(min([raw[-1], plain[-1]] + [w for w in choices if w], key=_score))
        split = _split_conic(field, target, i)
        best.append(min(kernel[-1], split, key=lambda w: w["bound"]))
    return dict(kind="as", p=p, q=q, g=(p - 1) // 2, f=[0, 0, 1], branches=0,
                raw=raw, plain=plain, kernel=kernel, best=best)


def sweep():
    return ([square(p, g) for p in PRIMES for g in (1, 2, 3)]
            + [artin_schreier(p) for p in (3, 5, 7)])
