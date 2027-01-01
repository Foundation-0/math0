"""Linear flattenings, special tensors and structured products."""

from itertools import product, combinations, combinations_with_replacement
from math import comb
from random import Random
from minor import add, require, wedge, flatten, witness, mm, shapes, prime
from quartic import expand, rank_terms, quartic, partials


def ceildiv(a, b):
    return -(-a // b)


def hook(d):
    """Young (2,1) to (2,2) on exterior squares modulo Pluecker relations."""
    E = list(combinations(range(d), 2))
    pairs = list(combinations_with_replacement(E, 2))
    rel = {}
    for i, j, k, l in combinations(range(d), 4):
        rel[((i, j), (k, l))] = [(((i, k), (j, l)), 1), (((i, l), (j, k)), -1)]
    ops = []
    for a in range(d):
        op = []
        for j, (e, z) in enumerate(product(E, range(d))):
            if a == z:
                continue
            f = tuple(sorted((a, z)))
            x = tuple(sorted((e, f)))
            for y, m in rel.get(x, [(x, 1)]):
                op.append((pairs.index(y), j, m if a < z else -m))
        ops.append(op)
    return ops


def koszul(T, d, k, b, c, p=101):
    W = witness(flatten(T, wedge(d, k), b, c), p)
    W.update(d=d, k=k, unit=comb(d - 1, k))
    W["lb"] = ceildiv(W["size"], W["unit"])
    return W


def young(T, d, b, c):
    ops = hook(d)
    unit = witness(flatten([(0, 0, 0, 1)], ops, 1, 1), 0)
    r = comb(d, 2)
    s = d - 1
    cap = r * s - comb(s, 2) - comb(s, 3)
    require(unit["size"] == cap, "Pieri rank")
    W = witness(flatten(T, ops, b, c))
    W.update(d=d, unit=cap, simple=unit, lb=ceildiv(W["size"], cap))
    return W


def projection(T, a, d, seed=65):
    gen = Random(seed)
    P = [[gen.randrange(-3, 4) for _ in range(d)] for _ in range(a)]
    return P, [(i, b, c, x * v) for j, b, c, x in T for i, v in enumerate(P[j]) if v]


def commutator(T, n):
    I, X, Y = [[[0] * n for _ in range(n)] for _ in range(3)]
    for a, b, c, z in T:
        if a < 3:
            (I, X, Y)[a][c][b] += z
    require(
        all(I[i][j] == int(i == j) for i, j in product(range(n), repeat=2)),
        "identity slice",
    )
    M = [{} for _ in range(n)]
    for i, j, k in product(range(n), repeat=3):
        add(M[i], j, X[i][k] * Y[k][j] - Y[i][k] * X[k][j])
    W = witness(M, 0)
    W.update(X=X, Y=Y, lb=n + ceildiv(W["size"], 2))
    return W


def shifted(T, a, b, c):
    """The y-shifted x-partial derivatives of a trilinear polynomial."""
    mons = list(combinations_with_replacement(range(b), 2))
    M = [{} for _ in range(a * b)]
    for i, j, k, x in T:
        for l in range(b):
            add(M[i * b + l], mons.index(tuple(sorted((j, l)))) * c + k, x)
    W = witness(M)
    W.update(unit=b, lb=ceildiv(W["size"], b))
    return W


def matrix_family():
    data = {}
    bounds = {}
    for u in range(2, 7):
        for v in range(u, 7):
            d = u + v - 1
            k = u - 1
            q = comb(d - 1, k)
            M = [(i * v + j, j, i, 1) for i, j in product(range(u), range(v))]
            ex = {}
            for a in range(3, min(5, u * v) + 1):
                P, T = projection(M, u * v, a)
                ex["Y" + str(a)] = dict(P=P, proof=young(T, a, v, u))
            if u == v:
                T = [(0, i, i, 1) for i in range(u)] + [(1, i, i, i) for i in range(u)]
                T.extend((2, i, (i + 1) % u, 1) for i in range(u))
                ex["comm"] = commutator(T, u)
                require(ex["comm"]["size"] == u, "commutator")
            ex["shift"] = shifted(M, u * v, v, u)
            scores = {}
            for h in range(u) if u <= 4 else (0, 2 if u == 5 else 3):
                scores[h] = []
                for s in shapes(u, v, h):
                    W = koszul(mm(u, v, s), d, k, v, u, 0 if u <= 3 else 101)
                    scores[h].append(W["size"])
                    if h == 0:
                        require(W["size"] == d * q, "LO minor")
                    ex["K" + "".join(map(str, s))] = W
            data[str(u) + str(v)] = ex
            for w in range(v, 7):
                lb, h = max((h + ceildiv(w * min(L), q), h) for h, L in scores.items())
                y = max(
                    ceildiv(w * r["proof"]["size"], r["proof"]["unit"])
                    for z, r in ex.items()
                    if z.startswith("Y")
                )
                bounds[f"{u}{v}{w}"] = (d * w, lb, h, q, min(scores[h]), y)
    return bounds, data


def little_cw():
    data = {}
    for q, k in [(2, 2), (3, 2), (4, 1)]:
        T = [
            (a, b, c)
            for i in range(1, q + 1)
            for a, b, c in ((0, i, i), (i, 0, i), (i, i, 0))
        ]
        n = (q + 1) ** 2
        U = [
            (a * (q + 1) + x, b * (q + 1) + y, c * (q + 1) + z, 1)
            for (a, b, c), (x, y, z) in product(T, repeat=2)
        ]
        P, V = projection(U, n, 2 * k + 1)
        W = koszul(V, 2 * k + 1, k, n, n)
        require(W["lb"] == (q + 2) ** 2 - int(q == 2), "CGLV")
        data[str(q)] = dict(P=P, proof=W)
    return data


def explicit():
    result = {}
    for n in (4, 5, 6):
        if n == 6:
            gen = Random(19)
            A, B, C = range(n), (0, 1, 2, 2, 3, 4), (-7, -5, -5, -4, -4, -2)
            T = [
                (i, j, k, gen.randrange(1, 9))
                for i, j, k in product(range(n), repeat=3)
                if A[i] + B[j] + C[k] == 0
            ]
            rec = dict(weights=[list(A), B, C])
        else:
            terms = rank_terms(n, 2 * n - 1, 0)
            T = expand(n, terms)
            rec = dict(terms=terms)
        rec["T"] = T
        rec["concise"] = witness(
            [{j * n + k: v for a, j, k, v in T if a == i} for i in range(n)], 0
        )
        require(rec["concise"]["size"] == n, "A-concise")
        rec["young"] = young(T, n, n, n)
        if n == 4:
            Q = quartic(T, 101)
            rec["quartic"] = list(Q.values())
            rec["Macaulay"] = witness(partials(Q))
            require(rec["Macaulay"]["size"] == 220, "Jacobian")
        elif n == 5:
            rec["K"] = koszul(T, 5, 2, 5, 5)
            require(rec["K"]["size"] == 50, "order 5")
        else:
            rec["quotients"] = []
            for a in range(n):
                W = koszul(
                    [(i - int(i > a), j, k, z) for i, j, k, z in T if i != a],
                    5,
                    2,
                    n,
                    n,
                )
                require(W["size"] >= 55, "order 6")
                rec["quotients"].append(W)
        result[str(n)] = rec
    return result


def cliff(pos, neg):
    n = 1 << (pos + neg)
    out = []
    for i, j in product(range(n), repeat=2):
        s = sum((j % (1 << a)).bit_count() for a in range(pos + neg) if i >> a & 1)
        s += ((i & j) >> pos).bit_count()
        out.append((i, j, i ^ j, (-1) ** s))
    return out


def octonion():
    H = {(i, j): (k, x) for i, j, k, x in cliff(0, 2)}
    out = []
    for i, j in product(range(8), repeat=2):
        a, b = i % 4, j % 4
        k, x = H[b, a] if j >= 4 else H[a, b]
        if i >= 4 and b:
            x = -x
        if i >= 4 and j >= 4:
            x = -x
        out.append((i, j, k + 4 * ((i ^ j) >> 2), x))
    return out


def norm_identity(T, n):
    A = {(i, j): (k, x) for i, j, k, x in T}

    def dot(i, j, l, m):
        k, x = A[i, l]
        t, y = A[j, m]
        return x * y if k == t else 0

    for i, j, l, m in product(range(n), repeat=4):
        require(dot(i, j, l, m) + dot(j, i, l, m) == 2 * int(i == j and l == m), "norm")


def hamilton_upper(T):
    signs = [(1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1)]
    mask = {(0, 0, 0): 8, (3, 2, 1): -8, (1, 3, 2): -8, (2, 1, 3): -8}
    coeff = {(i, j, k): x for i, j, k, x in T}
    for i, j, k in product(range(4), repeat=3):
        v = sum(row[i] * row[j] * row[k] for row in signs) * (-1 if k == 0 else 1)
        require(
            v + mask.get((i, j, k), 0) == 4 * coeff.get((i, j, k), 0), "Hamilton H8"
        )
    return [signs, sorted(mask.items())]


def algebras():
    data = {}
    for name, T in [
        ("H", cliff(0, 2)),
        ("O", octonion()),
        ("Cl30", cliff(3, 0)),
        ("Cl03", cliff(0, 3)),
        ("Cl22", cliff(2, 2)),
        ("Cl04", cliff(0, 4)),
    ]:
        n = max(i for i, j, k, x in T) + 1
        rec = dict(T=T, comm=commutator(T, n))
        if name != "O":
            rec["model"] = matrix_model(
                *(map(int, name[2:]) if name != "H" else (0, 2))
            )
        if name in ("H", "O"):
            norm_identity(T, n)
        if name == "H":
            rec["upper"] = hamilton_upper(T)
        if n >= 8:
            for k in (2, 3) if n == 8 else (2,):
                P, V = projection(T, n, 2 * k + 1)
                rec["K" + str(k)] = dict(P=P, proof=koszul(V, 2 * k + 1, k, n, n))
        data[name] = rec
    return data


def matrix_model(pos, neg):
    # Real signed-monomial gamma matrices followed by diagonal rescaling over C.
    I = ((1, 0), (0, 1))
    X = ((0, 1), (1, 0))
    Z = ((1, 0), (0, -1))
    J = ((0, 1), (-1, 0))

    def kron(A, B):
        return [[x * y for x in row for y in r] for row in A for r in B]

    def mult(A, B):
        return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    def block(A, B):
        return [list(r) + [0, 0] for r in A] + [[0, 0] + list(r) for r in B]

    m = pos + neg
    if m == 2:
        G = [X, J]
    elif m == 3:
        G = [block(X, X), block(Z, Z), block(J, [[0, -1], [1, 0]])]
    else:
        G = [kron(X, I), kron(Z, X), kron(J, I), kron(Z, J)]
    n = len(G[0])
    D = [[int(i == j) for j in range(n)] for i in range(n)]
    R = []
    for i in range(1 << m):
        A = D
        for l, g in enumerate(G):
            if i >> l & 1:
                A = mult(A, g)
        R.append(A)
    p0 = 1 if m == 2 else 2
    for i, j, k, x in cliff(p0, m - p0):
        require(mult(R[i], R[j]) == [[x * y for y in r] for r in R[k]], "gamma law")
    phases = [
        sum(1 for a in range(m) if bool(i >> a & 1) and (a < pos) != (a < p0))
        for i in range(1 << m)
    ]
    proto = {(i, j): x for i, j, k, x in cliff(p0, m - p0)}
    for i, j, k, x in cliff(pos, neg):
        require(
            (phases[i] + phases[j] - phases[k] + 2 * int(x != proto[i, j])) % 4 == 0,
            "rescaling",
        )
    W = witness(
        [
            {i * n + j: x for i, row in enumerate(A) for j, x in enumerate(row) if x}
            for A in R
        ],
        0,
    )
    require(W["size"] == 1 << m, "faithful")
    return dict(phase_i=phases, basis=R, proof=W)


def evaluation(points, p):
    require(p == 0 or prime(p), "field")
    n = len(points)
    V = [
        {j: (pow(t, j, p) if p else t**j) for j in range(n) if t or j == 0}
        for t in points
    ]
    W = witness(V, p)
    require(W["size"] == n, "Vandermonde")
    return W


def quotient(n, p, s):
    # x^n=s. For s=0 use full-product interpolation and then truncate.
    if s:
        pts = [t for t in range(p) if (pow(t, n, p) - s) % p == 0]
        require(len(pts) == n, "split roots")
    else:
        pts = list(range(2 * n - 1))
    E = evaluation(pts, p)
    for i in range(2 * n - 1):
        for t in pts:
            if s:
                require(
                    (pow(t, i, p) - pow(t, i % n, p) * s ** (i // n)) % p == 0, "wrap"
                )
    return dict(
        roots=pts,
        eval=E,
        unit=witness([{i: 1} for i in range(n)], p),
        rank=n if s else 2 * n - 1,
        border=n,
    )


def nonsplit():
    # F7[x]/(x^8+1). Quadratic CRT, with three products per factor.
    p = 7
    polys = [
        (c, b, 1)
        for c in range(p)
        for b in range(p)
        if all((t * t + b * t + c) % p for t in range(p))
    ]
    factors = []
    M = []
    for c, b, _ in polys:
        u, v = 1, 0
        A, B = {}, {}
        for i in range(8):
            if u:
                A[i] = u
            if v:
                B[i] = v
            u, v = -c * v % p, (u - b * v) % p
        if (u, v) == (p - 1, 0):
            M.extend([A, B])
            factors.append([c, b, 1])
    W = witness(M, p)
    require(len(factors) == 4 and W["size"] == 8, "CRT")
    for c, b, _ in factors:
        for a, d, e, f in product(range(2), repeat=4):
            z = a * e
            t = d * f
            y = (a + d) * (e + f)
            require(
                (z - c * t, y - z - t - b * t)
                == (a * e - c * d * f, a * f + d * e - b * d * f),
                "quadratic",
            )
    return dict(
        factors=factors,
        crt=W,
        unit=witness([{i: 1} for i in range(8)], p),
        rank=12,
        border=8,
    )


def convolution():
    data = {}
    for p, n in [
        (97, 3),
        (97, 4),
        (97, 6),
        (97, 8),
        (97, 12),
        (97, 16),
        (257, 32),
        (257, 64),
        (257, 128),
    ]:
        for s in [1, -1]:
            data[f"F{p}_n{n}_s{s}"] = quotient(n, p, s)
    for n in (2, 3, 4, 6, 8, 12, 16):
        for p in (0, 97):
            data[f"F{p}_n{n}_s0"] = quotient(n, p, 0)
    data["F7_n8_s-1"] = nonsplit()
    return data


def geometric(p, n, s):
    # All n roots are t*g^j. Verify both inverse identities by ratios of roots.
    require(prime(p) and (p - 1) % (2 * n if s == -1 else n) == 0, "parameters")
    order = 2 * n if s == -1 else n
    for a in range(2, p):
        h = pow(a, (p - 1) // order, p)
        if pow(h, order // 2, p) == p - 1:
            break
    t, g = (h, h * h % p) if s == -1 else (1, h)
    roots = [t * pow(g, j, p) % p for j in range(n)]
    require(
        len(set(roots)) == n and all(pow(x, n, p) == s % p for x in roots),
        "distinct roots",
    )
    u = pow(n, -1, p)
    for i in range(n):
        z = pow(g, i, p)
        require(
            u * sum(pow(z, j, p) for j in range(n)) % p == int(i == 0),
            "geometric identity",
        )
    det = 1
    for j, x in enumerate(roots):
        for y in roots[:j]:
            det = det * (x - y) % p
    require(det != 0, "Vandermonde determinant")
    return dict(
        p=p,
        size=n,
        det=det,
        roots=roots,
        M=[[pow(x, k, p) for k in range(n)] for x in roots],
        N=[[u * pow(x, -k, p) % p for x in roots] for k in range(n)],
    )


def large_products():
    out = {}
    for p in (3329, 8380417, 2**31 - 2**27 + 1, 2**31 - 2**24 + 1):
        for s in (1, -1):
            n = 256
            factors = 128 if (p, s) == (3329, -1) else n
            W = geometric(p, factors, s)
            if factors < n:
                require(
                    all(pow(z, (p - 1) // 2, p) == p - 1 for z in W["roots"]),
                    "quadratic factors",
                )
            out[f"F{p}_n{n}_s{s}"] = dict(
                unit=witness([{i: 1} for i in range(n)], p),
                transform=W,
                rank=2 * n - factors,
                border=n,
            )
    require(all(comb(256, j) % 2 == 0 for j in range(1, 256)), "Frobenius")
    out["Z8192_n256_s-1"] = dict(
        unit=witness([{i: 1} for i in range(256)], 2), rank_lower=511, base_prime=2
    )
    return out
