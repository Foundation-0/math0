#!/usr/bin/env python3
# verify_ultra_witt_fmm.py -- exact-arithmetic verifier for the
# zero-target thresholds and fixed matrix multiplication schemes.
#
# Guarantees: 100 percent stdlib int/Fraction arithmetic (zero floats,
# zero bare asserts), deterministic byte-identical output under
#   python3 -I -B            (isolated, no bytecode)
#   python3 -I -O -B         (optimized mode; no asserts exist to strip)
#   python3 -I -B -W error   (warnings escalate to errors; none emitted)
# with empty stderr and no __pycache__ created.
#
# Sections:
#   A  exact GF(2)/GF(3)/Q toolkit, packed-vs-list cross-validation
#   B  FMM tensors: Strassen rank-7 identity over Z, GF(p)/Q flattening ranks
#   C  general mod-p to mod-p^2 Witt-carry lift/obstruction tester
#   D  zero-target witness certificates (28 binary, 32 ternary) rebuilt
#   E  independent lift tests rediscovering the witness obstructions
#   F  ternary plane-diagonal incidence enumeration (nullity 8, minimum 32)
#   G  shape-sieve case-split exhaustion re-derivation
#   H  tests of first-step lifting shortcuts

import sys
from fractions import Fraction
from itertools import product

CHECKS = [0]


def check(cond, msg):
    CHECKS[0] += 1
    if not cond:
        raise RuntimeError('VERIFICATION FAILED: ' + msg)


def say(msg):
    sys.stdout.write(msg + '\n')


def lcg(seed):
    state = [seed % (1 << 64)]

    def nxt():
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return state[0]

    return nxt


# ---------------------------------------------------------------- fields
# Packed GF(p) vectors: p=2 -> one int bitmask; p=3 -> (lo, hi) int pair
# (lo bit i set means digit 1, hi bit i set means digit 2).

def make_field(p, width):
    mask = (1 << width) - 1
    if p == 2:
        def add(a, b):
            return (a ^ b) & mask

        def neg(a):
            return a

        def mul(a, s):
            return a if (s % 2) else 0

        def digit(a, i):
            return (a >> i) & 1

        def pack(vals):
            v = 0
            for i, x in enumerate(vals):
                if x % 2:
                    v |= (1 << i)
            return v

        def unpack(a):
            return [(a >> i) & 1 for i in range(width)]

        zero = 0
    elif p == 3:
        def add(a, b):
            a1, a2 = a
            b1, b2 = b
            x0 = ~a1 & ~a2 & mask
            x1 = a1 & ~a2
            x2 = ~a1 & a2 & mask
            y0 = ~b1 & ~b2 & mask
            y1 = b1 & ~b2
            y2 = ~b1 & b2 & mask
            r1 = (x0 & y1) | (x1 & y0) | (x2 & y2)
            r2 = (x0 & y2) | (x2 & y0) | (x1 & y1)
            return (r1 & mask, r2 & mask)

        def neg(a):
            return (a[1] & mask, a[0] & mask)

        def mul(a, s):
            m = s % 3
            if m == 0:
                return (0, 0)
            if m == 1:
                return a
            return (a[1] & mask, a[0] & mask)

        def digit(a, i):
            if (a[0] >> i) & 1:
                return 1
            if (a[1] >> i) & 1:
                return 2
            return 0

        def pack(vals):
            lo = 0
            hi = 0
            for i, x in enumerate(vals):
                m = x % 3
                if m == 1:
                    lo |= (1 << i)
                elif m == 2:
                    hi |= (1 << i)
            return (lo, hi)

        def unpack(a):
            out = []
            a0, a1 = a
            for i in range(width):
                if (a0 >> i) & 1:
                    out.append(1)
                elif (a1 >> i) & 1:
                    out.append(2)
                else:
                    out.append(0)
            return out

        zero = (0, 0)
    else:
        raise RuntimeError('unsupported prime ' + str(p))
    return add, neg, mul, digit, pack, unpack, zero


def packed_rref(rows, p, width, ncols):
    # Incremental full RREF; pivot search restricted to the first ncols
    # coordinates (any payload beyond ncols is carried along).
    field = make_field(p, width)
    add, neg, mul, digit, pack, unpack, zero = field
    pivot_cols = []
    pivot_rows = []
    for r in range(len(rows)):
        cur = rows[r]
        for i in range(len(pivot_cols)):
            d = digit(cur, pivot_cols[i])
            if d:
                cur = add(cur, neg(mul(pivot_rows[i], d)))
        pc = -1
        for c in range(ncols):
            if digit(cur, c):
                pc = c
                break
        if pc < 0:
            continue
        d = digit(cur, pc)
        if d != 1:
            cur = mul(cur, pow(d, p - 2, p))
        for i in range(len(pivot_cols)):
            d2 = digit(pivot_rows[i], pc)
            if d2:
                pivot_rows[i] = add(pivot_rows[i], neg(mul(cur, d2)))
        pivot_cols.append(pc)
        pivot_rows.append(cur)
    return pivot_cols, pivot_rows, field


def packed_reduce(vec, pivot_cols, pivot_rows, field):
    add, neg, mul, digit, pack, unpack, zero = field
    cur = vec
    coeffs = []
    for i in range(len(pivot_cols)):
        d = digit(cur, pivot_cols[i])
        coeffs.append(d)
        if d:
            cur = add(cur, neg(mul(pivot_rows[i], d)))
    return cur, coeffs


def first_zero(cur, ncols, digit):
    for c in range(ncols):
        if digit(cur, c):
            return False
    return True


def packed_nullspace(pivot_cols, pivot_rows, p, n, field):
    add, neg, mul, digit, pack, unpack, zero = field
    pset = set(pivot_cols)
    free = [c for c in range(n) if c not in pset]
    basis = []
    for f in free:
        vals = [0] * n
        vals[f] = 1
        for i in range(len(pivot_cols)):
            d = digit(pivot_rows[i], f)
            if d:
                vals[pivot_cols[i]] = (-d) % p
        basis.append(pack(vals))
    return free, basis


def packed_dot(a, b, p, n, field):
    add, neg, mul, digit, pack, unpack, zero = field
    ua = unpack(a)
    ub = unpack(b)
    s = 0
    for i in range(n):
        s += ua[i] * ub[i]
    return s % p


# ------------------------------------------------- list / Fraction algebra

def gf_rref_list(rows, p):
    rows = [[x % p for x in r] for r in rows]
    nrows = len(rows)
    ncols = len(rows[0]) if nrows else 0
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(nrows):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[r])]
        pivots.append(c)
        r += 1
    return rows[:r], pivots


def gf_rank_list(rows, p):
    return len(gf_rref_list(rows, p)[1])


def q_rank(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    nrows = len(rows)
    ncols = len(rows[0]) if nrows else 0
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = -1
        for i in range(r, nrows):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = rows[r][c] ** -1
        rows[r] = [x * inv for x in rows[r]]
        for i in range(nrows):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


# ------------------------------------------------------------------ FMM

def fmm_tensor(a, b, c):
    # Modes: A = a x b (dim ab), B = b x c (dim bc), C = c x a (dim ca).
    # T[(i,j),(j,k),(k,i)] = 1; trilinear form is tr(X Y Z).
    dA, dB, dC = a * b, b * c, c * a
    n = dA * dB * dC
    t = [0] * n
    cnt = 0
    for i in range(a):
        for j in range(b):
            for k in range(c):
                x = i * b + j
                y = j * c + k
                z = k * a + i
                t[(x * dB + y) * dC + z] = 1
                cnt += 1
    check(cnt == a * b * c, 'fmm tensor ones count')
    return t, (dA, dB, dC)


def flatten(t, dims, mode):
    dA, dB, dC = dims
    if mode == 0:
        return [[t[(x * dB + y) * dC + z] for y in range(dB) for z in range(dC)]
                for x in range(dA)]
    if mode == 1:
        return [[t[(x * dB + y) * dC + z] for x in range(dA) for z in range(dC)]
                for y in range(dB)]
    return [[t[(x * dB + y) * dC + z] for x in range(dA) for y in range(dB)]
            for z in range(dC)]


def naive_terms(a, b, c):
    terms = []
    for i in range(a):
        for j in range(b):
            for k in range(c):
                u = [0] * (a * b)
                u[i * b + j] = 1
                v = [0] * (b * c)
                v[j * c + k] = 1
                w = [0] * (c * a)
                w[k * a + i] = 1
                terms.append((u, v, w))
    return terms


def strassen_terms():
    # Classic 7-product scheme for <2,2,2> over Z.
    # A-index x = 2i+j (X_ij), B-index y = 2j+k (Y_jk), C-index z = 2k+i (Z_ki).
    def vec(d):
        v = [0] * 4
        for i, val in d.items():
            v[i] = val
        return v

    return [
        (vec({0: 1, 3: 1}), vec({0: 1, 3: 1}), vec({0: 1, 3: 1})),
        (vec({2: 1, 3: 1}), vec({0: 1}), vec({1: 1, 3: -1})),
        (vec({0: 1}), vec({1: 1, 3: -1}), vec({2: 1, 3: 1})),
        (vec({3: 1}), vec({2: 1, 0: -1}), vec({0: 1, 1: 1})),
        (vec({0: 1, 1: 1}), vec({3: 1}), vec({0: -1, 2: 1})),
        (vec({2: 1, 0: -1}), vec({0: 1, 1: 1}), vec({3: 1})),
        (vec({1: 1, 3: -1}), vec({2: 1, 3: 1}), vec({0: 1})),
    ]


def check_strassen():
    t, dims = fmm_tensor(2, 2, 2)
    check(dims == (4, 4, 4), 'dims of <2,2,2>')
    terms = strassen_terms()
    check(len(terms) == 7, 'Strassen term count')
    s = [0] * 64
    for (u, v, w) in terms:
        for x in range(4):
            if not u[x]:
                continue
            for y in range(4):
                if not v[y]:
                    continue
                uv = u[x] * v[y]
                base = (x * 4 + y) * 4
                for z in range(4):
                    if w[z]:
                        s[base + z] += uv * w[z]
    for i in range(64):
        check(s[i] == t[i], 'Strassen tensor identity coordinate ' + str(i))
    ev = 0
    for xi in range(4):
        i, j = divmod(xi, 2)
        for yj in range(4):
            j2, k = divmod(yj, 2)
            for zk in range(4):
                k2, i2 = divmod(zk, 2)
                lhs = 0
                for (u, v, w) in terms:
                    lhs += u[xi] * v[yj] * w[zk]
                rhs = 1 if (j == j2 and k == k2 and i == i2) else 0
                check(lhs == rhs, 'Strassen trilinear basis evaluation')
                ev += 1
    return ev


# ------------------------------------- mod-p -> mod-p^2 Witt-carry tester

def lift_test(p, dims, terms, target, label):
    # terms: list of (a, b, c) coefficient vectors over F_p (any ints;
    # reduced mod p here). target: flat tensor over F_p, or None for the
    # zero target. The target lift is PRESCRIBED (canonical 0..p-1 entries).
    # Verdict LIFT: explicit mod-p^2 scheme constructed and verified
    # coordinatewise. Verdict OBSTRUCTED: explicit dual detector verified
    # (three incidence conditions per term, nonzero divided pairing).
    dA, dB, dC = dims
    n = dA * dB * dC
    l = len(terms)

    def idx(x, y, z):
        return (x * dB + y) * dC + z

    cterms = [([e % p for e in a], [e % p for e in b], [e % p for e in c])
              for (a, b, c) in terms]
    s = [0] * n
    for (a, b, c) in cterms:
        for x in range(dA):
            ax = a[x]
            if not ax:
                continue
            for y in range(dB):
                by = b[y]
                if not by:
                    continue
                axby = ax * by
                base = (x * dB + y) * dC
                for z in range(dC):
                    cz = c[z]
                    if cz:
                        s[base + z] += axby * cz
    t = [0] * n if target is None else [e % p for e in target]
    for i in range(n):
        check((s[i] - t[i]) % p == 0, label + ': cancellation mod p coordinate ' + str(i))
    kappa_exact = [(s[i] - t[i]) // p for i in range(n)]
    kappa = [e % p for e in kappa_exact]
    kzero = all(e == 0 for e in kappa)
    cols = []
    metas = []
    for ti in range(l):
        a, b, c = cterms[ti]
        for h in range(dA):
            vals = [0] * n
            for y in range(dB):
                by = b[y]
                if not by:
                    continue
                for z in range(dC):
                    cz = c[z]
                    if cz:
                        vals[idx(h, y, z)] = (by * cz) % p
            cols.append(vals)
            metas.append((ti, 0, h))
        for h in range(dB):
            vals = [0] * n
            for x in range(dA):
                ax = a[x]
                if not ax:
                    continue
                for z in range(dC):
                    cz = c[z]
                    if cz:
                        vals[idx(x, h, z)] = (ax * cz) % p
            cols.append(vals)
            metas.append((ti, 1, h))
        for h in range(dC):
            vals = [0] * n
            for x in range(dA):
                ax = a[x]
                if not ax:
                    continue
                for y in range(dB):
                    by = b[y]
                    if by:
                        vals[idx(x, y, h)] = (ax * by) % p
            cols.append(vals)
            metas.append((ti, 2, h))
    v = len(cols)
    res = {'label': label, 'p': p, 'N': n, 'V': v, 'L': l}
    field = make_field(p, n)
    add, neg, mul, digit, pack, unpack, zero = field
    if kzero:
        res['verdict'] = 'LIFT'
        res['kappa_zero'] = True
        res['rank'] = -1
        x = [0] * v
    else:
        rows = [pack(vals) for vals in cols]
        pivot_cols, pivot_rows, field = packed_rref(rows, p, n, n)
        add, neg, mul, digit, pack, unpack, zero = field
        res['rank'] = len(pivot_cols)
        kap = pack(kappa)
        cur, coeffs = packed_reduce(kap, pivot_cols, pivot_rows, field)
        if first_zero(cur, n, digit):
            # membership holds; recover x with sum x_j col_j = kappa (mod p)
            w = n + v
            field2 = make_field(p, w)
            add2, neg2, mul2, digit2, pack2, unpack2, zero2 = field2
            rows2 = []
            for j in range(v):
                payload = [0] * v
                payload[j] = 1
                rows2.append(pack2(cols[j] + payload))
            pc2, pr2, field2 = packed_rref(rows2, p, w, n)
            add2, neg2, mul2, digit2, pack2, unpack2, zero2 = field2
            kap2 = pack2(kappa + [0] * v)
            cur2, coeffs2 = packed_reduce(kap2, pc2, pr2, field2)
            check(first_zero(cur2, n, digit2), label + ': payload pass membership')
            x = [0] * v
            for i in range(len(pc2)):
                di = coeffs2[i]
                if not di:
                    continue
                pr = pr2[i]
                for j in range(v):
                    e = digit2(pr, n + j)
                    if e:
                        x[j] = (x[j] + di * e) % p
            res['verdict'] = 'LIFT'
            res['kappa_zero'] = False
        else:
            free, basis = packed_nullspace(pivot_cols, pivot_rows, p, n, field)
            det = None
            for f in range(len(free)):
                if packed_dot(basis[f], kap, p, n, field):
                    det = basis[f]
                    break
            check(det is not None, label + ': detector must exist off im D')
            pv = unpack(det)
            sing = 0
            for ti in range(l):
                a, b, c = cterms[ti]
                oka = True
                for x in range(dA):
                    acc = 0
                    for y in range(dB):
                        by = b[y]
                        if not by:
                            continue
                        for z in range(dC):
                            cz = c[z]
                            if cz:
                                acc += pv[idx(x, y, z)] * by * cz
                    if acc % p:
                        oka = False
                okb = True
                for y in range(dB):
                    acc = 0
                    for x in range(dA):
                        ax = a[x]
                        if not ax:
                            continue
                        for z in range(dC):
                            cz = c[z]
                            if cz:
                                acc += pv[idx(x, y, z)] * ax * cz
                    if acc % p:
                        okb = False
                okc = True
                for z in range(dC):
                    acc = 0
                    for x in range(dA):
                        ax = a[x]
                        if not ax:
                            continue
                        for y in range(dB):
                            by = b[y]
                            if by:
                                acc += pv[idx(x, y, z)] * ax * by
                    if acc % p:
                        okc = False
                check(oka and okb and okc, label + ': detector incidence term ' + str(ti))
                sing += 1
            val = 0
            for ti in range(l):
                a, b, c = cterms[ti]
                for x in range(dA):
                    ax = a[x]
                    if not ax:
                        continue
                    for y in range(dB):
                        by = b[y]
                        if not by:
                            continue
                        axby = ax * by
                        for z in range(dC):
                            cz = c[z]
                            if cz:
                                val += pv[idx(x, y, z)] * axby * cz
            check(val % p == 0, label + ': detector evaluations divisible by p')
            kdot = sum(pv[i] * kappa_exact[i] for i in range(n)) % p
            if target is None:
                pairing = (val // p) % p
                check(pairing == kdot, label + ': zero-target pairing cross-check')
                check(pairing != 0, label + ': divided pairing nonzero')
            else:
                pairing = kdot
                check(pairing != 0, label + ': detector kappa pairing nonzero')
            res['verdict'] = 'OBSTRUCTED'
            res['kappa_zero'] = False
            res['pairing'] = pairing
            res['detector_norm'] = sum(1 for e in pv if e)
            res['singular_terms'] = sing
            return res
    # LIFT branch: corrections are -x; verify the mod-p^2 identity exactly.
    alpha = [[0] * dA for _ in range(l)]
    beta = [[0] * dB for _ in range(l)]
    gamma = [[0] * dC for _ in range(l)]
    for j in range(v):
        xj = (-x[j]) % p
        if not xj:
            continue
        ti, mode, h = metas[j]
        if mode == 0:
            alpha[ti][h] = (alpha[ti][h] + xj) % p
        elif mode == 1:
            beta[ti][h] = (beta[ti][h] + xj) % p
        else:
            gamma[ti][h] = (gamma[ti][h] + xj) % p
    p2 = p * p
    s2 = [0] * n
    for ti in range(l):
        a, b, c = cterms[ti]
        la = [a[i] + p * alpha[ti][i] for i in range(dA)]
        lb = [b[i] + p * beta[ti][i] for i in range(dB)]
        lc = [c[i] + p * gamma[ti][i] for i in range(dC)]
        for i in range(dA):
            check((la[i] - a[i]) % p == 0, label + ': lift reduction A')
        for i in range(dB):
            check((lb[i] - b[i]) % p == 0, label + ': lift reduction B')
        for i in range(dC):
            check((lc[i] - c[i]) % p == 0, label + ': lift reduction C')
        for x in range(dA):
            ax = la[x]
            if not ax:
                continue
            for y in range(dB):
                by = lb[y]
                if not by:
                    continue
                axby = ax * by
                base = (x * dB + y) * dC
                for z in range(dC):
                    cz = lc[z]
                    if cz:
                        s2[base + z] += axby * cz
    for i in range(n):
        check((s2[i] - t[i]) % p2 == 0, label + ': mod p^2 identity coordinate ' + str(i))
    return res


# ------------------------------------------- zero-target witnesses

def projective_points(q):
    pts = []
    for x in product(range(q), repeat=3):
        if any(x) and x <= tuple((-i) % q for i in x):
            pts.append(tuple(x))
    return pts


def build_witness(q):
    pts = projective_points(q)
    r = len(pts)

    def dot(x, y):
        return sum(i * j for i, j in zip(x, y))

    if q == 2:
        rows = {}
        for i, x in enumerate(pts):
            rows[i] = [(j, 1) for j, y in enumerate(pts) if dot(x, y) % 2 == 0]
    else:
        rows = {0: [(1, 1), (4, 2), (10, 1)], 1: [(4, 2), (5, 2), (6, 2)],
                2: [(3, 2), (4, 1), (11, 2)], 5: [(1, 1), (6, 2), (12, 1)],
                6: [(1, 2), (5, 1), (11, 2)], 7: [(10, 1), (11, 1), (12, 1)],
                8: [(3, 2), (6, 1), (10, 2)], 12: [(3, 1), (5, 2), (12, 1)]}
    terms = []
    rows_info = []
    for i in sorted(rows.keys()):
        f = rows[i]
        fd = dict(f)
        u = [1 if j in fd else 0 for j in range(r)]
        w = [fd.get(j, 0) for j in range(r)]
        terms.append((list(pts[i]), list(w), list(u)))
        pairs = [(list(w), list(u))]
        for j, t in f:
            y = [t if h == j else 0 for h in range(r)]
            z = [(1 if h == j else 0) - u[h] for h in range(r)]
            terms.append((list(pts[i]), y, z))
            pairs.append((y, z))
        rows_info.append((i, w, pairs))
    return pts, terms, rows_info


def check_witness(q, pts, terms):
    r = len(pts)

    def dot(x, y):
        return sum(i * j for i, j in zip(x, y))

    for (x, y, z) in terms:
        for j in range(r):
            check(dot(x, pts[j]) * y[j] % q == 0, 'witness derivative y p=' + str(q))
            check(dot(x, pts[j]) * z[j] % q == 0, 'witness derivative z p=' + str(q))
        for i in range(3):
            check(sum(pts[j][i] * y[j] * z[j] for j in range(r)) % q == 0,
                  'witness derivative x p=' + str(q))
    v = 0
    for i in range(3):
        for j in range(r):
            for h in range(r):
                acc = 0
                for (x, y, z) in terms:
                    acc += x[i] * y[j] * z[h]
                check(acc % q == 0, 'witness tensor coordinate p=' + str(q))
                if j == h:
                    v += pts[j][i] * (acc // q)
    check(v % q != 0, 'witness divided pairing nonzero p=' + str(q))
    return v % q


# ------------------------------------- ternary plane-diagonal enumeration

def plane_diagonal(q):
    pts = projective_points(q)
    r = len(pts)

    def dot(x, y):
        return sum(i * j for i, j in zip(x, y))

    incidences = [(i, j) for i in range(r) for j in range(r)
                  if dot(pts[i], pts[j]) % q == 0]
    ne = len(incidences)
    rows = []
    for k in range(r):
        for h in range(3):
            for s in (0, 1):
                rows.append([pts[e[1 - s]][h] if e[s] == k else 0
                             for e in incidences])
    rref, pivots = gf_rref_list(rows, q)
    nullity = ne - len(pivots)
    pset = set(pivots)
    free = [c for c in range(ne) if c not in pset]
    prow = {}
    for i, pc in enumerate(pivots):
        prow[pc] = rref[i]
    best = None
    nassign = 0
    for assignment in product(range(q), repeat=nullity):
        nassign += 1
        z = [0] * ne
        for f, val in zip(free, assignment):
            z[f] = val
        for pc in pivots:
            row = prow[pc]
            acc = 0
            for f in free:
                if row[f]:
                    acc += row[f] * z[f]
            z[pc] = (-acc) % q
        pairing = 0
        for e in range(ne):
            if z[e]:
                i, j = incidences[e]
                pairing += z[e] * dot(pts[i], pts[j])
        if pairing % (q * q) == 0:
            continue
        occupied = set()
        for e in range(ne):
            if z[e]:
                occupied.add(incidences[e][0])
        k = 4 * len(occupied)
        if best is None or k < best:
            best = k
    return best, nullity, ne, nassign


# ------------------------------------------------------------- shape sieve

def shapes(q, l):
    out = []
    for a in range(4 if q == 2 else 3, l + 1):
        for b in range(a, l + 1):
            if q == 2 and b == 4:
                continue
            for c in range(b, l - a - b + 1):
                for r in range(a + b, min(l - c, a * b - c) + 1):
                    boxes = [(4, 6), (5, 5)] if q == 2 else [(3, 5), (4, 4)]
                    if r == a + b and any(a <= u and b <= v for u, v in boxes):
                        continue
                    if q == 3 and (a, b, r) == (3, 4, 8):
                        continue
                    out.append((a, b, c, r))
    return out


# ---------------------------------------------------------------- sections

def section_a():
    say('[A] exact GF(2)/GF(3)/Q toolkit cross-checks')
    nxt = lcg(0x5DEECE66D)
    for p in (2, 3):
        width = 37
        field = make_field(p, width)
        add, neg, mul, digit, pack, unpack, zero = field
        for _ in range(16):
            u = [nxt() % p for _ in range(width)]
            v = [nxt() % p for _ in range(width)]
            pu = pack(u)
            pv = pack(v)
            check(unpack(pu) == [x % p for x in u], 'pack roundtrip p=' + str(p))
            check(unpack(add(pu, pv)) == [(x + y) % p for x, y in zip(u, v)],
                  'packed add p=' + str(p))
            check(unpack(neg(pu)) == [(-x) % p for x in u], 'packed neg p=' + str(p))
            for s in range(p):
                check(unpack(mul(pu, s)) == [(s * x) % p for x in u],
                      'packed mul p=' + str(p))
            for i in range(width):
                check(digit(pu, i) == u[i] % p, 'packed digit p=' + str(p))
    for _ in range(20):
        nr = 1 + nxt() % 6
        nc = 1 + nxt() % 7
        m = [[(nxt() % 5) - 2 for _ in range(nc)] for _ in range(nr)]
        rq = q_rank(m)
        for p in (2, 3):
            rl = gf_rank_list(m, p)
            check(rl <= rq, 'mod-p rank <= Q rank p=' + str(p))
            field = make_field(p, nc)
            pack = field[4]
            rows = [pack([x % p for x in row]) for row in m]
            pc, pr, f2 = packed_rref(rows, p, nc, nc)
            check(len(pc) == rl, 'packed rank == list rank p=' + str(p))
    say('    packed GF(2)/GF(3) ops and ranks cross-validated against list and Fraction elimination')


def section_b():
    say('[B] FMM tensors: exact Strassen identity and flattening ranks')
    ev = check_strassen()
    say('    Strassen <2,2,2>: rank-7 tensor identity over Z OK; '
        + str(ev) + '/64 trilinear basis evaluations OK')
    for (a, b, c) in ((2, 2, 2), (2, 3, 3), (3, 3, 3), (3, 3, 4), (4, 4, 5)):
        t, dims = fmm_tensor(a, b, c)
        parts = []
        for mode in (0, 1, 2):
            m = flatten(t, dims, mode)
            expect = dims[mode]
            r2 = gf_rank_list(m, 2)
            r3 = gf_rank_list(m, 3)
            rq = q_rank(m)
            check(r2 == expect, 'GF(2) flattening rank <' + str((a, b, c)) + '> mode ' + str(mode))
            check(r3 == expect, 'GF(3) flattening rank <' + str((a, b, c)) + '> mode ' + str(mode))
            check(rq == expect, 'Q flattening rank <' + str((a, b, c)) + '> mode ' + str(mode))
            parts.append('m' + str(mode) + '=' + str(r2) + '/' + str(r3) + '/' + str(rq))
        say('    <' + str(a) + ',' + str(b) + ',' + str(c) + '> dims ' + str(dims)
            + ' flattening ranks GF2/GF3/Q: ' + ' '.join(parts) + ' (full rank OK)')


def section_c():
    say('[C] general mod-p to mod-p^2 Witt-carry lift/obstruction tester')
    t222, dims222 = fmm_tensor(2, 2, 2)
    r = lift_test(2, dims222, naive_terms(2, 2, 2), t222, 'naive222mod2')
    check(r['verdict'] == 'LIFT' and r['kappa_zero'], 'naive <2,2,2> mod 2 must lift')
    say('    naive <2,2,2> mod 2 -> mod 4: LIFT (kappa=0); mod-4 identity verified on '
        + str(r['N']) + ' coordinates')
    r = lift_test(3, dims222, naive_terms(2, 2, 2), t222, 'naive222mod3')
    check(r['verdict'] == 'LIFT' and r['kappa_zero'], 'naive <2,2,2> mod 3 must lift')
    say('    naive <2,2,2> mod 3 -> mod 9: LIFT (kappa=0); mod-9 identity verified on '
        + str(r['N']) + ' coordinates')
    st = strassen_terms()
    r2 = lift_test(2, dims222, st, t222, 'strassen222mod2')
    if r2['verdict'] == 'LIFT':
        say('    Strassen <2,2,2> mod 2 -> mod 4: LIFT; mod-4 identity verified on '
            + str(r2['N']) + ' coordinates')
    else:
        say('    Strassen <2,2,2> mod 2 -> mod 4: OBSTRUCTED; derivative rank '
            + str(r2['rank']) + '/' + str(r2['N']) + '; detector norm '
            + str(r2['detector_norm']) + '; pairing ' + str(r2['pairing'])
            + ' mod 2; singular terms ' + str(r2['singular_terms']) + '/7')
    r3 = lift_test(3, dims222, st, t222, 'strassen222mod3')
    if r3['verdict'] == 'LIFT':
        say('    Strassen <2,2,2> mod 3 -> mod 9: LIFT; mod-9 identity verified on '
            + str(r3['N']) + ' coordinates')
    else:
        say('    Strassen <2,2,2> mod 3 -> mod 9: OBSTRUCTED; derivative rank '
            + str(r3['rank']) + '/' + str(r3['N']) + '; detector norm '
            + str(r3['detector_norm']) + '; pairing ' + str(r3['pairing'])
            + ' mod 3; singular terms ' + str(r3['singular_terms']) + '/7')
    t233, dims233 = fmm_tensor(2, 3, 3)
    r = lift_test(2, dims233, naive_terms(2, 3, 3), t233, 'naive233mod2')
    check(r['verdict'] == 'LIFT' and r['kappa_zero'], 'naive <2,3,3> mod 2 must lift')
    say('    naive <2,3,3> mod 2 -> mod 4: LIFT (kappa=0); mod-4 identity verified on '
        + str(r['N']) + ' coordinates')
    return {'strassen_mod2': r2, 'strassen_mod3': r3}


def section_d():
    say('[D] zero-target witness certificates rebuilt from scratch and checked')
    out = {}
    for q in (2, 3):
        pts, terms, rows_info = build_witness(q)
        r = len(pts)
        check(r == (7 if q == 2 else 13), 'projective point count p=' + str(q))
        check(len(terms) == (28 if q == 2 else 32), 'witness term count p=' + str(q))
        for (i, w, pairs) in rows_info:
            check(len(pairs) == 4, 'four terms per witness row p=' + str(q))
            m = [[0] * r for _ in range(r)]
            for (y, z) in pairs:
                for a_ in range(r):
                    if not y[a_]:
                        continue
                    for b_ in range(r):
                        if z[b_]:
                            m[a_][b_] += y[a_] * z[b_]
            for a_ in range(r):
                for b_ in range(r):
                    check(m[a_][b_] == (w[a_] if a_ == b_ else 0),
                          'row integer diagonal sum p=' + str(q))
        v = check_witness(q, pts, terms)
        out[q] = (pts, terms, rows_info, v)
        say('    p=' + str(q) + ': ' + str(len(terms)) + '-term zero-target cancellation in 3x'
            + str(r) + 'x' + str(r) + '; all derivative contractions vanish mod ' + str(q)
            + '; displayed detector divided pairing ' + str(v) + ' mod ' + str(q))
    return out


def section_e(wit):
    say('[E] independent mod-p to mod-p^2 lift tests on the witness cancellations')
    res = {}
    for q in (2, 3):
        pts, terms, rows_info, v = wit[q]
        r = len(pts)
        rr = lift_test(q, (3, r, r), terms, None, 'witness_p' + str(q))
        check(rr['verdict'] == 'OBSTRUCTED', 'witness p=' + str(q) + ' must be obstructed')
        check(rr['pairing'] != 0, 'witness detector pairing nonzero p=' + str(q))
        check(rr['singular_terms'] == len(terms),
              'all witness terms singular wrt independent detector p=' + str(q))
        res[q] = rr
        say('    p=' + str(q) + ': independent lift test OBSTRUCTED; derivative rank '
            + str(rr['rank']) + ' of ' + str(rr['N']) + '; detector norm '
            + str(rr['detector_norm']) + '; pairing ' + str(rr['pairing']) + ' mod ' + str(q)
            + '; singular terms ' + str(rr['singular_terms']) + '/' + str(len(terms)))
    return res


def section_f():
    say('[F] ternary plane-diagonal incidence enumeration (restricted minimum)')
    best, nullity, ne, nassign = plane_diagonal(3)
    check(ne == 52, 'incidence count 52')
    check(nullity == 8, 'incidence constraint nullity 8')
    check(best == 32, 'plane-diagonal restricted minimum 32')
    say('    incidences=' + str(ne) + ' nullity=' + str(nullity) + ' assignments='
        + str(nassign) + ' minimum terms=' + str(best) + ' OK')


def section_g():
    say('[G] shape-sieve case-split exhaustion re-derivation')
    for l in range(1, 13):
        check(shapes(3, l) == [], 'ternary sieve empty at L=' + str(l))
    s13 = shapes(3, 13)
    check(s13 == [(4, 4, 4, 9)], 'ternary sieve L=13')
    # Use the rank-nine lemma verified by the separate ternary scripts.
    def remaining(length):
        return [(a,b,c,r) for a,b,c,r in shapes(3,length)
                if (a,b,r) != (4,4,9)]
    check(not remaining(13), 'after ternary rank nine at L=13')
    s14 = remaining(14)
    check(s14 == [(3,5,5,9), (4,4,4,10), (4,5,5,9)], 'after ternary rank nine at L=14')
    s15 = shapes(2, 15)
    check((4, 5, 5, 10) in s15, 'binary sieve L=15 leaves (4,5,5;10)')
    s16 = shapes(2, 16)
    check(s16 == [(4, 5, 5, 10), (4, 5, 5, 11), (4, 5, 6, 10), (5, 5, 5, 11)],
          'binary sieve L=16')
    say('    preliminary ternary sieve before rank nine: L<=12 clear; L=13 leaves ' + str(s13))
    say('    applying the separate ternary rank-nine lemma: L<=13 clear; L=14 leaves ' + str(s14))
    say('    preliminary binary sieve: L=15 leaves ' + str(s15) + '; L=16 leaves ' + str(s16))
    say('    (binary small-mode and pair-space exclusions are input assumptions for this diagnostic)')


def section_h(wit, eres, cres):
    say('[H] tests of first-step lifting shortcuts')
    for q in (2, 3):
        pts, terms, rows_info, v = wit[q]
        rr = eres[q]
        check(rr['singular_terms'] == len(terms) and rr['pairing'] != 0,
              'counterexample integrity p=' + str(q))
        say('    p=' + str(q) + ': all ' + str(len(terms))
            + ' terms are singular points of BOTH the displayed detector (pairing ' + str(v)
            + ') and the independently computed detector (pairing ' + str(rr['pairing'])
            + ') mod ' + str(q) + ', yet no mod-' + str(q * q)
            + ' lift of this zero-target cancellation exists: singular-points-only shortcut refuted')
    for key in ('strassen_mod2', 'strassen_mod3'):
        rr = cres[key]
        p = rr['p']
        if rr['verdict'] == 'OBSTRUCTED':
            say('    Strassen <2,2,2> mod ' + str(p) + ': explicit non-liftable mod-' + str(p)
                + ' scheme (detector pairing ' + str(rr['pairing']) + ' mod ' + str(p)
                + ', norm ' + str(rr['detector_norm']) + ', singular terms '
                + str(rr['singular_terms']) + '/7)')
        else:
            say('    Strassen <2,2,2> mod ' + str(p) + ': lifts to mod ' + str(p * p)
                + ' (explicit lift verified coordinatewise)')
    say('    note: zero-target bounds do not transfer to prescribed nonzero targets by subtraction;')
    say('    all lift tests above use the prescribed canonical target lift')


def main():
    say('== verify_ultra_witt_fmm.py (exact int/Fraction arithmetic; no floats; no bare asserts) ==')
    section_a()
    section_b()
    cres = section_c()
    wit = section_d()
    eres = section_e(wit)
    section_f()
    section_g()
    section_h(wit, eres, cres)
    from pathlib import Path
    from runpy import run_path
    def module(filename):
        return run_path(str(Path(__file__).with_name(filename)))
    say('Core checks=' + str(CHECKS[0]))
    module('prime_family.py')['prime_checks']()
    module('projective_chain.py')['projective_checks']()
    say('Fixed targets and neighbor census ' + str(module('fmm_family.py')['run']()))
    say('PASS')


if __name__ == '__main__':
    main()
