#!/usr/bin/env python3
"""Exact rational oracle for the D4 orbit-quotient and Schur-complement theorems.

Standard library only. All arithmetic is int / fractions.Fraction; there is no floating point
and there are no bare assert statements (failures raise, so `-O` changes nothing).

Usage:  python3 -I -B verify_d4_schureig.py [--json] [--seed N]
"""

import argparse
import hashlib
import json
import random
import sys
from fractions import Fraction as Q

N = 8
CELLS = [(i, j) for i in range(N) for j in range(N)]
INDEX = {p: k for k, p in enumerate(CELLS)}
IRREPS = ("A1", "A2", "B1", "B2", "E")
DEGREE = {"A1": 1, "A2": 1, "B1": 1, "B2": 1, "E": 2}


class VerificationError(Exception):
    """An exact identity failed."""


class Ledger:
    """Counts named checks and stops at the first failure."""

    def __init__(self):
        self.count = 0
        self.sections = {}

    def check(self, section, name, ok):
        if ok is not True:
            raise VerificationError(f"{section}: {name}")
        self.count += 1
        self.sections[section] = self.sections.get(section, 0) + 1


# ---------------------------------------------------------------- linear algebra over Q

def matmul(a, b):
    """Product of dense matrices, skipping zeros."""
    width = len(b[0]) if b else 0
    out = []
    for row in a:
        acc = [0] * width
        for x, brow in zip(row, b):
            if x:
                for j, y in enumerate(brow):
                    if y:
                        acc[j] += x * y
        out.append(acc)
    return out


def transpose(a):
    return [list(c) for c in zip(*a)]


def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def madd(a, b, s=1):
    return [[x + s * y for x, y in zip(r, t)] for r, t in zip(a, b)]


def scale(c, a):
    return [[c * x for x in r] for r in a]


def is_zero(a):
    return all(not x for r in a for x in r)


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def eliminate(a, rhs=None):
    """Gauss-Jordan over Q. Returns (rank, det or None, reduced rhs)."""
    a = [[Q(x) for x in r] for r in a]
    b = [[Q(x) for x in r] for r in rhs] if rhs is not None else [[] for _ in a]
    rows, cols = len(a), len(a[0]) if a else 0
    det, rank = Q(1), 0
    for c in range(cols):
        piv = next((r for r in range(rank, rows) if a[r][c]), None)
        if piv is None:
            det = Q(0)
            continue
        if piv != rank:
            a[piv], a[rank] = a[rank], a[piv]
            b[piv], b[rank] = b[rank], b[piv]
            det = -det
        p = a[rank][c]
        det *= p
        inv = 1 / p
        a[rank] = [x * inv if x else x for x in a[rank]]
        b[rank] = [x * inv if x else x for x in b[rank]]
        for r in range(rows):
            f = a[r][c]
            if r != rank and f:
                a[r] = [x - f * y if y else x for x, y in zip(a[r], a[rank])]
                b[r] = [x - f * y if y else x for x, y in zip(b[r], b[rank])]
        rank += 1
        if rank == rows:
            break
    return rank, (det if rows == cols and rank == rows else Q(0)), b


def det(a):
    """Fraction-free Bareiss determinant after clearing denominators row by row."""
    n, m, den = len(a), [], 1
    for r in a:
        d = 1
        for x in r:
            q = Q(x).denominator
            d = d // _gcd(d, q) * q
        den *= d
        m.append([int(Q(x) * d) for x in r])
    sign, prev = 1, 1
    for k in range(n - 1):
        if not m[k][k]:
            s = next((i for i in range(k + 1, n) if m[i][k]), None)
            if s is None:
                return Q(0)
            m[k], m[s], sign = m[s], m[k], -sign
        for i in range(k + 1, n):
            f, p = m[i][k], m[k][k]
            m[i] = [0] * (k + 1) + [(m[i][j] * p - f * m[k][j]) // prev for j in range(k + 1, n)]
        prev = m[k][k]
    return Q(sign * (m[-1][-1] if n else 1), den)


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def inverse(a):
    rank, _, b = eliminate(a, identity(len(a)))
    if rank != len(a):
        raise VerificationError("singular matrix")
    return b


def is_spd(a):
    """Exact positive definiteness of a symmetric matrix by its LDL^T pivots."""
    if a != transpose(a):
        return False
    a = [[Q(x) for x in r] for r in a]
    n = len(a)
    for k in range(n):
        if a[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            if f:
                a[i] = [x - f * y if y else x for x, y in zip(a[i], a[k])]
    return True


def charpoly_mod(a, p):
    """Characteristic polynomial mod p (Hessenberg), low degree first."""
    n = len(a)
    h = [[Q(x).numerator * pow(Q(x).denominator, -1, p) % p for x in r] for r in a]
    for k in range(1, n - 1):
        piv = next((r for r in range(k, n) if h[r][k - 1]), None)
        if piv is None:
            continue
        if piv != k:
            h[piv], h[k] = h[k], h[piv]
            for r in h:
                r[piv], r[k] = r[k], r[piv]
        inv = pow(h[k][k - 1], -1, p)
        for r in range(k + 1, n):
            f = h[r][k - 1] * inv % p
            if f:
                h[r] = [(x - f * y) % p for x, y in zip(h[r], h[k])]
                for s in h:
                    s[k] = (s[k] + f * s[r]) % p
    polys = [[1]]
    for k in range(1, n + 1):
        prev = polys[-1]
        cur = [0] + prev
        for i, x in enumerate(prev):
            cur[i] = (cur[i] - h[k - 1][k - 1] * x) % p
        t = 1
        for i in range(1, k):
            t = t * h[k - i][k - i - 1] % p
            f = t * h[k - i - 1][k - 1] % p
            for j, x in enumerate(polys[k - i - 1]):
                cur[j] = (cur[j] - f * x) % p
        polys.append(cur)
    return polys[-1]


def polymul_mod(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return out


# ---------------------------------------------------------------- the group and its action

# ('r', k) and ('s', k) match Mathlib's `r k` and `sr k`; k is taken mod 4.
GROUP = [("r", k) for k in range(4)] + [("s", k) for k in range(4)]


def gmul(g, h):
    (a, i), (b, j) = g, h
    if a == "r":
        return ("r", (i + j) % 4) if b == "r" else ("s", (j - i) % 4)
    return ("s", (i + j) % 4) if b == "r" else ("r", (j - i) % 4)


def ginv(g):
    return ("r", -g[1] % 4) if g[0] == "r" else g


def act(g, p):
    i, j = p
    for _ in range(g[1]):
        i, j = j, N - 1 - i
    return (i, N - 1 - j) if g[0] == "s" else (i, j)


def character(chi, g):
    kind, k = g
    if chi == "E":
        return (2, 0, -2, 0)[k] if kind == "r" else 0
    a = {"A1": 1, "A2": 1, "B1": -1, "B2": -1}[chi]
    b = {"A1": 1, "A2": -1, "B1": 1, "B2": -1}[chi]
    return a ** k * (b if kind == "s" else 1)


def irrep(chi, g):
    if chi != "E":
        return [[character(chi, g)]]
    m = identity(2) if g[0] == "r" else [[1, 0], [0, -1]]
    for _ in range(g[1]):
        m = matmul(m, [[0, -1], [1, 0]])
    return m


PERM = {g: [INDEX[act(g, p)] for p in CELLS] for g in GROUP}
PERM_INV = {g: PERM[ginv(g)] for g in GROUP}


def rho(g, cells=None):
    cells = CELLS if cells is None else cells
    pos = {p: k for k, p in enumerate(cells)}
    out = [[0] * len(cells) for _ in cells]
    for p in cells:
        out[pos[act(g, p)]][pos[p]] = 1
    return out


def projector(chi, cells=None):
    """P_chi = deg/8 * sum chi(g) rho(g)."""
    cells = CELLS if cells is None else cells
    pos = {p: k for k, p in enumerate(cells)}
    out = [[Q(0)] * len(cells) for _ in cells]
    for g in GROUP:
        c = Q(DEGREE[chi] * character(chi, g), 8)
        if c:
            for p in cells:
                out[pos[act(g, p)]][pos[p]] += c
    return out


def orbits(cells):
    seen, out = set(), []
    for p in cells:
        if p not in seen:
            orb = sorted({act(g, p) for g in GROUP})
            seen.update(orb)
            out.append(orb)
    return sorted(out, key=lambda o: (len(o), o))


def adapted_basis(cells):
    """Rational symmetry-adapted basis: for each label a list of columns ordered (copy, coord).

    Column (k, a) is e_{a0} v_k with e_ab = deg/8 sum irrep(g^-1)[b][a] rho(g), and v_k running
    through a basis of range(e_00) with disjoint supports, so the Gram matrix is diagonal.
    """
    pos = {p: k for k, p in enumerate(cells)}
    basis = {}
    for chi in IRREPS:
        d = DEGREE[chi]
        mats = {g: irrep(chi, ginv(g)) for g in GROUP}

        def unit(a, b, vec):
            out = [Q(0)] * len(cells)
            for g in GROUP:
                c = Q(d * mats[g][b][a], 8)
                if c:
                    for p in cells:
                        x = vec[pos[p]]
                        if x:
                            out[pos[act(g, p)]] += c * x
            return out

        copies = []
        for orb in orbits(cells):
            found = []
            for p in orb:
                v = unit(0, 0, [1 if q == p else 0 for q in cells])
                for w in found:
                    num = sum(x * y for x, y in zip(v, w))
                    if num:
                        f = num / sum(x * x for x in w)
                        v = [x - f * y for x, y in zip(v, w)]
                if any(v):
                    found.append(v)
            copies.extend(found)
        basis[chi] = [[unit(a, 0, v) for a in range(d)] for v in copies]
    return basis


def reduce_block(basis_l, m, basis_r):
    """Reduced block L_i T J_i for one label, using coordinate 0 of each copy."""
    left = [c[0] for c in basis_l]
    right = transpose([c[0] for c in basis_r]) if basis_r else [[] for _ in m]
    if not left or not basis_r:
        return []
    prod = matmul(left, matmul(m, right))
    return [[x / sum(y * y for y in v) for x in r] for r, v in zip(prod, left)]


# ---------------------------------------------------------------- random equivariant data

def equivariant_spd(rng, cells):
    """Reynolds average of a random rational symmetric matrix, made strictly dominant."""
    n = len(cells)
    pos = {p: k for k, p in enumerate(cells)}
    raw = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            raw[i][j] = raw[j][i] = Q(rng.randint(-9, 9), rng.choice((1, 2, 3)))
    perm = {g: [pos[act(g, p)] for p in cells] for g in GROUP}
    avg = [[sum(raw[perm[g][i]][perm[g][j]] for g in GROUP) / 8 for j in range(n)]
           for i in range(n)]
    for i in range(n):
        avg[i][i] += 1 + sum(abs(x) for x in avg[i])
    return avg


def commutes(m, cells):
    pos = {p: k for k, p in enumerate(cells)}
    for g in GROUP:
        perm = [pos[act(g, p)] for p in cells]
        for i, r in enumerate(m):
            t = m[perm[i]]
            if any(t[perm[j]] != x for j, x in enumerate(r)):
                return False
    return True


# ---------------------------------------------------------------- the verification sections

def verify_action(led):
    sec = "action"
    for g in GROUP:
        for h in GROUP:
            led.check(sec, "action law",
                      all(act(gmul(g, h), p) == act(g, act(h, p)) for p in CELLS))
    fix = [sum(act(g, p) == p for p in CELLS) for g in GROUP]
    led.check(sec, "fixed-point counts", fix == [64, 0, 0, 0, 0, 8, 0, 8])
    led.check(sec, "Burnside", Q(sum(fix), 8) == 10)
    orbs = orbits(CELLS)
    led.check(sec, "ten orbits", len(orbs) == 10)
    led.check(sec, "orbit sizes", [len(o) for o in orbs] == [4] * 4 + [8] * 6)
    led.check(sec, "size-4 orbits are the diagonal cells",
              all((len(o) == 4) == any(i in (j, 7 - j) for i, j in o) for o in orbs))
    led.check(sec, "partition", sorted(p for o in orbs for p in o) == CELLS)
    return {"fixed_points": fix, "orbit_sizes": [len(o) for o in orbs]}


def verify_characters(led):
    sec = "characters"
    for chi in IRREPS:
        for g in GROUP:
            led.check(sec, "trace", trace(irrep(chi, g)) == character(chi, g))
            for h in GROUP:
                led.check(sec, "homomorphism", matmul(irrep(chi, g), irrep(chi, h))
                          == irrep(chi, gmul(g, h)))
        for psi in IRREPS:
            s = sum(character(chi, g) * character(psi, g) for g in GROUP)
            led.check(sec, "row orthogonality", s == (8 if chi == psi else 0))
    for g in GROUP:
        cls = {gmul(gmul(k, g), ginv(k)) for k in GROUP}
        for h in GROUP:
            s = sum(character(c, g) * character(c, h) for c in IRREPS)
            led.check(sec, "column orthogonality", s == (8 // len(cls) if h in cls else 0))
    led.check(sec, "sum of squares", sum(d * d for d in DEGREE.values()) == 8)
    fix = {g: sum(act(g, p) == p for p in CELLS) for g in GROUP}
    mult = {c: Q(sum(character(c, g) * fix[g] for g in GROUP), 8) for c in IRREPS}
    led.check(sec, "multiplicities", [mult[c] for c in IRREPS] == [10, 6, 6, 10, 16])
    return {"multiplicities": {c: int(mult[c]) for c in IRREPS}}


def verify_projectors(led):
    sec = "projectors"
    proj = {c: projector(c) for c in IRREPS}
    total = proj["A1"]
    for c in IRREPS[1:]:
        total = madd(total, proj[c])
    led.check(sec, "sum is identity", total == identity(64))
    for a in IRREPS:
        led.check(sec, "symmetric", proj[a] == transpose(proj[a]))
        led.check(sec, "central", commutes(proj[a], CELLS))
        for b in IRREPS:
            prod = matmul(proj[a], proj[b])
            led.check(sec, f"P_{a} P_{b}", prod == proj[a] if a == b else is_zero(prod))
    ranks = [eliminate(proj[c])[0] for c in IRREPS]
    led.check(sec, "ranks", ranks == [10, 6, 6, 10, 32])
    led.check(sec, "ranks are traces", ranks == [trace(proj[c]) for c in IRREPS])
    return {"ranks": ranks}


def verify_compression(led, m):
    sec = "compression"
    orbs = orbits(CELLS)
    qmat = [[1 if p in o else 0 for o in orbs] for p in CELLS]
    size = [len(o) for o in orbs]
    gram = matmul(transpose(qmat), qmat)
    led.check(sec, "gram", gram == [[size[i] if i == j else 0 for j in range(10)]
                                    for i in range(10)])
    avg = [[Q(x, s) for x in r] for r, s in zip(transpose(qmat), size)]
    led.check(sec, "Reynolds projector", matmul(qmat, avg) == projector("A1"))
    small = matmul(avg, matmul(m, qmat))
    led.check(sec, "M Q = Q M_hat", matmul(m, qmat) == matmul(qmat, small))
    sq = matmul(m, m)
    led.check(sec, "multiplicative", matmul(avg, matmul(sq, qmat)) == matmul(small, small))
    pairs = {min((PERM[g][i], PERM[g][j]) for g in GROUP) for i in range(64) for j in range(64)}
    led.check(sec, "equivariant matrices have dimension 528 = 10^2+6^2+6^2+10^2+16^2",
              len(pairs) == 528 == 10 ** 2 + 6 ** 2 + 6 ** 2 + 10 ** 2 + 16 ** 2)
    a2 = projector("A2")
    led.check(sec, "compression alone does not determine M",
              not is_zero(a2) and is_zero(matmul(avg, matmul(a2, qmat))))
    led.check(sec, "ratios", (Q(64, 10), Q(64 ** 2, 10 ** 2)) == (Q("6.4"), Q("40.96")))


def verify_blocks(led, m):
    sec = "block_diagonalization"
    basis = adapted_basis(CELLS)
    led.check(sec, "multiplicities",
              [len(basis[c]) for c in IRREPS] == [10, 6, 6, 10, 16])
    cols = [(c, k, a, v) for c in IRREPS for k, copy in enumerate(basis[c])
            for a, v in enumerate(copy)]
    u = transpose([v for *_, v in cols])
    ut = transpose(u)
    gram = matmul(ut, u)
    norm = [gram[i][i] for i in range(64)]
    led.check(sec, "orthogonal columns", all(
        (x > 0) if i == j else x == 0 for i, r in enumerate(gram) for j, x in enumerate(r)))
    for g in GROUP:
        t = matmul(ut, [u[PERM_INV[g][i]] for i in range(64)])
        ok = all(t[i][j] / norm[i] == (irrep(c, g)[a][b] if (c, k) == (c2, k2) else 0)
                 for i, (c, k, a, _) in enumerate(cols)
                 for j, (c2, k2, b, _) in enumerate(cols))
        led.check(sec, "representation splits", ok)
    blocks = {c: reduce_block(basis[c], m, basis[c]) for c in IRREPS}
    t = matmul(ut, matmul(m, u))
    ok = all(t[i][j] / norm[i] == (blocks[c][k][k2] if (c, a) == (c2, b) else 0)
             for i, (c, k, a, _) in enumerate(cols) for j, (c2, k2, b, _) in enumerate(cols))
    led.check(sec, "block-diagonal with two identical E copies", ok)
    led.check(sec, "nontrivial blocks", all(
        any(blocks[c][i][j] for i in range(len(blocks[c])) for j in range(i)) for c in IRREPS))
    dets = {c: det(blocks[c]) for c in IRREPS}
    prod = Q(1)
    for c in IRREPS:
        prod *= dets[c] ** DEGREE[c]
    led.check(sec, "determinant", det(m) == prod and prod > 0)
    for p in (2 ** 31 - 1, 2 ** 61 - 1):
        poly = [1]
        for c in IRREPS:
            f = charpoly_mod(blocks[c], p)
            for _ in range(DEGREE[c]):
                poly = polymul_mod(poly, f, p)
        led.check(sec, "charpoly modulo a prime", charpoly_mod(m, p) == poly)
    cost = sum(len(blocks[c]) ** 3 * DEGREE[c] for c in IRREPS)
    led.check(sec, "cubic cost model", cost == 10624 and Q(64 ** 3, cost) > 24)
    return {"max_block": max(len(b) for b in blocks.values()),
            "cubic_cost_ratio_E_twice": str(Q(64 ** 3, cost)),
            "cubic_cost_ratio_E_once": str(Q(64 ** 3, cost - 16 ** 3))}


def verify_schur(led, m):
    sec = "schur_complement"
    diag = [p for p in CELLS if p[0] in (p[1], 7 - p[1])]
    off = [p for p in CELLS if p not in set(diag)]
    ia, idd = [INDEX[p] for p in diag], [INDEX[p] for p in off]
    a, b, d = sub(m, ia, ia), sub(m, ia, idd), sub(m, idd, idd)
    ainv = inverse(a)
    led.check(sec, "inverse", matmul(a, ainv) == identity(16))
    led.check(sec, "inverse equivariant", commutes(ainv, diag))
    s = madd(d, matmul(transpose(b), matmul(ainv, b)), -1)
    led.check(sec, "Schur complement equivariant", commutes(s, off))
    led.check(sec, "pivot SPD", is_spd(a))
    led.check(sec, "Schur complement SPD", is_spd(s))
    ba, bs = adapted_basis(diag), adapted_basis(off)
    sizes_a, sizes_s = [len(ba[c]) for c in IRREPS], [len(bs[c]) for c in IRREPS]
    led.check(sec, "split multiplicities",
              (sizes_a, sizes_s) == ([4, 0, 0, 4, 4], [6, 6, 6, 6, 12]))
    da, ds = Q(1), Q(1)
    for c in IRREPS:
        ac = reduce_block(ba[c], a, ba[c])
        sc = reduce_block(bs[c], s, bs[c])
        dc = reduce_block(bs[c], d, bs[c])
        if ac:
            bc = reduce_block(ba[c], b, bs[c])
            cc = reduce_block(bs[c], transpose(b), ba[c])
            dc = madd(dc, matmul(cc, matmul(inverse(ac), bc)), -1)
            da *= det(ac) ** DEGREE[c]
        led.check(sec, f"block Schur complement {c}", sc == dc)
        ds *= det(sc) ** DEGREE[c]
    led.check(sec, "det A factorization", det(a) == da)
    led.check(sec, "det S factorization", det(s) == ds)
    led.check(sec, "det M = det A det S", det(m) == da * ds)
    return {"pivot_multiplicities": sizes_a, "schur_multiplicities": sizes_s}


def verify_woodbury(led, rng):
    sec = "woodbury"
    diag = [p for p in CELLS if p[0] in (p[1], 7 - p[1])]
    ring = [p for p in diag if min(p[0], 7 - p[0]) == 0]
    a, c = equivariant_spd(rng, diag), equivariant_spd(rng, ring)
    raw = [[Q(rng.randint(-5, 5), 2) for _ in ring] for _ in diag]
    pd, pr = {p: k for k, p in enumerate(diag)}, {p: k for k, p in enumerate(ring)}
    u = [[sum(raw[pd[act(g, p)]][pr[act(g, q)]] for g in GROUP) / 8 for q in ring] for p in diag]
    led.check(sec, "nontrivial update", not is_zero(u))
    ainv, ut = inverse(a), transpose(u)
    full = madd(a, matmul(u, matmul(c, ut)))
    core = madd(inverse(c), matmul(ut, matmul(ainv, u)))
    corr = matmul(ainv, matmul(u, matmul(inverse(core), matmul(ut, ainv))))
    inv = inverse(full)
    led.check(sec, "identity", inv == madd(ainv, corr, -1))
    led.check(sec, "inverse equivariant", commutes(inv, diag))
    led.check(sec, "determinant", det(full) == det(a) * det(c) * det(core))


def simplex_max(a, b, c):
    """Exact primal simplex (Bland) for max c.x, a x <= b, x >= 0, b >= 0.

    Returns the optimal value, a primal vertex and the dual vector."""
    rows, n = len(a), len(c)
    tab = [[Q(x) for x in a[i]] + [Q(int(i == j)) for j in range(rows)] + [Q(b[i])]
           for i in range(rows)]
    obj = [-Q(x) for x in c] + [Q(0)] * (rows + 1)
    base = list(range(n, n + rows))
    while True:
        col = next((j for j in range(n + rows) if obj[j] < 0), None)
        if col is None:
            break
        cand = [(tab[i][-1] / tab[i][col], base[i], i) for i in range(rows) if tab[i][col] > 0]
        if not cand:
            raise VerificationError("unbounded program")
        row = min(cand)[2]
        p = tab[row][col]
        tab[row] = [x / p for x in tab[row]]
        for i in range(rows):
            f = tab[i][col]
            if i != row and f:
                tab[i] = [x - f * y if y else x for x, y in zip(tab[i], tab[row])]
        f = obj[col]
        obj = [x - f * y if y else x for x, y in zip(obj, tab[row])]
        base[row] = col
    x = [Q(0)] * n
    for i, j in enumerate(base):
        if j < n:
            x[j] = tab[i][-1]
    return obj[-1], x, obj[n:n + rows]


def random_symmetric_program(rng, weight):
    """Three random rows closed under the group, plus a total budget (unique optimum expected)."""
    rows, rhs = [], []
    for _ in range(3):
        seed_row = [Q(rng.randint(0, 6)) for _ in CELLS]
        bound = Q(rng.randint(40, 90))
        for g in GROUP:
            rows.append([seed_row[PERM[g][k]] for k in range(64)])
            rhs.append(bound)
    return rows + [[Q(1)] * 64], rhs + [Q(50)], weight


def orbit_budget_program(rng, weight):
    """One cap per orbit and a total budget: the optimal face contains non-invariant vertices."""
    rows = [[Q(int(p in o)) for p in CELLS] for o in orbits(CELLS)]
    rhs = [Q(rng.randint(3, 20), 2) for _ in rows]
    return rows + [[Q(1)] * 64], rhs + [sum(rhs) / 2], weight


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def average(v):
    return [sum(v[PERM_INV[g][k]] for g in GROUP) / 8 for k in range(64)]


def verify_program(led, rng, name, rows, rhs, weight):
    """max c.x, A x <= b, x >= 0 with D4-stable constraints; solved in 64 and in 10 variables."""
    sec = "quotient_lp"
    orbs = orbits(CELLS)
    label = {p: k for k, o in enumerate(orbs) for p in o}
    c = [weight[label[p]] for p in CELLS]
    row_set = {(tuple(r), t) for r, t in zip(rows, rhs)}
    led.check(sec, "constraint set stable under the group", all(
        (tuple(r[PERM[g][k]] for k in range(64)), t) in row_set
        for g in GROUP for r, t in zip(rows, rhs)))

    def feasible(x):
        return all(t >= 0 for t in x) and all(dot(r, x) <= t for r, t in zip(rows, rhs))

    val, x, dual = simplex_max(rows, rhs, c)
    led.check(sec, "vertex feasible with stated value", feasible(x) and dot(c, x) == val)
    led.check(sec, "dual certificate", all(y >= 0 for y in dual) and dot(dual, rhs) == val and all(
        sum(y * r[k] for y, r in zip(dual, rows)) >= c[k] for k in range(64)))
    points = [x]
    while len(points) < 26:
        y = [Q(rng.randint(0, 9), 9) for _ in CELLS]
        shrink = min([Q(1)] + [t / dot(r, y) for r, t in zip(rows, rhs) if dot(r, y) > t])
        points.append([shrink * t for t in y])
    for y in points:
        z = average(y)
        led.check(sec, "average feasible, invariant, same value", feasible(y) and feasible(z)
                  and dot(c, z) == dot(c, y)
                  and all(z[PERM[g][k]] == z[k] for g in GROUP for k in range(64)))
    led.check(sec, "random feasible points are not invariant",
              all(average(y) != y for y in points[1:]))
    small = sorted({(tuple(sum(r[INDEX[p]] for p in o) for o in orbs), t)
                    for r, t in zip(rows, rhs)})
    qc = [sum(c[INDEX[p]] for p in o) for o in orbs]
    qval, qx, _ = simplex_max([r for r, _ in small], [t for _, t in small], qc)
    led.check(sec, "64-variable and 10-variable optima agree", qval == val and val > 0)
    lifted = [qx[label[p]] for p in CELLS]
    led.check(sec, "lift of quotient optimum is optimal",
              feasible(lifted) and dot(c, lifted) == val)
    return {"name": name, "optimum": str(val), "variables": [64, len(orbs)],
            "rows": [len(rows), len(small)], "computed_vertex_invariant": average(x) == x}


def verify_lp(led, rng):
    out = []
    for name, make in (("random_symmetric", random_symmetric_program),
                       ("orbit_budget", orbit_budget_program)):
        weight = [Q(rng.randint(1, 9)) for _ in range(10)]
        out.append(verify_program(led, rng, name, *make(rng, weight)))
    led.check("quotient_lp", "averaging moves a non-invariant optimal vertex",
              out[1]["computed_vertex_invariant"] is False)
    return out


def verify_negative_controls(led, m):
    """Corrupted inputs must be rejected by the same predicates."""
    sec = "negative_controls"
    bad = [r[:] for r in m]
    bad[0][1] += 1
    bad[1][0] += 1
    led.check(sec, "non-equivariant matrix detected", not commutes(bad, CELLS))
    basis = adapted_basis(CELLS)
    t = matmul([basis["A1"][0][0]], matmul(bad, transpose([v for c in IRREPS[1:]
               for cp in basis[c] for v in cp])))
    led.check(sec, "non-equivariant matrix couples labels", not is_zero(t))
    led.check(sec, "wrong character breaks idempotence", _bad_projector_rejected())
    led.check(sec, "indefinite matrix rejected", not is_spd([[1, 2], [2, 1]]))
    led.check(sec, "determinant sensitive", det(bad) != det(m))


def _bad_projector_rejected():
    p = madd(projector("A1"), scale(Q(1, 8), rho(("r", 1))))
    return matmul(p, p) != p


def run(seed):
    led, rng = Ledger(), random.Random(seed)
    out = {"schema": "d4-orbit-quotient-schur/1", "seed": seed}
    m = equivariant_spd(rng, CELLS)
    led.check("matrix", "equivariant", commutes(m, CELLS))
    led.check("matrix", "symmetric positive definite", is_spd(m))
    led.check("matrix", "has non-integral entries", any(x.denominator > 1 for r in m for x in r))
    out["action"] = verify_action(led)
    out["characters"] = verify_characters(led)
    out["projectors"] = verify_projectors(led)
    verify_compression(led, m)
    out["blocks"] = verify_blocks(led, m)
    out["schur"] = verify_schur(led, m)
    verify_woodbury(led, rng)
    out["lp"] = verify_lp(led, rng)
    verify_negative_controls(led, m)
    digest = hashlib.sha256(repr([[str(x) for x in r] for r in m]).encode()).hexdigest()
    out["matrix_sha256"] = digest
    out["checks_by_section"] = led.sections
    out["checks"] = led.count
    out["status"] = "PASS"
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=20261224)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    try:
        out = run(args.seed)
    except VerificationError as err:
        print(f"FAIL {err}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(out, indent=1, sort_keys=True))
    else:
        for name, k in out["checks_by_section"].items():
            print(f"ok {name}: {k}")
        print(f"PASS {out['checks']} exact checks (seed {args.seed})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
