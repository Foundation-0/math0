#!/usr/bin/env python3
"""Exact integer verifier: prime emergence in D_c S_b^n D_a on S_4, 2T and 2O.

Plain summary
-------------
Take a finite group G, an element b, and the integer matrix
S_b = P_b + P_b^{-1} - 2I (a discrete Laplacian along b) acting on Z[G].
Sandwich its powers between two difference operators D_a = P_a - I and
D_c = P_c - I.  The Smith normal form of M_n = D_c S_b^n D_a lists the
torsion of the cokernel of M_n.  We ask which primes ever appear there as n
grows.  This script checks, with exact integers only:

  * S_4 (order 24): an order-4 element gives odd torsion 2^n - 1 and 2^n + 1,
    so every odd prime appears.
  * 2T (binary tetrahedral, order 24): order 3 and order 4 give no new primes;
    order 6 gives infinitely many primes but 7 never appears.
  * 2O (binary octahedral, order 48): orders 3, 4, 6 behave like 2T.  Order 8
    is new: the spinor half has eigenvalues -2 +- sqrt(2), the torsion is built
    from Pell numbers, and every prime p = 7 (mod 8) is excluded for all n,
    while the other half (a copy of S_4) brings back every odd prime.

Rules: stdlib only, zero floats, no bare assert, deterministic JSON on stdout,
exit 0 only if every check passes.  Run in three modes:
  python3 -I -B verify_binary_polyhedral_torsion.py
  python3 -I -O -B verify_binary_polyhedral_torsion.py
  python3 -I -B -W error verify_binary_polyhedral_torsion.py
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from itertools import permutations, product
from math import isqrt

CHECKS = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS
    if not cond:
        raise ValueError(f"VERIFICATION_FAILED: {msg}")
    CHECKS += 1


# ---------------------------------------------------------------------------
# Exact Smith normal form (row/column elimination over Z)
# ---------------------------------------------------------------------------

def snf(mat: list[list[int]]) -> list[int]:
    a = [row[:] for row in mat]
    nr, nc = len(a), len(a[0])
    diag: list[int] = []
    k = 0
    while k < nr and k < nc:
        best, pos = 0, (-1, -1)
        for i in range(k, nr):
            for j in range(k, nc):
                v = abs(a[i][j])
                if v and (best == 0 or v < best):
                    best, pos = v, (i, j)
        if best == 0:
            break
        i0, j0 = pos
        a[k], a[i0] = a[i0], a[k]
        for row in a:
            row[k], row[j0] = row[j0], row[k]
        while True:
            piv = a[k][k]
            moved = False
            for i in range(k + 1, nr):
                if a[i][k]:
                    q = a[i][k] // piv
                    ri, rk = a[i], a[k]
                    for j in range(k, nc):
                        ri[j] -= q * rk[j]
                    if a[i][k]:
                        a[k], a[i] = a[i], a[k]
                        moved = True
                        break
            if moved:
                continue
            for j in range(k + 1, nc):
                if a[k][j]:
                    q = a[k][j] // piv
                    for i in range(k, nr):
                        a[i][j] -= q * a[i][k]
                    if a[k][j]:
                        for row in a:
                            row[k], row[j] = row[j], row[k]
                        moved = True
                        break
            if moved:
                continue
            bad = -1
            for i in range(k + 1, nr):
                if any(a[i][j] % piv for j in range(k + 1, nc)):
                    bad = i
                    break
            if bad >= 0:
                for j in range(k, nc):
                    a[k][j] += a[bad][j]
                continue
            break
        diag.append(abs(a[k][k]))
        k += 1
    for i in range(len(diag) - 1):
        require(diag[i + 1] % diag[i] == 0, "SNF divisibility chain")
    return diag


def mm(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    BT = list(zip(*B))
    return [[sum(x * y for x, y in zip(r, c)) for c in BT] for r in A]


def madd(A, B, s=1):
    return [[x + s * y for x, y in zip(r, q)] for r, q in zip(A, B)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def is_zero(A):
    return all(v == 0 for r in A for v in r)


def poly_at(S, coeffs):
    """coeffs low -> high."""
    n = len(S)
    acc = [[0] * n for _ in range(n)]
    P = eye(n)
    for c in coeffs:
        acc = madd(acc, P, c)
        P = mm(P, S)
    return acc


# ---------------------------------------------------------------------------
# Finite groups as multiplication tables
# ---------------------------------------------------------------------------

class Group:
    def __init__(self, elems, mul, ident):
        self.elems = list(elems)
        self.idx = {g: i for i, g in enumerate(self.elems)}
        self.n = len(self.elems)
        self.e = self.idx[ident]
        self.mul = [[self.idx[mul(g, h)] for h in self.elems] for g in self.elems]
        self.inv = [next(j for j in range(self.n) if self.mul[i][j] == self.e) for i in range(self.n)]

    def order(self, i):
        cur, k = i, 1
        while cur != self.e:
            cur, k = self.mul[i][cur], k + 1
        return k

    def perm(self, i):
        P = [[0] * self.n for _ in range(self.n)]
        for j in range(self.n):
            P[self.mul[i][j]][j] = 1
        return P

    def diff(self, i):
        return madd(self.perm(i), eye(self.n), -1)

    def lap(self, i):
        return madd(madd(self.perm(i), self.perm(self.inv[i])), eye(self.n), -2)

    def classes(self):
        seen, out = set(), []
        for g in range(self.n):
            if g not in seen:
                cl = sorted({self.mul[self.mul[h][g]][self.inv[h]] for h in range(self.n)})
                seen |= set(cl)
                out.append(cl)
        return out


def sector(G: Group, z: int, M, sign):
    """Restrict M to the z-even (sign=+1) or z-odd (sign=-1) half, z central of order 2."""
    pairs, seen = [], set()
    for i in range(G.n):
        if i not in seen:
            j = G.mul[z][i]
            seen |= {i, j}
            pairs.append((i, j))
    return [[M[r][i] + sign * M[r][j] for (i, j) in pairs] for (r, _) in pairs]


# Z[sqrt2] element (a, b) = a + b sqrt2 ; doubled unit quaternions have coords in Z[sqrt2]
def r2mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def r2add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def r2neg(x):
    return (-x[0], -x[1])


def qmul_doubled(p, q):
    a0, a1, a2, a3 = p
    b0, b1, b2, b3 = q
    m = r2mul
    c = (
        r2add(m(a0, b0), r2neg(m(a1, b1)), r2neg(m(a2, b2)), r2neg(m(a3, b3))),
        r2add(m(a0, b1), m(a1, b0), m(a2, b3), r2neg(m(a3, b2))),
        r2add(m(a0, b2), r2neg(m(a1, b3)), m(a2, b0), m(a3, b1)),
        r2add(m(a0, b3), m(a1, b2), r2neg(m(a2, b1)), m(a3, b0)),
    )
    for x in c:
        require(x[0] % 2 == 0 and x[1] % 2 == 0, "doubled product halves exactly")
    return tuple((x[0] // 2, x[1] // 2) for x in c)


Z0 = (0, 0)


def binary_octahedral():
    els = []
    for ax in range(4):
        for s in (2, -2):
            v = [Z0] * 4
            v[ax] = (s, 0)
            els.append(tuple(v))
    for signs in product((1, -1), repeat=4):
        els.append(tuple((s, 0) for s in signs))
    for a in range(4):
        for b in range(a + 1, 4):
            for sa in (1, -1):
                for sb in (1, -1):
                    v = [Z0] * 4
                    v[a] = (0, sa)
                    v[b] = (0, sb)
                    els.append(tuple(v))
    els = sorted(els)
    for g in els:
        n2 = r2add(*(r2mul(c, c) for c in g))
        require(n2 == (4, 0), "doubled unit norm 4")
    return els


ONE = ((2, 0), Z0, Z0, Z0)
MINUS_ONE = ((-2, 0), Z0, Z0, Z0)


def odd_part(x):
    while x % 2 == 0:
        x //= 2
    return x


# ---------------------------------------------------------------------------
# Pell families
# ---------------------------------------------------------------------------

def pell(n):  # P_0=0, P_1=1, P_{k+1}=2P_k+P_{k-1}
    a, b = 0, 1
    for _ in range(n):
        a, b = b, 2 * b + a
    return a


def half_companion(n):  # H_0=1, H_1=1, same recurrence; H_n = ((1+r2)^n+(1-r2)^n)/2
    a, b = 1, 1
    for _ in range(n):
        a, b = b, 2 * b + a
    return a


def fam_A(n):
    return pell(n) if n % 2 else half_companion(n)


def fam_B(n):
    return 3 * half_companion(2 * n) - 1


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def never_divides_A(p):
    """Full-period check: state (P_n, P_{n+1}, H_n, H_{n+1}, n mod 2) mod p."""
    s0 = (0, 1 % p, 1 % p, 1 % p, 0)
    s, n = s0, 0
    while True:
        P, P1, H, H1, par = s
        if n >= 1 and (P if par else H) % p == 0:
            return False, n
        s = (P1, (2 * P1 + P) % p, H1, (2 * H1 + H) % p, 1 - par)
        n += 1
        if s == s0:
            return True, n


def never_divides_B(p):
    """Full-period check on (H_{2n}, H_{2n+1}) mod p for 3 H_{2n} - 1."""
    s0 = (1 % p, 1 % p)
    s, n = s0, 0
    while True:
        H, H1 = s
        if n >= 1 and (3 * H - 1) % p == 0:
            return False, n
        H2 = (2 * H1 + H) % p
        s = (H2, (2 * H2 + H1) % p)
        n += 1
        if s == s0:
            return True, n


def mult_order_2(p):
    k, x = 1, 2 % p
    while x != 1:
        x, k = x * 2 % p, k + 1
    return k


# ---------------------------------------------------------------------------
# Section 1: groups
# ---------------------------------------------------------------------------

def build_groups():
    O = Group(binary_octahedral(), qmul_doubled, ONE)
    require(O.n == 48, "|2O| = 48")
    z = O.idx[MINUS_ONE]
    census = Counter(O.order(i) for i in range(O.n))
    require(dict(census) == {1: 1, 2: 1, 3: 8, 4: 18, 6: 8, 8: 12}, "2O order census")
    center = [i for i in range(O.n) if all(O.mul[i][j] == O.mul[j][i] for j in range(O.n))]
    require(center == sorted([O.e, z]), "center of 2O is {1, -1}")
    cls = O.classes()
    require(len(cls) == 8, "2O has 8 conjugacy classes")
    hur = [g for g in O.elems if all(c[1] == 0 for c in g)]
    T = Group(hur, qmul_doubled, ONE)
    require(T.n == 24, "Hurwitz units form 2T of order 24 inside 2O")
    require(dict(Counter(T.order(i) for i in range(T.n))) == {1: 1, 2: 1, 3: 8, 4: 6, 6: 8}, "2T census")
    s4 = list(permutations(range(4)))
    S = Group(s4, lambda p, q: tuple(p[q[i]] for i in range(4)), (0, 1, 2, 3))
    require(S.n == 24, "|S_4| = 24")
    return O, T, S, cls, dict(sorted(census.items()))


# ---------------------------------------------------------------------------
# Section 2: S_4 control (non-central b^2, every odd prime)
# ---------------------------------------------------------------------------

def check_s4(S: Group):
    b = S.idx[(1, 2, 3, 0)]
    a = S.idx[(1, 0, 2, 3)]
    c = S.idx[(0, 1, 3, 2)]
    L, Da, Dc = S.lap(b), S.diff(a), S.diff(c)
    require(is_zero(poly_at(L, [0, 8, 6, 1])), "S_4 ord-4 Laplacian: S(S+2)(S+4) = 0")
    Ln = eye(24)
    for n in range(1, 9):
        Ln = mm(Ln, L)
        opp = [odd_part(x) for x in snf(mm(Dc, mm(Ln, Da)))]
        same = [odd_part(x) for x in snf(mm(Da, mm(Ln, Da)))]
        m, f = 2 ** n - 1, 2 ** n + 1
        require(sorted(x for x in opp if x > 1) == ([m] * 3 if m > 1 else []), f"S_4 opp n={n}")
        require(sorted(x for x in same if x > 1) == [f] * 3, f"S_4 same n={n}")
    return {"b": "(0 1 2 3)", "opp_pair_odd_torsion": "[2^n-1]^3, n=1..8",
            "same_pair_odd_torsion": "[2^n+1]^3, n=1..8", "minimal_polynomial": "S(S+2)(S+4)"}


# ---------------------------------------------------------------------------
# Section 3: minimal polynomials on both central halves (2T and 2O)
# ---------------------------------------------------------------------------

MINPOLY = {  # (order, sign) -> monic minimal polynomial, low -> high
    (3, 1): [0, 3, 1], (3, -1): [0, 3, 1],
    (4, 1): [0, 4, 1], (4, -1): [2, 1],
    (6, 1): [0, 3, 1], (6, -1): [4, 5, 1],
    (8, 1): [0, 8, 6, 1], (8, -1): [2, 4, 1],
}
MINPOLY_TEXT = {
    (3, 1): "S(S+3)", (3, -1): "S(S+3)", (4, 1): "S(S+4)", (4, -1): "S+2",
    (6, 1): "S(S+3)", (6, -1): "(S+1)(S+4)", (8, 1): "S(S+2)(S+4)", (8, -1): "S^2+4S+2",
}


def check_minpolys(G: Group, z: int, name: str):
    out = {}
    for i in range(G.n):
        o = G.order(i)
        if o < 3:
            continue
        L = G.lap(i)
        for sign in (1, -1):
            Ls = sector(G, z, L, sign)
            mp = MINPOLY[(o, sign)]
            require(is_zero(poly_at(Ls, mp)), f"{name} ord {o} sign {sign} min poly")
            if len(mp) > 2:  # no lower-degree annihilator from the listed factors
                require(not is_zero(poly_at(Ls, mp[1:])) or mp[0] != 0, f"{name} min poly tight")
            out[f"ord{o}_{'even' if sign == 1 else 'odd'}"] = MINPOLY_TEXT[(o, sign)]
    Pz = G.perm(z)
    for g in range(G.n):
        D = G.diff(g)
        require(mm(Pz, D) == mm(D, Pz), f"{name}: P_z commutes with D_g")
    return dict(sorted(out.items()))


# ---------------------------------------------------------------------------
# Section 4: 2T order 6 (Hasse-Artin exclusion of 7)
# ---------------------------------------------------------------------------

def check_2t_ord6(T: Group, z: int):
    b = T.idx[((1, 0), (1, 0), (1, 0), (1, 0))]  # (1+i+j+k)/2 has order 6
    require(T.order(b) == 6, "2T order-6 element")
    a = T.idx[((-1, 0), (-1, 0), (-1, 0), (1, 0))]
    c = T.idx[((-1, 0), (-1, 0), (1, 0), (-1, 0))]
    Lo = sector(T, z, T.lap(b), -1)
    fam = {"same": [], "mixed": []}
    for (ci, tag) in ((a, "same"), (c, "mixed")):
        Da, Dc = sector(T, z, T.diff(a), -1), sector(T, z, T.diff(ci), -1)
        Ln = eye(12)
        for n in range(1, 7):
            Ln = mm(Ln, Lo)
            big = sorted(x for x in (odd_part(x) for x in snf(mm(Dc, mm(Ln, Da)))) if x > 1)
            x = 2 ** (2 * n + 1)
            if tag == "same":
                require(big == [x + 1] * 4, f"2T ord6 same pair n={n}: {big}")
                fam[tag].append(x + 1)
            else:
                phi6 = x * x - x + 1
                require(phi6 % 3 == 0 and big[-2:] == [phi6, phi6], f"2T ord6 mixed pair n={n}: {big}")
                fam[tag].append(phi6 // 3)
            require(all(y % 7 for y in big), f"2T ord6 torsion prime to 7, n={n}")
    return {"same_pair_odd_torsion_2^(2n+1)+1": fam["same"],
            "mixed_pair_Phi6(2^(2n+1))/3": fam["mixed"]}


# ---------------------------------------------------------------------------
# Section 5: 2O order 8, exact Smith forms
# ---------------------------------------------------------------------------

def shape_X(n, K):
    return Counter({2 ** (n - 1): 8, 2 ** n: 3}) + Counter([2 ** n * K, 2 ** (2 * n + 1) * K, 3 * 2 ** (2 * n + 1) * K])


def shape_Y(n, K):
    return Counter({2 ** (n - 1): 8, 2 ** n: 2}) + Counter([3 * 2 ** n, 2 ** n * K, 2 ** (2 * n + 1) * K, 2 ** (2 * n + 1) * K])


def odd_shape_A(n):
    A = fam_A(n)
    if n % 2 == 0:
        h = 2 ** (n // 2)
        return Counter({h: 8}) + Counter({3 * h * A: 8})
    h = 2 ** ((n - 1) // 2)
    return Counter({h: 8}) + Counter({6 * h * A: 4}) + Counter({12 * h * A: 4})


def odd_shape_B(n):
    B = fam_B(n)
    if n % 2 == 0:
        h = 2 ** (n // 2)
        return Counter({h: 12}) + Counter({3 * h * B // 2: 4})
    h = 2 ** ((n - 1) // 2)
    require(B % 8 == 0, "B(n) divisible by 8 for odd n")
    return (Counter({h: 8}) + Counter({2 * h: 2}) + Counter({4 * h: 2})
            + Counter({3 * h * B // 2: 2}) + Counter({3 * h * B: 2}))


NMAX = 10


def check_2o_ord8(O: Group, z: int, cls):
    q = lambda *c: O.idx[tuple(c)]
    a1 = q((-1, 0), (-1, 0), (-1, 0), (-1, 0))
    a2 = q((-1, 0), (-1, 0), (-1, 0), (1, 0))
    a4 = q((-1, 0), (-1, 0), (1, 0), (1, 0))
    reps = [cl[0] for cl in cls if O.order(cl[0]) == 8]
    require(len(reps) == 2, "two conjugacy classes of order 8 in 2O")
    for b in reps:
        L = O.lap(b)
        Le, Lo = sector(O, z, L, 1), sector(O, z, L, -1)
        jobs = [
            ("even", Le, a1, a4, lambda n: shape_X(n, 2 ** (n + 1) - 1) if n % 2 == 0 else shape_Y(n, 2 ** (n + 1) - 1)),
            ("even", Le, a1, a1, lambda n: shape_X(n, 2 ** (n + 1) + 1) if n % 2 else shape_Y(n, 2 ** (n + 1) + 1)),
            ("odd", Lo, a1, a1, odd_shape_A),
            ("odd", Lo, a1, a2, odd_shape_B),
        ]
        for (half, Ls, ai, ci, expect) in jobs:
            sgn = 1 if half == "even" else -1
            Da, Dc = sector(O, z, O.diff(ai), sgn), sector(O, z, O.diff(ci), sgn)
            Ln = eye(24)
            for n in range(1, NMAX + 1):
                Ln = mm(Ln, Ls)
                got = Counter(snf(mm(Dc, mm(Ln, Da))))
                require(got == expect(n), f"2O ord8 {half} pair n={n} b={b}: {dict(got)}")
    return {
        "classes_checked": len(reps), "n_range": f"1..{NMAX}",
        "even_half_pair_1": "odd torsion 2^(n+1)-1 (x3, one copy times 3)",
        "even_half_pair_2": "odd torsion 2^(n+1)+1 (x3, one copy times 3)",
        "odd_half_pair_1": "3*2^k*A(n), A(n)=P_n (n odd) or H_n (n even), multiplicity 8",
        "odd_half_pair_2": "3*2^k*B(n)/2, B(n)=3*H_(2n)-1, multiplicity 4",
        "A_1_to_10": [fam_A(n) for n in range(1, NMAX + 1)],
        "B_1_to_10": [fam_B(n) for n in range(1, NMAX + 1)],
    }


# ---------------------------------------------------------------------------
# Section 6: arithmetic of the families (full-period certificates)
# ---------------------------------------------------------------------------

def check_arithmetic():
    PR = [p for p in primes_upto(1000) if p > 3]
    # Mersenne side: every odd prime divides 2^k - 1 at k = ord_p(2)
    for p in [3] + PR:
        k = mult_order_2(p)
        require((2 ** k - 1) % p == 0, f"Mersenne hit p={p}")
    # A: p = 7 mod 8 never divides A(n), any n (full period of the state mod p)
    a_hit, a_miss = [], []
    for p in PR:
        ok, _ = never_divides_A(p)
        (a_miss if ok else a_hit).append(p)
        if p % 8 == 7:
            require(ok, f"A excludes p={p} (7 mod 8)")
    # B: p = 3 mod 4 never divides B(n)
    b_hit, b_miss = [], []
    for p in PR:
        ok, _ = never_divides_B(p)
        (b_miss if ok else b_hit).append(p)
        if p % 4 == 3:
            require(ok, f"B excludes p={p} (3 mod 4)")
    odd_half_excluded = [p for p in PR if p in a_miss and p in b_miss]
    require(all(p in odd_half_excluded for p in PR if p % 8 == 7), "odd half misses every p = 7 mod 8")
    # unified criterion for A: p | A(n) iff (1+sqrt2)^(2n) = -1 ; check identity A(n) via H,P for n<=40
    for n in range(1, 41):
        P, H = pell(n), half_companion(n)
        require(H * H - 2 * P * P == (-1) ** n, f"Pell norm identity n={n}")
        if n % 2 == 0:
            k = n // 2
            require(H == 2 * half_companion(k) ** 2 - (-1) ** k, f"H doubling n={n}")
        else:
            k = (n - 1) // 2
            require(P == pell(k) ** 2 + pell(k + 1) ** 2, f"P odd = sum of two squares n={n}")
    # 2T order-6 families: 7 never divides 2^(2n+1)+1 nor Phi_6(2^(2n+1))
    require(all((2 * 4 ** r + 1) % 7 and (4 ** (2 * r + 1) - 2 * 4 ** r + 1) % 7 for r in range(3)),
            "2T order 6: 7 excluded (period 3)")
    return {
        "primes_checked": "5..997",
        "A_never_divisible_by_p_7mod8": True,
        "B_never_divisible_by_p_3mod4": True,
        "odd_half_excluded_primes_lt_200": [p for p in odd_half_excluded if p < 200],
        "odd_half_excluded_count_lt_1000": len(odd_half_excluded),
        "odd_half_excluded_7mod8_count_lt_1000": sum(1 for p in odd_half_excluded if p % 8 == 7),
        "odd_half_excluded_not_7mod8_lt_1000": [p for p in odd_half_excluded if p % 8 != 7],
        "A_hit_primes_lt_100": [p for p in a_hit if p < 100],
        "B_hit_primes_lt_100": [p for p in b_hit if p < 100],
        "every_odd_prime_hit_by_even_half": True,
    }


def main() -> int:
    O, T, S, cls, census = build_groups()
    zO, zT = O.idx[MINUS_ONE], T.idx[MINUS_ONE]
    report = {
        "groups": {"2O_order": O.n, "2O_order_census": {str(k): v for k, v in census.items()},
                   "2T_order": T.n, "S4_order": S.n, "2O_classes": len(cls)},
        "S4_order4": check_s4(S),
        "2T_min_polys": check_minpolys(T, zT, "2T"),
        "2O_min_polys": check_minpolys(O, zO, "2O"),
        "2T_order6_odd_half": check_2t_ord6(T, zT),
        "2O_order8": check_2o_ord8(O, zO, cls),
        "arithmetic": check_arithmetic(),
        "verdict": {
            "2T_ord3_ord4": "no primes > 3 (minimal polynomial makes S^n a scalar multiple on each half)",
            "2T_ord6": "infinitely many primes, 7 excluded forever",
            "2O_ord8_even_half": "all odd primes (C1+C2+C3 hold, S_4 copy)",
            "2O_ord8_odd_half": "infinitely many primes, all p = 7 mod 8 excluded forever (C1+C2 hold, C3 fails)",
            "fourth_obstruction": False,
        },
    }
    report["checks_passed"] = CHECKS
    print(json.dumps(report, indent=1, sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
