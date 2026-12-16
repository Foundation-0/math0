#!/usr/bin/env python3
"""Exact Z/Q verification suite: 2x2 trace algebra, Weierstrass points, F_p oracles.

Pure stdlib (fractions, math, json, hashlib, pathlib). Deterministic.
No bare asserts; every check appends to `failures` on failure.
Writes ELLIPTIC_TWIST_TRACE_CERT.json next to this script.
"""

import json
import hashlib
import math
from fractions import Fraction
from pathlib import Path

failures = []
check_count = 0


def check(name, cond):
    global check_count
    check_count += 1
    if not cond:
        failures.append(name)


# ---------------------------------------------------------------------------
# Pillar 1: 2x2 integer matrix trace / adjugate / Chebyshev / Fricke-Vogt
# ---------------------------------------------------------------------------

def mat_mul(g, h):
    return [
        [g[0][0] * h[0][0] + g[0][1] * h[1][0], g[0][0] * h[0][1] + g[0][1] * h[1][1]],
        [g[1][0] * h[0][0] + g[1][1] * h[1][0], g[1][0] * h[0][1] + g[1][1] * h[1][1]],
    ]


def mat_add(g, h):
    return [[g[i][j] + h[i][j] for j in range(2)] for i in range(2)]


def mat_scale(g, k):
    return [[g[i][j] * k for j in range(2)] for i in range(2)]


def trace(m):
    return m[0][0] + m[1][1]


def det(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def adj(m):
    return [[m[1][1], -m[0][1]], [-m[1][0], m[0][0]]]


IDENT = [[1, 0], [0, 1]]
ZERO = [[0, 0], [0, 0]]


def mat_pow(g, n):
    r = IDENT
    base = g
    while n > 0:
        if n & 1:
            r = mat_mul(r, base)
        base = mat_mul(base, base)
        n >>= 1
    return r


def grid_matrices():
    mats = []
    for a in range(-3, 4):
        for b in range(-3, 4):
            for c in range(-3, 4):
                for d in range(-3, 4):
                    mats.append([[a, b], [c, d]])
    # extra structured witnesses: det = prime, det = -prime, unipotents
    extra = [
        [[1, 1], [0, 1]], [[1, 0], [1, 1]], [[2, 1], [1, 1]],
        [[3, 1], [2, 1]], [[5, 2], [3, 1]], [[7, 3], [2, 1]],
        [[0, -1], [1, 0]], [[0, -2], [1, 0]], [[1, 2], [3, 7]],
        [[-1, 2], [-3, -5]], [[13, 5], [8, 3]], [[0, 0], [0, 0]],
        [[2, 0], [0, 0]], [[1, 2], [2, 4]],
    ]
    return mats + extra


def pillar1():
    mats = grid_matrices()
    pairs = [(g, h) for g in mats for h in mats]
    # keep pair checks bounded but rich: full cross product of a core set
    core = mats[::37] + mats[-17:]
    pairs = [(g, h) for g in core for h in core]

    for h in mats:
        t, d = trace(h), det(h)
        # (a) Cayley-Hamilton & adjugate identities
        ch = mat_add(mat_add(mat_mul(h, h), mat_scale(h, -t)), mat_scale(IDENT, d))
        check("p1a CH h^2 - T(h)h + det(h)I == 0", ch == ZERO)
        s = mat_add(h, adj(h))
        check("p1a h + adj(h) == T(h)I", s == mat_scale(IDENT, t))
        p = mat_mul(h, adj(h))
        check("p1a h*adj(h) == det(h)I", p == mat_scale(IDENT, d))
        # (c) Chebyshev/Frobenius recurrence for n in 0..10
        tpow = [trace(IDENT), trace(h)]
        for k in range(2, 13):
            tpow.append(trace(mat_pow(h, k)))
        for n in range(0, 11):
            check(
                "p1c recurrence T(g^{n+2}) = T(g)T(g^{n+1}) - det(g)T(g^n)",
                tpow[n + 2] == t * tpow[n + 1] - d * tpow[n],
            )
        # closed-form prime-power Frobenius trace: when det(g)=p prime-ish and
        # T(g)=a_p, a_{p^k} = T(g^k) equals Lucas/Chebyshev closed form
        # V_0=2, V_1=a_p, V_{k+1}=a_p V_k - p V_{k-1} -- verified independently
        if d > 0:
            a_p = t
            v = [2, a_p]
            for k in range(2, 9):
                v.append(a_p * v[k - 1] - d * v[k - 2])
            for k in range(1, 9):
                check(
                    "p1c closed-form Frobenius a_{p^k} == T(g^k)",
                    tpow[k] == v[k],
                )
            check("p1c a_{p^2} == a_p^2 - 2p", tpow[2] == a_p * a_p - 2 * d)

    for g, h in pairs:
        tg, th = trace(g), trace(h)
        # (b) common-determinant trace identity (denominator-free)
        lhs = tg * th
        rhs = trace(mat_mul(g, h)) + trace(mat_mul(g, adj(h)))
        check("p1b T(g)T(h) == T(gh) + T(g adj(h))", lhs == rhs)
        if det(h) != 0:
            # rational inverse form: T(g*h^{-1}) = T(g*adj(h))/det(h)
            inv_trace = Fraction(trace(mat_mul(g, adj(h))), det(h))
            check(
                "p1b rational T(g)T(h) == T(gh) + det(h)T(g h^-1)",
                Fraction(lhs) == trace(mat_mul(g, h)) + det(h) * inv_trace,
            )
        # (d) Fricke-Vogt commutator trace identity
        comm = mat_mul(mat_mul(mat_mul(g, h), adj(g)), adj(h))
        tgh = trace(mat_mul(g, h))
        dg, dh = det(g), det(h)
        fv = (
            dh * tg * tg + dg * th * th + tgh * tgh - tg * th * tgh
            - 2 * dg * dh
        )
        check("p1d Fricke-Vogt T([g,h]) identity", trace(comm) == fv)
        if dg == 1 and dh == 1:
            markoff = tg * tg + th * th + tgh * tgh - tg * th * tgh - 2
            check("p1d Markoff special case det=1", trace(comm) == markoff)

    # (e) negative control: wrong-sign witness must NOT hold
    g = [[1, 1], [0, 1]]
    h = [[1, 0], [1, 1]]
    wrong = trace(g) * trace(h) == trace(mat_mul(g, h)) - trace(mat_mul(g, adj(h)))
    check("p1e negative control wrong-sign witness fails", not wrong)


# ---------------------------------------------------------------------------
# Pillar 2: exact rational Weierstrass arithmetic
# ---------------------------------------------------------------------------

def on_curve(x, y, A, B):
    return y * y == x * x * x + A * x + B


def weierstrass_double(P, A):
    if P is None:
        return None
    x, y = P
    m = (3 * x * x + A) / (2 * y)
    x2 = m * m - 2 * x
    y2 = m * (x - x2) - y
    return (x2, y2)


def weierstrass_add(P, Q, A):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and y1 == -y2:
        return None
    if P == Q:
        return weierstrass_double(P, A)
    m = (y2 - y1) / (x2 - x1)
    x3 = m * m - x1 - x2
    y3 = m * (x1 - x3) - y1
    return (x3, y3)


def prime_factorization(n):
    n = abs(n)
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def frac_str(f):
    f = Fraction(f)
    if f.denominator == 1:
        return str(f.numerator)
    return "%d/%d" % (f.numerator, f.denominator)


def pillar2():
    # (a) E_5 : y^2 = x^3 - 25 x
    A5, B5 = Fraction(-25), Fraction(0)
    P = (Fraction(25, 4), Fraction(75, 8))
    check("p2a P on E_5 (Fraction)", on_curve(P[0], P[1], A5, B5))
    # denominator-cleared: 75^2 == 25^3 - 25*25*16
    check("p2a denom-cleared 75^2 == 25^3 - 25*25*16", 75 * 75 == 25**3 - 25 * 25 * 16)
    twoP = weierstrass_double(P, A5)
    check("p2a 2P == (1681/144, -62279/1728)",
          twoP == (Fraction(1681, 144), Fraction(-62279, 1728)))
    check("p2a 2P on E_5", on_curve(twoP[0], twoP[1], A5, B5))
    check("p2a denom-cleared 62279^2 == 1681^3 - 25*1681*144^2",
          62279**2 == 1681**3 - 25 * 1681 * 144**2)
    threeP = weierstrass_add(twoP, P, A5)
    check("p2a 3P on E_5", threeP is not None and on_curve(threeP[0], threeP[1], A5, B5))
    check("p2a x(3P) != x(P) and 3P != O",
          threeP is not None and threeP[0] != P[0])
    # Nagell-Lutz non-torsion
    check("p2a denom(x(P)) = 4 > 1", P[0].denominator == 4 and P[0].denominator > 1)
    check("p2a 4*1681/144 non-integral", (4 * 1681) % 144 != 0)
    disc5 = -16 * (4 * (-25) ** 3)
    check("p2a disc(E_5) = 1000000 != 0", disc5 == 1000000 and disc5 != 0)
    check("p2a Nagell-Lutz: x(P) not integral -> P infinite order",
          P[0].denominator != 1)
    # rational right triangle (3/2, 20/3, 41/6), area 5
    a, b, c = Fraction(3, 2), Fraction(20, 3), Fraction(41, 6)
    check("p2a triangle a^2+b^2 == c^2", a * a + b * b == c * c)
    check("p2a triangle area == 5", Fraction(1, 2) * a * b == 5)

    # (b) E_{11,13} : y^2 = x^3 - 432*13^2 x + 8208*13^3
    A = -432 * 13 * 13
    B = 8208 * 13 ** 3
    check("p2b A == -73008, B == 18032976", A == -73008 and B == 18032976)
    Af, Bf = Fraction(A), Fraction(B)
    Q = (Fraction(537, 4), Fraction(-26109, 8))
    check("p2b Q on E_{11,13} (Fraction)", on_curve(Q[0], Q[1], Af, Bf))
    # denominator-cleared integer form: (8y)^2*... use 4^3 scale:
    # (2^3 y)^2 == (2^2 x)^3 + A (2^2 x) 2^2 + B 2^6  with x=537/4, y=-26109/8
    check("p2b denom-cleared 26109^2 == 537^3 + A*537*16 + B*64",
          26109**2 == 537**3 + A * 537 * 16 + B * 64)
    disc = -16 * (4 * A ** 3 + 27 * B * B)
    check("p2b disc(E_{11,13}) != 0", disc != 0)
    twoQ = weierstrass_double(Q, Af)
    check("p2b 2Q on E_{11,13}", twoQ is not None and on_curve(twoQ[0], twoQ[1], Af, Bf))
    check("p2b denom(x(Q)) = 4 > 1 -> Q infinite order (Nagell-Lutz)",
          Q[0].denominator == 4 and Q[0].denominator > 1)
    return {
        "twoP": [frac_str(twoP[0]), frac_str(twoP[1])],
        "threeP": [frac_str(threeP[0]), frac_str(threeP[1])],
        "twoQ": [frac_str(twoQ[0]), frac_str(twoQ[1])],
        "disc_E11_13": disc,
        "disc_E11_13_factorization": {str(k): v for k, v in sorted(prime_factorization(disc).items())},
    }


# ---------------------------------------------------------------------------
# Pillar 3: exact F_p point counting, Hasse, twist sign-flip
# ---------------------------------------------------------------------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def count_points(A, B, p):
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        n += 1 + legendre(rhs, p)
    return n


def f_p2_count(A, B, p):
    # count #E(F_{p^2}) with F_{p^2} = F_p[t]/(t^2 - r) for a non-residue r
    r = 2
    while legendre(r, p) != -1:
        r += 1
    # element (a, b) represents a + b t ; multiplication mod t^2 = r
    def mul(u, v):
        return ((u[0] * v[0] + r * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def powf(u, n):
        res = (1, 0)
        while n > 0:
            if n & 1:
                res = mul(res, u)
            u = mul(u, u)
            n >>= 1
        return res

    n = 1
    half = (p * p - 1) // 2
    for a in range(p):
        for b in range(p):
            x = (a, b)
            x2 = mul(x, x)
            x3 = mul(x2, x)
            rhs = (x3[0] + A * x[0] % p + B % p, (x3[1] + A * x[1]) % p)
            ls = powf(rhs, half)
            if ls == (1, 0):
                n += 2
            elif ls == (0, 0):
                n += 1
    return n


def pillar3():
    e1_primes = [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    e11_primes = [5, 7, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    summary = {"E1_E5": [], "E11_E11_13": []}

    for p in e1_primes:
        n1 = count_points(-1, 0, p)
        n5 = count_points(-25, 0, p)
        a1 = p + 1 - n1
        a5 = p + 1 - n5
        check("p3 E_1 Hasse a_p^2 <= 4p (p=%d)" % p, a1 * a1 <= 4 * p)
        check("p3 E_5 Hasse a_p^2 <= 4p (p=%d)" % p, a5 * a5 <= 4 * p)
        check("p3 twist sign-flip a_p(E_5) == legendre(5,p) a_p(E_1) (p=%d)" % p,
              a5 == legendre(5, p) * a1)
        if p % 4 == 3:
            check("p3 CM supersingular p=3 mod 4: a_p(E_1)=a_p(E_5)=0 (p=%d)" % p,
                  a1 == 0 and a5 == 0)
        # Frobenius matrix link: F = [[0,-p],[1,a]], T(F)=a, det(F)=p
        F = [[0, -p], [1, a1]]
        check("p3 T(F_p)=a_p, det(F_p)=p (p=%d)" % p, trace(F) == a1 and det(F) == p)
        F2 = mat_mul(F, F)
        check("p3 T(F_p^2) == a_p^2 - 2p (p=%d)" % p, trace(F2) == a1 * a1 - 2 * p)
        n_p2 = f_p2_count(-1, 0, p)
        check("p3 #E_1(F_{p^2}) == p^2+1 - T(F_p^2) (p=%d)" % p,
              n_p2 == p * p + 1 - trace(F2))
        summary["E1_E5"].append({
            "p": p, "num_E1": n1, "num_E5": n5, "a_E1": a1, "a_E5": a5,
            "legendre_5_p": legendre(5, p), "num_E1_F_p2": n_p2,
        })

    for p in e11_primes:
        A0, B0 = -432, 8208
        A1, B1 = -432 * 13 * 13, 8208 * 13 ** 3
        n0 = count_points(A0, B0, p)
        n1c = count_points(A1, B1, p)
        a0 = p + 1 - n0
        a1t = p + 1 - n1c
        check("p3 E_11 Hasse (p=%d)" % p, a0 * a0 <= 4 * p)
        check("p3 E_11_13 Hasse (p=%d)" % p, a1t * a1t <= 4 * p)
        check("p3 twist sign-flip a_p(E_11_13) == legendre(13,p) a_p(E_11) (p=%d)" % p,
              a1t == legendre(13, p) * a0)
        summary["E11_E11_13"].append({
            "p": p, "num_E11": n0, "num_E11_13": n1c, "a_E11": a0,
            "a_E11_13": a1t, "legendre_13_p": legendre(13, p),
        })
    return summary


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    pillar1()
    p2 = pillar2()
    p3 = pillar3()
    all_passed = len(failures) == 0
    cert = {
        "suite": "elliptic_twist_trace_2d",
        "target": "Foundation-0/math0",
        "pillars": ["matrix_trace_algebra", "rational_weierstrass", "finite_field_oracles"],
        "checks_run": check_count,
        "failures": failures,
        "all_checks_passed": all_passed,
        "pillar2_exact": p2,
        "pillar3_summary": p3,
    }
    out = Path(__file__).resolve().parent / "ELLIPTIC_TWIST_TRACE_CERT.json"
    payload = json.dumps(cert, indent=2, sort_keys=True).encode("utf-8")
    out.write_bytes(payload)
    digest = hashlib.sha256(payload).hexdigest()
    print(json.dumps({
        "checks_run": check_count,
        "failures": len(failures),
        "all_checks_passed": all_passed,
        "cert": out.name,
        "cert_sha256": digest,
    }, indent=2))
    if not all_passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
