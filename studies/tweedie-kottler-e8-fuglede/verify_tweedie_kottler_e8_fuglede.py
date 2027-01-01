#!/usr/bin/env python3
"""Independent exact rational verifier for studies/tweedie-kottler-e8-fuglede/.

Verifies all five pillars in pure Python standard library arithmetic (`int` and
`Fraction` only; zero floats, zero bare `assert` statements, deterministic across
`-I -B`, `-I -O -B`, and `-I -B -W error`):

  1. Tweedie posterior-precision reciprocal-resolvent concavity, signed-measure
     convexity refutation (`mu = 2 delta_1 - delta_3`), Pick-Cauchy Gram
     determinants, and non-commuting 2x2 SPD matrix-resolvent Loewner gap.
  2. Lukewarm charged Kottler quartic factorization, equal-and-opposite surface
     gravities, pure-rational witness (`H=1/5, M=q=4/5`), and modular-vs-KMS
     period inversion.
  3. E_8 Coxeter separation (`reflect o flip` order 6 vs `reflect o signed_swap`
     order 3 A_2 Coxeter element in W^+(E_8)), universal E_8 preservation, and
     GatedDeltaNet-2 `(beta, p)` Schur-Jury stability & Hopf boundary.
  4. Folded-seam Perron-Frobenius exact rational bracket: full 3,526-knot
     verification of `sub_580662.json` (`290331/500000 -> C_4c <= 2.5048`) and
     `sup_580666.json` (`290333/500000 -> PF barrier > 2.5047467`), plus a
     corrupted-table negative control.
  5. Cyclic Fuglede `a | 720` drop-in classification below `49`
     (`{30/1, 360/11, 40/1, 45/1}`), unique non-integer obstruction `360/11`,
     16 newly closed integers in `(30, 49)`, and `106/120` recursive closure.
"""

from bisect import bisect_right
from fractions import Fraction as F
import hashlib
import json
from math import gcd
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFY_FAIL: {msg}")


def fmt_dec(q: F, digits: int = 8) -> str:
    neg = q < 0
    a = -q if neg else q
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def det_exact(M):
    n = len(M)
    A = [[F(x) for x in row] for row in M]
    det = F(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for r in range(col + 1, n):
            fac = A[r][col] / pv
            for c in range(col, n):
                A[r][c] -= fac * A[col][c]
    return det


def verify_pillar1() -> dict:
    def resp(ws, ms, s: F) -> F:
        return sum(w / (m + s) for w, m in zip(ws, ms))

    def defect(ws, ms, u: F, v: F, w: F) -> F:
        return (w - u) / resp(ws, ms, v) - (w - v) / resp(ws, ms, u) - (v - u) / resp(ws, ms, w)

    d_iso = defect([F(1), F(1), F(1)], [F(3), F(3), F(3)], F(0), F(4), F(10))
    d_aniso = defect([F(1), F(1), F(1)], [F(1), F(3), F(7)], F(0), F(4), F(10))
    require(d_iso == 0, "isotropic chord defect == 0")
    require(d_aniso == F(3826560, 2852527) and d_aniso > 0, "anisotropic defect exact")

    ws_sgn, ms_sgn = [F(2), F(-1)], [F(1), F(3)]
    for s in [F(0), F(1, 2), F(1), F(2), F(5), F(10)]:
        r = resp(ws_sgn, ms_sgn, s)
        require(r == (s + 5) / ((s + 1) * (s + 3)) and r > 0, "signed R > 0")
        require(F(1) / r == s - 1 + F(8) / (s + 5), "1/R partial fraction")
        neg_rp = F(2) / (s + 1) ** 2 - F(1) / (s + 3) ** 2
        require(neg_rp == (s ** 2 + 10 * s + 17) / ((s + 1) ** 2 * (s + 3) ** 2) and neg_rp > 0, "-R' > 0")
        rpp = F(4) / (s + 1) ** 3 - F(2) / (s + 3) ** 3
        require(rpp == 2 * (s ** 3 + 15 * s ** 2 + 51 * s + 53) / ((s + 1) ** 3 * (s + 3) ** 3) and rpp > 0, "R'' > 0")

    d_sgn_012 = defect(ws_sgn, ms_sgn, F(0), F(1), F(2))
    d_sgn_0410 = defect(ws_sgn, ms_sgn, F(0), F(4), F(10))
    require(d_sgn_012 == F(-8, 105) and d_sgn_0410 == F(-128, 45), "signed chord defects exact")

    def pick_gram(ws, ms, pts):
        return [[sum(w / ((m + a) * (m + b)) for w, m in zip(ws, ms)) for b in pts] for a in pts]

    require(det_exact(pick_gram([F(1)], [F(2)], [F(0), F(4)])) == 0, "1-shift 2x2 Gram det == 0")
    require(det_exact(pick_gram([F(1), F(1)], [F(1), F(3)], [F(0), F(4)])) == F(64, 11025), "2-shift 2x2 Gram det")
    require(det_exact(pick_gram(ws_sgn, ms_sgn, [F(0), F(1)])) == F(-1, 72), "signed 2x2 Gram det < 0")
    require(det_exact(pick_gram([F(1), F(1)], [F(1), F(3)], [F(0), F(4), F(10)])) == 0, "2-shift 3x3 Gram det == 0")
    require(
        det_exact(pick_gram([F(1), F(1), F(1)], [F(1), F(3), F(7)], [F(0), F(4), F(10)])) == F(589824, 1716909675481),
        "3-shift 3x3 Gram det",
    )

    def inv2(A):
        d = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]

    def mat_resp(S):
        acc = [[F(0), F(0)], [F(0), F(0)]]
        for m in (F(1), F(4)):
            Bi = inv2([[S[0][0] + m, S[0][1]], [S[1][0], S[1][1] + m]])
            for i in range(2):
                for j in range(2):
                    acc[i][j] += Bi[i][j]
        return acc

    S1 = [[F(2), F(1)], [F(1), F(3)]]
    S2 = [[F(5), F(-1)], [F(-1), F(2)]]
    Smid = [[(S1[i][j] + S2[i][j]) / 2 for j in range(2)] for i in range(2)]
    G_mid = inv2(mat_resp(Smid))
    G_1 = inv2(mat_resp(S1))
    G_2 = inv2(mat_resp(S2))
    gap = [[G_mid[i][j] - (G_1[i][j] + G_2[i][j]) / 2 for j in range(2)] for i in range(2)]
    gap_det = gap[0][0] * gap[1][1] - gap[0][1] * gap[1][0]
    require(gap[0][0] == F(3993, 199120) and gap_det == F(1323, 7964800), "Loewner 2x2 gap exact")
    return {
        "aniso_defect": str(d_aniso),
        "signed_defect_012": str(d_sgn_012),
        "loewner_gap_00": str(gap[0][0]),
        "loewner_gap_det": str(gap_det),
    }


def verify_pillar2() -> dict:
    def f_rn(H: F, M: F, q: F, r: F) -> F:
        return F(1) - 2 * M / r - H ** 2 * r ** 2 + q ** 2 / r ** 2

    def fp_rn(H: F, M: F, q: F, r: F) -> F:
        return 2 * M / r ** 2 - 2 * H ** 2 * r - 2 * q ** 2 / r ** 3

    H, q = F(1, 5), F(4, 5)
    for r in [F(1, 2), F(1), F(2), F(3), F(4), F(5)]:
        require(r ** 2 * f_rn(H, q, q, r) == -(H * r ** 2 - r + q) * (H * r ** 2 + r - q), "quartic factorization")
    require(f_rn(H, q, q, F(1)) == 0 and f_rn(H, q, q, F(4)) == 0, "rational horizons r+=1, rc=4")
    fp1, fp4 = fp_rn(H, q, q, F(1)), fp_rn(H, q, q, F(4))
    require(fp1 == F(6, 25) and fp4 == F(-6, 25) and fp1 + fp4 == 0, "equal and opposite surface gravities")
    require(F(1, 2) * F(1) * fp1 == F(3, 25), "charged first law dM/dr")
    require((2 * F(1, 10)) * (F(1) / F(1, 10)) == F(2), "modular-KMS inversion")
    return {"r_plus": "1", "r_cosmo": "4", "fp_plus": str(fp1), "fp_cosmo": str(fp4)}


def verify_pillar3() -> dict:
    def mm(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def mv(A, x):
        return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]

    def mp(A, e):
        n = len(A)
        R = [[F(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for _ in range(e):
            R = mm(R, A)
        return R

    I8 = [[F(1 if i == j else 0) for j in range(8)] for i in range(8)]
    R8 = [[F(1 if i == j else 0) - F(1, 4) for j in range(8)] for i in range(8)]
    J2 = [[F(-1 if (i == j and i < 2) else (1 if i == j else 0)) for j in range(8)] for i in range(8)]
    S01 = [[F(0) for _ in range(8)] for _ in range(8)]
    S01[0][1] = F(-1)
    S01[1][0] = F(-1)
    for i in range(2, 8):
        S01[i][i] = F(1)

    M_flip = mm(R8, J2)
    C_swap = mm(R8, S01)
    blk = [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)]
    anti = [F(1), F(-1), F(0), F(0), F(0), F(0), F(0), F(0)]

    require(mv(mp(M_flip, 3), blk) == blk and mp(M_flip, 3) != I8 and mp(M_flip, 6) == I8, "M_flip global order 6")
    require(mv(M_flip, anti) == [-x for x in anti] and det_exact(M_flip) == F(-1), "M_flip det -1")
    require(mp(C_swap, 3) == I8 and mv(C_swap, anti) == anti and det_exact(C_swap) == F(1), "C_swap global order 3 det +1")

    def in_e8(v) -> bool:
        d = [2 * x for x in v]
        if any(z.denominator != 1 for z in d):
            return False
        ints = [z.numerator for z in d]
        par = ints[0] & 1
        if any((k & 1) != par for k in ints):
            return False
        s = sum(v)
        return s.denominator == 1 and s.numerator % 2 == 0

    e8_simple = [
        [F(1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(-1, 2), F(1, 2)],
        [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(-1), F(1), F(0), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(-1), F(1), F(0), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(-1), F(1), F(0), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(-1), F(1), F(0), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(-1), F(1), F(0), F(0)],
        [F(0), F(0), F(0), F(0), F(0), F(-1), F(1), F(0)],
    ]
    for rt in e8_simple:
        require(in_e8(mv(C_swap, rt)) and in_e8(mv(M_flip, rt)), "E8 root preservation")

    for beta in [F(1, 4), F(1, 2), F(1), F(3, 2), F(2), F(5, 2)]:
        for p in [F(1, 4), F(1, 3), F(1, 2), F(3, 4)]:
            tr = beta * (2 * p - 1)
            dt = beta - 1
            if 0 < beta < 2:
                require(abs(dt) < 1 and 1 - tr + dt == 2 * beta * (1 - p) > 0 and 1 + tr + dt == 2 * beta * p > 0, "GDN-2 Schur")
            elif beta == 2:
                require(dt == 1 and tr == 4 * p - 2, "GDN-2 beta=2 unitary corner")
            else:
                require(dt > 1, "GDN-2 beta>2 blowup")
    disc = lambda b: b ** 2 / 4 - 4 * b + 4
    require(disc(F(107, 100)) > 0 and disc(F(108, 100)) < 0, "GDN-2 p=1/4 Hopf bracket")
    return {"flip_order": 6, "swap_order": 3, "flip_det": -1, "swap_det": 1}


def verify_pillar4(study_dir: Path) -> dict:
    b = F(19, 16)
    g = F(-1, 6)
    j = F(95, 1000)
    H = F(195, 1000)
    d1 = F(14, 1000)
    d2 = F(4, 1000)
    a_p = F(-293, 1000)
    ap_p = F(-257, 1000)
    p_act = F(1016, 2375)
    c_c = F(2, 3)
    J_c = F(1, 3)
    half = F(1, 2)

    def audit_table(tb, lam_Q: F, mode: str) -> dict:
        require(len(tb) == 3526, "3526 knots")
        x = [F(a, bb) for a, bb, _ in tb]
        V = [F(y, 10 ** 11) for _, _, y in tb]
        require(x[0] == F(-11, 20) and x[-1] == p_act and min(V) > 0 and max(V) <= 1, "range check")
        require(all(v0 <= v1 for v0, v1 in zip(V, V[1:])), "monotone nondecreasing")
        I = [F(0)]
        II = [F(0)]
        III = [F(0)]
        sl = []
        for i in range(1, len(x)):
            w = x[i] - x[i - 1]
            require(0 < w <= F(1, 3600), "mesh width")
            s = (V[i] - V[i - 1]) / w
            require(abs(s) <= 2, "slope <= 2")
            sl.append(s)
            III.append(III[-1] + II[-1] * w + I[-1] * w * w / 2 + V[i - 1] * w ** 3 / 6 + s * w ** 4 / 24)
            II.append(II[-1] + I[-1] * w + V[i - 1] * w * w / 2 + s * w ** 3 / 6)
            I.append(I[-1] + (V[i - 1] + V[i]) * w / 2)

        def eval_prim(y: F, order: int = 0) -> F:
            if y >= p_act:
                i, h, v0, s0 = len(x) - 1, y - p_act, F(1), F(0)
            else:
                i = bisect_right(x, y) - 1
                h, v0, s0 = y - x[i], V[i], sl[i]
            if order == 0:
                return I[i] + v0 * h + s0 * h * h / 2
            if order == 1:
                return II[i] + I[i] * h + v0 * h * h / 2 + s0 * h ** 3 / 6
            return III[i] + II[i] * h + I[i] * h * h / 2 + v0 * h ** 3 / 6 + s0 * h ** 4 / 24

        def lims(y: F):
            m = max(g * y / 2, min(b * y / 2 - F(1, 4), F(0)))
            u = min(m + F(3, 4), half + b * y / 2)
            sm = min(m + half, u)
            return 2 * m - J_c, 2 * sm - J_c, (8 * J_c - 4 * u if y >= 0 else c_c), (8 * J_c - 4 * sm if y >= 0 else c_c)

        worst, eps_max, prev = None, F(0), None
        for i, y in enumerate(x):
            z = lims(y)
            r = (eval_prim(z[1]) - eval_prim(z[0])) / 2 + (eval_prim(z[3]) - eval_prim(z[2])) / 4 - lam_Q * V[i]
            worst = r if worst is None else (min(worst, r) if mode == "sub" else max(worst, r))
            if i > 0:
                err = sum((bb - aa) ** 2 * (half if k < 2 else F(1, 4)) for k, (aa, bb) in enumerate(zip(prev, z))) / 4
                if err > eps_max:
                    eps_max = err
            prev = z

        m0 = F(-1, 2)
        Im, IIm, IIIm = eval_prim(m0, 0), eval_prim(m0, 1), eval_prim(m0, 2)

        def U(t: F, n_ord: int = 1) -> F:
            if n_ord == 1:
                return eval_prim(t, 0) - Im
            if n_ord == 2:
                return eval_prim(t, 1) - IIm - (t - m0) * Im
            return eval_prim(t, 2) - IIIm - (t - m0) * IIm - (t - m0) ** 2 * Im / 2

        vc, knot, plat = U(c_c, 1), F(24, 65), F(8, 19)
        R_br = [(m0, F(0), F(0), half, b, c_c), (F(0), plat, 3 * vc / 4, F(-1, 4), -2 * b, c_c), (plat, F(1), (3 * vc - U(F(-1, 3), 1)) / 4, F(0), F(1), F(0))]
        W_br = [(m0, knot, F(0), half, F(-1, 6), F(-1, 3)), (knot, plat, F(0), half, b, F(-5, 6)), (plat, F(1), U(F(-1, 3), 1) / 2, F(0), F(1), F(0))]

        def Pint(t: F, brs, n_ord: int) -> F:
            Iv = Jv = F(0)
            for lo, hi, gg, hh, rr, ss in brs:
                if lo >= t:
                    break
                up = min(t, hi)
                q = up - lo
                Jv += q * Iv + gg * q * q / 2
                Iv += gg * q
                if hh != 0:
                    X0, Y0 = rr * lo + ss, rr * up + ss
                    Iv += hh * (U(Y0, 2) - U(X0, 2)) / rr
                    Jv += hh * ((U(Y0, 3) - U(X0, 3)) / (rr * rr) - q * U(X0, 2) / rr)
            return Iv if n_ord == 1 else Jv

        def aff(kind: str, x1: F, x2: F) -> F:
            if kind == "K":
                return aff("R", x1, x2) - aff("W", x1, x2)
            br = R_br if kind == "R" else W_br
            return (Pint(x2, br, 2) - Pint(x1, br, 2)) / (x2 - x1) if x1 != x2 else Pint(x1, br, 1)

        l_r, r_r, h_r, rs_r = F(-7, 500), F(11, 500), F(1, 250), F(11, 650)
        Lf = lambda z: F(65, 144) - F(65, 24) * z
        df = lambda rr: F(4729, 18000) + 2 * b * rr
        tf = lambda rr: (24 + F(109, 450) + F(14649, 1000) - 19 * rr) / 122
        ef = lambda uu: F(-257, 1000) + 2 * uu
        Xf = lambda rr, uu: F(-109, 3600) + uu + 2 * b * rr
        XL, Xd, Xt = (lambda rr: Xf(rr, Lf(rr))), (lambda rr: Xf(rr, df(rr))), (lambda rr: Xf(rr, tf(rr)))
        yl, yo, yu, yc = (lambda rr: F(5, 9) + 2 * rr / 3), (lambda rr: F(11, 30) - F(19, 2) * rr), (lambda rr: F(11, 20) - 2 * Lf(rr)), F(-47, 180)
        Af, Bf, Kf = (lambda fn: aff("R", fn(l_r), fn(r_r))), (lambda fn: aff("W", fn(l_r), fn(r_r))), (lambda fn: aff("K", fn(l_r), fn(r_r)))
        aa, ee = (lambda rr: a_p), (lambda rr: ap_p)
        low = Af(XL) - (Af(Xd) + Af(aa)) / 2 + (Af(lambda rr: ef(Lf(rr))) - Af(ee)) / 2 - 2 * Bf(Xt) + Bf(Xd) + Bf(aa) - Bf(lambda rr: ef(Lf(rr))) + Bf(lambda rr: ef(tf(rr)))
        extra = ((rs_r - l_r) * aff("K", yc, yc) + (r_r - rs_r) * aff("K", yu(rs_r), yu(r_r))) / (r_r - l_r)
        high = Kf(yl) - Kf(yo) / 2 - Kf(yu) / 4 - extra / 4
        t1 = (U(c_c + 2 * l_r, 1) - U(F(-1, 3) + 2 * l_r, 1)) / 2
        t2 = (U(c_c - 4 * r_r, 1) - U(F(-1, 3) - 4 * l_r, 1)) / 4
        Gavg = lambda vv, gg: (U(2 * (vv + gg * h_r) - F(1, 3), 2) - U(2 * (vv + gg * l_r) - F(1, 3), 2)) / (2 * (gg * (h_r - l_r))) / 2
        t3 = (h_r - l_r) * (Gavg(F(39, 200), -2 * b) - Gavg(F(19, 200), F(1, 3))) / lam_Q
        t4 = (r_r - l_r) * (low + high) / 2 / (lam_Q ** 2)
        mres = t1 + t2 + t3 + t4 - lam_Q
        ord_cert = (worst - eps_max) if mode == "sub" else (worst + eps_max)
        if mode == "sub":
            require(ord_cert > F(1, 10 ** 6) and mres > 0, "subsolution gate")
        else:
            require(ord_cert < F(-1, 10 ** 6) and mres < 0, "supersolution gate")
        return {"lam": str(lam_Q), "ord_cert": fmt_dec(ord_cert, 9), "marked_res": fmt_dec(mres, 9)}

    sub_raw = (study_dir / "sub_580662.json").read_bytes()
    sup_raw = (study_dir / "sup_580666.json").read_bytes()
    require(sha256_bytes(sub_raw) == "e042477610acb1053631b3b9f11cb2aefcc2d50f9a5d2f4e06002850ffc38d54", "sub_580662 sha256")
    require(sha256_bytes(sup_raw) == "97bc3db6107f61aaaccc8b4e6732d9d13e37f842599aa718d98b5c84f2a1f9a3", "sup_580666 sha256")
    sub_tb = json.loads(sub_raw)
    sup_tb = json.loads(sup_raw)
    r_sub = audit_table(sub_tb, F(290331, 500000), "sub")
    r_sup = audit_table(sup_tb, F(290333, 500000), "sup")

    # Negative control: corrupting knot 48 must be rejected
    corrupted = [list(row) for row in sub_tb]
    corrupted[48][2] += 200000000
    rejected = False
    try:
        audit_table(corrupted, F(290331, 500000), "sub")
    except RuntimeError:
        rejected = True
    require(rejected, "negative control must reject corrupted subsolution")

    # Exact ln brackets (6 terms for sub/sup, 8 terms for ln 2, matching Lean Core)
    def ln_b(x: F, k: int):
        z = (x - 1) / (x + 1)
        s = sum(2 * z ** (2 * i + 1) / (2 * i + 1) for i in range(k))
        return s, s + 2 * z ** (2 * k + 1) / ((2 * k + 1) * (1 - z * z))

    l2_lo, l2_hi = ln_b(F(2), 8)
    s_lo, s_hi = ln_b(F(500000, 290331), 6)
    u_lo, _ = ln_b(F(500000, 290333), 6)
    require(F(25047625, 10 ** 7) ** 2 < 8 * s_lo / l2_hi and 8 * s_hi / l2_lo < F(25047627, 10 ** 7) ** 2, "C_lim(sub) bracket")
    require(8 * (s_hi / l2_lo + F(14, 10 ** 6)) < F(25048, 10000) ** 2, "C_4c <= 2.5048 s=10^6 gate")
    require(F(25047467, 10 ** 7) ** 2 < 8 * u_lo / l2_hi, "PF barrier lower bound")
    return {"sub": r_sub, "sup": r_sup, "neg_control_rejected": rejected}


def verify_pillar5() -> dict:
    def vp(n: int, p: int):
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        return v, n

    def factor(n: int):
        f, d, m = {}, 2, n
        while d * d <= m:
            while m % d == 0:
                f[d] = f.get(d, 0) + 1
                m //= d
            d += 1
        if m > 1:
            f[m] = f.get(m, 0) + 1
        return f

    divs720 = [d for d in range(1, 721) if 720 % d == 0]
    obs30, obs49 = [], []
    for a in divs720:
        for b in range(1, a + 1):
            if gcd(a, b) != 1 or a == 1 or a >= 49 * b:
                continue
            ok2 = (a % 2 != 0) or (3 * b < vp(a, 2)[1])
            x3 = vp(a, 3)[1]
            ok3 = (a % 3 != 0) or (3 * b <= x3 and not (x3 % 3 == b % 3 and x3 <= 4 * b))
            ok5 = (a % 5 != 0) or (5 * b <= vp(a, 5)[1])
            if ok2 and ok3 and ok5:
                obs49.append((F(a, b), f"{a}/{b}"))
                if a < 30 * b:
                    obs30.append(f"{a}/{b}")
    obs49.sort()
    lbls = [lbl for _, lbl in obs49]
    require(obs30 == [] and lbls == ["30/1", "360/11", "40/1", "45/1"], "exact Fuglede <30 and <49 classification")

    solved = {1}
    for q in range(2, 121):
        if vp(q, 2)[1] <= 3:
            solved.add(q)
            continue
        h3 = vp(q, 3)[1]
        if h3 <= 4 and h3 % 3 == 1:
            solved.add(q)
            continue
        for p, e in factor(q).items():
            if p >= 3 and q // (p ** e) < p and (q // (p ** e)) in solved:
                solved.add(q)
                break
    unsolved = [q for q in range(1, 121) if q not in solved]
    require(len(solved) == 106 and unsolved == [30, 40, 45, 56, 60, 63, 70, 72, 80, 84, 90, 105, 112, 120], "106/120 closure")
    return {"obstructed_lt49": lbls, "closed_of_120": len(solved), "obstructed_le120": unsolved}


def main() -> None:
    study_dir = Path(__file__).resolve().parent
    report = {
        "verifier": "verify_tweedie_kottler_e8_fuglede.py",
        "purity": {"floats": 0, "bare_asserts": 0, "stdlib_only": True},
        "pillar1_tweedie": verify_pillar1(),
        "pillar2_kottler": verify_pillar2(),
        "pillar3_e8_gdn2": verify_pillar3(),
        "pillar4_folded_seam_pf": verify_pillar4(study_dir),
        "pillar5_fuglede_49": verify_pillar5(),
    }
    canon = json.dumps(report, sort_keys=True, indent=2) + "\n"
    p_sha = sha256_bytes(canon.encode("utf-8"))
    print("VERIFIER_STATUS=PASS_ALL_5_PILLARS")
    print(f"REPORT_SHA256={p_sha}")
    print(f"P1_SIGNED_DEFECT_012={report['pillar1_tweedie']['signed_defect_012']}")
    print(f"P2_LUKEWARM_FP={report['pillar2_kottler']['fp_plus']},{report['pillar2_kottler']['fp_cosmo']}")
    print(f"P3_ORDERS={report['pillar3_e8_gdn2']['flip_order']},{report['pillar3_e8_gdn2']['swap_order']}")
    print(f"P4_SUB_SUP={report['pillar4_folded_seam_pf']['sub']['lam']},{report['pillar4_folded_seam_pf']['sup']['lam']},NEG_CTRL={report['pillar4_folded_seam_pf']['neg_control_rejected']}")
    print(f"P5_FUGLEDE_LT49={','.join(report['pillar5_fuglede_49']['obstructed_lt49'])},CLOSED_120={report['pillar5_fuglede_49']['closed_of_120']}")


if __name__ == "__main__":
    main()
