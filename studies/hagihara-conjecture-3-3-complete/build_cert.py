#!/usr/bin/env python3
"""build_cert.py -- UNTRUSTED builder of cert/conj33_certificate.json (provenance only).

Hand-derived claims (series coefficients, K-transform, gaps, witness data) are written out
literally below; Laurent coefficient lists and orbit sign-change lists are computed with
helper routines.  verify_conj33_complete.py recomputes everything independently of this file's
correctness.
"""
import importlib.util
import json
import os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("v", os.path.join(HERE, "verify_conj33_complete.py"))
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)


def r(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def T(c, *vs):
    """term: coefficient and (name, exp) pairs"""
    return [r(c), [[n, e] for n, e in sorted(vs)]]


def up(coeffs):  # univariate poly low -> high
    return [r(c) for c in coeffs]


def RF(num, den):
    return {"num": up(num), "den": up(den)}


# (x+1)^2 = 1 + 2x + x^2 ; (x+1)^3 = 1 + 3x + 3x^2 + x^3
X1, X2, X3 = [1, 1], [1, 2, 1], [1, 3, 3, 1]


def mulp(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += F(x) * F(y)
    return out


def addp(a, b):
    n = max(len(a), len(b))
    return [(F(a[i]) if i < len(a) else 0) + (F(b[i]) if i < len(b) else 0) for i in range(n)]


def sc(a, c):
    return [F(x) * F(c) for x in a]


def combo(const, terms, den):
    """const + sum c_i/(den_i) written over common denominator den (terms: (c, factor) with den = factor*rest)"""
    num = sc(den, const)
    for c, rest in terms:
        num = addp(num, sc(rest, c))
    while len(num) > 1 and num[-1] == 0:
        num.pop()
    return num


WIT = []


def wit(wid, case, verdict, order, regime, s, Pn, Pd, Qn, Qd, data):
    Prf = (V.u_trim(Pn), V.u_trim(Pd))
    Qrf = (V.u_trim(Qn), V.u_trim(Qd))
    pl, ql = V.laurent_inf(Prf, 4), V.laurent_inf(Qrf, 4)
    ptop, plst = V.laur_list(pl, 4)
    qtop, qlst = V.laur_list(ql, 4)
    WIT.append({"id": wid, "case": case, "verdict": verdict, "order": order, "regime": regime,
                "s": s, "P": RF(V.u_trim(Pn), V.u_trim(Pd)), "Q": RF(V.u_trim(Qn), V.u_trim(Qd)),
                "plaurent": {"top": ptop, "coeffs": [r(v) for v in plst]},
                "qlaurent": {"top": qtop, "coeffs": [r(v) for v in qlst]},
                "data": data})


third = F(-1, 3)
# W1: P = -1/3 + 1/(9(x+1)^2) ; Q = 1/27 - 1/(27(x+1)^2) - 1/(9(x+1)^3)
P_W1 = (combo(third, [(F(1, 9), [1])], X2), X2)
Q_W1 = (combo(F(1, 27), [(F(-1, 27), X1), (F(-1, 9), [1])], X3), X3)
wit("W1", "II-3", "fails", -3, "euler3", None, *P_W1, *Q_W1,
    {"s": "2", "alpha3": "-3", "C": "-2", "disc": "-76", "Phi": ["3", "1", "-3", "1"]})
Q_W1c = (combo(F(1, 27), [(F(-1, 27), X1), (F(1, 9), [1])], X3), X3)
wit("W1c", "II-3", "holds", None, "hold3", None, *P_W1, *Q_W1c, {"alpha3": "3", "C": "4"})
P_W2 = (combo(third, [(F(-1, 9), [1])], X2), X2)
Q_W2 = (combo(F(1, 27), [(F(1, 27), [1])], X2), X2)
wit("W2", "II-3", "fails", -3, "euler3", None, *P_W2, *Q_W2,
    {"s": "0", "alpha3": "0", "C": "-1", "disc": "-27", "Phi": ["0", "3", "-3", "1"]})
Q_W2c = (combo(F(1, 27), [(F(1, 27), X1), (F(2, 27), [1])], X3), X3)
wit("W2c", "II-3", "holds", None, "hold3", None, *P_W2, *Q_W2c, {"alpha3": "2", "C": "1"})
P_W3 = (combo(third, [(F(-1, 18), [1])], X2), X2)
Q_W3 = (combo(F(1, 27), [(F(1, 54), [1])], X2), X2)
wit("W3", "II-3", "fails", -3, "euler3", None, *P_W3, *Q_W3,
    {"s": "1/2", "alpha3": "0", "C": "-1/2", "disc": "-25/4", "Phi": ["0", "5/2", "-3", "1"]})
Q_W4 = (combo(F(1, 27), [(F(-1, 54), [1])], X2), X2)
wit("W4", "II-3", "fails", -2, "cube", None, *P_W3, *Q_W4,
    {"e": -2, "QmR_lead": "-1/27", "A_lead": "-1", "B_lead": "-1/2", "B_order": -2})
Q_W5 = (combo(F(1, 27), [(F(-1, 54), [1])], X1), X1)
wit("W5", "II-3", "fails", -1, "cube", None, *P_W3, *Q_W5,
    {"e": -1, "QmR_lead": "-1/54", "A_lead": "-1/2", "B_lead": "-1/2", "B_order": -2})
wit("W6", "II-3", "fails", 0, "poinc", None, *P_W3, [F(1, 54)], [1],
    {"q0": "1/54", "r0": "1/27", "chi_m_p0": "1/54"})
Q_W7 = (combo(F(25, 864), [(F(-1, 64), [1])], X2), X2)
wit("W7", "II-1", "fails", -2, "ii1e", "1/4", [F(-5, 16)], [1], *Q_W7,
    {"a": "5/12", "k": "3/5", "r0": "25/864", "b": "25/2304", "q2_plus_b": "-11/2304",
     "alpha2": "-27/125", "beta1": "0", "disc": "-99/625"})
Q_W8 = (combo(F(-4, 27), [(F(-1), [1])], X1), X1)
wit("W8", "II-1", "fails", -1, "ii1r", "1", [1], X1, *Q_W8,
    {"a": "2/3", "k": "3/2", "r0": "-4/27", "alpha1": "-9/8", "kappa": "9/8"})
P_W9 = (combo(F(1), [(F(-3), [1])], X1), X1)
Q_W9 = (combo(F(-1), [(F(3), X1), (F(-1), [1])], X2), X2)
wit("W9", "II-1", "fails", -2, "ii1e", "2", *P_W9, *Q_W9,
    {"a": "1", "k": "2", "r0": "-1", "b": "25/8", "q2_plus_b": "-7/8", "alpha2": "-1", "beta1": "-3",
     "disc": "-7", "gap": "3/4"})
Q_W10 = (combo(F(-1), [(F(5, 2), [1])], X1), X1)
wit("W10", "II-1", "fails", -1, "ii1r", "2", *P_W9, *Q_W10,
    {"a": "1", "k": "2", "r0": "-1", "alpha1": "-1/2", "kappa": "1/2", "gap": "13/16"})
wit("W11", "II-2", "fails", -1, "cube", None, [2, -1], [3, 3], [-53, 2], [27, 54],
    {"e": -1, "QmR_lead": "-2/3", "A_lead": "-18", "B_lead": "9", "B_order": -1})
wit("W12", "II-3", "fails", 1, "qinf", None, [third], [1], [-1, -1], [1], {"N": 4, "L": 5})
wit("W13", "II-1", "fails", 0, "poinc", "2", *P_W9, [-2], [1], {"q0": "-2", "r0": "-1", "chi_m_p0": "1"})
# W14 (exact boundary control): y = x+3, P = -1/3 + 2/(9y^2), Q = 1/27 - 2/(27y^2) - 4/(27y^3);
# s = 3 (t = 1), C = -2 = -2t^3, q3 + c = 0: Q - R_P = O(x^-4), so Q >=_4 R_P holds (sharp boundary).
Y1, Y2, Y3 = [3, 1], [9, 6, 1], [27, 27, 9, 1]
P_W14 = (combo(third, [(F(2, 9), [1])], Y2), Y2)
Q_W14 = (combo(F(1, 27), [(F(-2, 27), Y1), (F(-4, 27), [1])], Y3), Y3)
wit("W14", "II-3", "holds", None, "hold3", None, *P_W14, *Q_W14, {"alpha3": "-4", "C": "-2"})

# ---------------------------------------------------------------- series claims (R8)
k3 = ("k", -3)
SER = [
    ("euler", 0, 0, 5, [(0, [T(1)])]), ("euler", 0, 1, 5, [(0, [T(1)])]),
    ("euler", 0, 2, 2, [(1, [T(1, ("b1", 1), k3)])]),
    ("euler", 1, 0, 3, [(2, [T(1, ("a2", 1), ("k", -1))])]),
    ("euler", 1, 1, 2, [(0, [T(1)]), (1, [T(1, ("b1", 1), ("k", -1))])]),
    ("euler", 1, 2, 2, []), ("euler", 2, 0, 3, []),
    ("euler", 2, 1, 2, [(1, [T(1, ("b1", 1))])]),
    ("euler", 2, 2, 2, [(0, [T(1), T(-1, ("k", 1))]), (1, [T(-1, ("b1", 1), ("k", -1))])]),
    ("sqrt", 0, 0, 9, [(0, [T(1)])]), ("sqrt", 0, 1, 9, [(0, [T(1)])]),
    ("sqrt", 0, 2, 2, []), ("sqrt", 1, 2, 4, []), ("sqrt", 2, 0, 4, []), ("sqrt", 2, 1, 2, []),
    ("sqrt", 1, 0, 4, [(2, [T(1, ("a1", 1), ("k", -1))])]),
    ("sqrt", 1, 1, 4, [(0, [T(1)]), (2, [T(1, ("b1", 1), ("k", -1)), T(-1, ("a1", 1), ("k", -2))])]),
    ("sqrt", 2, 2, 4, [(0, [T(1), T(-1, ("k", 1))]), (2, [T(1, ("a1", 1), ("k", -2)), T(-1, ("b1", 1), ("k", -1))])]),
]
series_claims = [{"id": "%s_N%d%d" % (g, i, j), "regime": g, "entry": [i, j], "upto": u,
                  "coeffs": [[p, poly] for p, poly in co]} for g, i, j, u, co in SER]
cK = [T(F(1, 2)), T(1, ("b1", 1), ("k", -1)), T(1, ("eta", 2), ("k", -1))]
cK2 = [T(F(1, 4)), T(F(1, 2), ("b1", 1), ("k", -1)), T(F(1, 2), ("eta", 2), ("k", -1))]
k_transform = {"c": cK, "upto": 3,
               "Z": [[[[0, [T(1)]], [2, cK2]], [[1, [T(1, ("eta", 1))]]]],
                     [[[1, [T(-1, ("eta", 1))]]], [[0, [T(1)]], [2, cK2]]]]}
gaps = {"euler_slow": [T(F(1, 2)), T(F(1, 4), ("b1", 1))],
        "euler_fast": [T(F(1, 2)), T(F(1, 2), ("b1", 1))],
        "euler_gap": [T(F(-1, 4), ("b1", 1))],
        "sqrt_slow": [T(F(1, 4)), T(F(1, 4), ("b1", 1)), T(F(3, 4), ("eta", 2))],
        "sqrt_fast": [T(F(1, 4)), T(F(1, 2), ("b1", 1)), T(F(1, 2), ("eta", 2))],
        "sqrt_gap": [T(F(-1, 4), ("b1", 1)), T(F(1, 4), ("eta", 2))]}

# ---------------------------------------------------------------- orbits (computed)
ORB = []
rfs = {w["id"]: ((V.u_trim([F(x) for x in w["P"]["num"]]), V.u_trim([F(x) for x in w["P"]["den"]])),
                 (V.u_trim([F(x) for x in w["Q"]["num"]]), V.u_trim([F(x) for x in w["Q"]["den"]])))
       for w in WIT}
for oid, wid, init in (("O1", "W4", [1, 1, 1]), ("O2", "W8", [1, 1, 1]), ("O3", "W10", [1, 1, 1]),
                       ("O4", "W5", [1, 2, 3])):
    nmax = V.PROTO["orbit_nmax"]
    f = V.orbit(*rfs[wid], [F(v) for v in init], nmax)
    ORB.append({"id": oid, "witness": wid, "init": [r(v) for v in init], "nmax": nmax,
                "sign_changes": [n for n in range(1, nmax) if f[n - 1] * f[n] < 0],
                "zeros": [n for n in range(nmax) if f[n] == 0], "casoratian_checked": nmax})

cert = {"format": V.FORMAT, "manifest": V.MANIFEST, "statements": V.STATEMENTS, "protocol": V.PROTO,
        "series_claims": series_claims, "k_transform": k_transform, "gaps": gaps,
        "witnesses": WIT, "orbits": ORB}
os.makedirs(os.path.join(HERE, "cert"), exist_ok=True)
with open(os.path.join(HERE, "cert", "conj33_certificate.json"), "w", encoding="utf-8") as fh:
    fh.write(json.dumps(cert, indent=1, sort_keys=True, ensure_ascii=True) + "\n")
print("wrote cert with %d witnesses, %d series claims, %d orbits" % (len(WIT), len(series_claims), len(ORB)))
