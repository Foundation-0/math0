#!/usr/bin/env python3
"""UNTRUSTED builder for cert/wave2_certificate.json (provenance only).

Everything emitted here is re-derived from scratch by verify_wave2_exact.py and
independent_recheck.py.  Pure stdlib, exact Fractions.
"""
from fractions import Fraction as Fr
import json
import sys

# ---------------------------------------------------------------- polynomials
def padd(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, Fr(0)) + v
        if r[k] == 0:
            del r[k]
    return r


def pmul(a, b):
    r = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            r[k] = r.get(k, Fr(0)) + v1 * v2
            if r[k] == 0:
                del r[k]
    return r


def pconst(c, nv):
    return {} if c == 0 else {(0,) * nv: Fr(c)}


def pvar(i, nv):
    e = [0] * nv
    e[i] = 1
    return {tuple(e): Fr(1)}


def psc(a, c):
    return {k: v * c for k, v in a.items()} if c != 0 else {}


def rs(q):
    q = Fr(q)
    return str(q.numerator) if q.denominator == 1 else "%d/%d" % (q.numerator, q.denominator)


def enc(vars_, p):
    terms = sorted(p.items(), key=lambda kv: kv[0], reverse=True)
    return {"vars": list(vars_), "terms": [[list(k), rs(v)] for k, v in terms]}


def lin(nv, const, coeffs):
    """const + sum coeffs[i]*var_i"""
    r = pconst(const, nv)
    for i, c in coeffs.items():
        r = padd(r, psc(pvar(i, nv), Fr(c)))
    return r


# ---------------------------------------------------------------- operator
OPV = ["P", "Q"]
A = lin(2, 2, {0: 9, 1: 27})
B = lin(2, 3, {0: 9})
APB = lin(2, 1, {1: -27})          # a_n + b_n = 1 - 27 Q(n)

# ---------------------------------------------------------------- lemma B
KV = ["n", "k", "a", "b"]
n_, k_, a_, b_ = (pvar(i, 4) for i in range(4))
nm1k = padd(padd(n_, psc(k_, -1)), pconst(-1, 4))   # n-1-k
nm2k = padd(nm1k, pconst(-1, 4))                     # n-2-k
KAPPA = padd(pmul(nm1k, b_), psc(pmul(a_, pmul(nm2k, nm1k)), Fr(-1, 2)))

PV = ["n", "n1", "g1", "D1", "V1"]
n2, n12, g12, D12, V12 = (pvar(i, 5) for i in range(5))
dn = padd(n2, psc(n12, -1))
PPOLY = padd(padd(g12, pmul(dn, D12)),
             psc(pmul(V12, pmul(dn, padd(dn, pconst(-1, 5)))), Fr(1, 2)))

# ---------------------------------------------------------------- tail identity
TV = ["n", "M"]
nT, MT = pvar(0, 2), pvar(1, 2)
MmN = padd(MT, psc(nT, -1))
CD = psc(MmN, -1)
CVp = psc(pmul(MmN, padd(MmN, pconst(1, 2))), Fr(1, 2))
WBV = ["i", "n"]
WB = padd(padd(pvar(0, 2), psc(pvar(1, 2), -1)), pconst(1, 2))
WA = psc(pmul(WB, padd(WB, pconst(1, 2))), Fr(1, 2))  # in vars [k,n]

# ---------------------------------------------------------------- sums
m1 = pvar(0, 1)
W = psc(pmul(padd(m1, pconst(1, 1)), padd(m1, pconst(2, 1))), Fr(1, 2))
F = psc(pmul(pmul(padd(m1, pconst(1, 1)), padd(m1, pconst(2, 1))), padd(m1, pconst(3, 1))), Fr(1, 6))
GAP = padd(pmul(pmul(padd(m1, pconst(1, 1)), padd(m1, pconst(2, 1))), padd(m1, pconst(3, 1))),
           psc(pmul(m1, pmul(m1, m1)), -1))
RATE = padd(psc(m1, 3), psc(pmul(m1, m1), -3))       # (1-u^3)-(1-u)^3 = 3u-3u^2

# ---------------------------------------------------------------- II-2 reduction
# vars x,p1,e : remainder numerator R with  1-27RP(x)-(9P(x-1)+3) = R / (x (x-1)^2)
I2V = ["x", "p1", "e"]
x2, p12, e2 = (pvar(i, 3) for i in range(3))
xm1 = padd(x2, pconst(-1, 3))
R2 = padd(padd(psc(pmul(p12, pmul(xm1, xm1)), 9), psc(pmul(p12, pmul(x2, xm1)), -9)),
          psc(pmul(e2, x2), -9))
DEN2 = pmul(x2, pmul(xm1, xm1))

# ---------------------------------------------------------------- II-3 reduction
# vars x,p2,p3,F,r ; P = -1/3 + p2/x^2 + p3/x^3 + F/x^4 ; c = (p2+p3)/3 + 2r/27
# claim: x^4 * (27 RP3 - 1 + 9 (P + 1/3)) = (-9 p2 - 2 r) x + 9 F
I3V = ["x", "p2", "p3", "F", "r"]
x3, p23, p33, F3, r3 = (pvar(i, 5) for i in range(5))
R3 = padd(pmul(padd(psc(p23, -9), psc(r3, -2)), x3), psc(F3, 9))
CPRIME = padd(psc(p23, 9), psc(r3, 2))            # c' = 9 p2 + 2 r

# ---------------------------------------------------------------- examples
def rat(num, den):
    return {"num": [rs(c) for c in num], "den": [rs(c) for c in den]}  # ascending coeffs


EX = [
    {
        "name": "E1",
        "role": "theorem_applies",
        "P": rat([2, -1], [3, 3]),
        "Q": rat([-53, 2], [27, 54]),
        "p1": "1",
        "b_closed": rat([9], [0, 1]),
        "a_closed": rat([-9, 36], [0, 1, 2]),
        "n_start": 1,
        "Lambda": "1",
        "K": "1",
        "cert_Lambda_a_minus_b": [rs(c) for c in [0, 1]],
        "cert_a_minus_K_over_n2": [rs(c) for c in [24, 61, 36]],
        "hagihara_II2_holds": False,
        "x_times_Q_minus_RP_limit": "-2/3",
    },
    {
        "name": "E2",
        "role": "control_hagihara_success",
        "P": rat([2, -1], [3, 3]),
        "Q": rat([-53, 18], [27, 486]),
        "p1": "1",
        "b_closed": rat([9], [0, 1]),
        "a_closed": rat([-9, -108], [0, 1, 18]),
        "n_start": 1,
        "hagihara_II2_holds": True,
        "x_times_Q_minus_RP_limit": "2/9",
    },
    {
        "name": "E3",
        "role": "trap_A_negative_but_a_negative",
        "P": rat([2, -1], [3, 3]),
        "Q": rat([-9, -7, 1], [27, 54, 27]),
        "p1": "1",
        "b_closed": rat([9], [0, 1]),
        "a_closed": rat([-9, -8], [0, 1, 2, 1]),
        "A_closed": rat([-1], [1, 2, 1]),
        "n_start": 1,
        "hagihara_II2_holds": True,
        "x_times_Q_minus_RP_limit": "0",
        "x2_times_Q_minus_RP_limit": "8/27",
    },
]


def evalrat(r, n):
    num = sum(Fr(c) * n ** i for i, c in enumerate(r["num"]))
    den = sum(Fr(c) * n ** i for i, c in enumerate(r["den"]))
    return num / den


def orbit(ex, init, N):
    f = [Fr(v) for v in init]
    for n in range(N):
        f.append(f[n + 2] + evalrat(ex["P"], n) * f[n + 1] + evalrat(ex["Q"], n) * f[n])
    return f


def sgn(v):
    return (v > 0) - (v < 0)


NMAX = 300
INITS = [[1, 1, 1], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 3], [3, -1, 2]]
orb = []
for init in INITS:
    f = orbit(EX[0], init, NMAX - 2)
    sc = [n for n in range(1, len(f)) if sgn(f[n]) != sgn(f[n - 1])]
    neg = sum(1 for v in f if v < 0)
    # V-functional on g = 3^n f
    g = [Fr(3) ** n * v for n, v in enumerate(f)]
    n1 = None
    for n in range(1, len(g) - 2):
        Vn = g[n + 2] - 2 * g[n + 1] + g[n] - evalrat(EX[0]["b_closed"], n) * g[n]
        if g[n] > 0 and Vn < 0 and all(g[j] > 0 for j in range(1, n + 1)):
            n1 = n
            break
    firstneg = None
    if n1 is not None:
        for n in range(n1, len(g)):
            if g[n] < 0:
                firstneg = n
                break
    orb.append({"init": init, "sign_change_indices": sc, "num_negative": neg,
                "first_V_negative_while_positive": n1, "first_negative_after": firstneg})

cert = {
    "schema": "candidate-wave2-cert-v1",
    "target": "Hagihara arXiv:2611.10920v2 Conjecture 3.3, case (II-2): p0=-1/3, p1>0",
    "operator": {"g_scale": 3, "A": enc(OPV, A), "B": enc(OPV, B), "a_plus_b": enc(OPV, APB)},
    "lemmaB": {"kappa": enc(KV, KAPPA), "p": enc(PV, PPOLY), "symbolic_depth": 6,
               "random_trials": 8, "random_depth": 60, "seed": 20261230},
    "tail": {"cD": enc(TV, CD), "cV": enc(TV, CVp), "wb": enc(WBV, WB), "wa": enc(["k", "n"], WA),
             "random_trials": 8, "depth": 50, "seed": 4242},
    "sums": {"w": enc(["m"], W), "F": enc(["n"], F), "doubling_gap": enc(["n"], GAP),
             "check_upto": 300, "renewal_series_depth": 40},
    "rate": {"gap_poly": enc(["u"], RATE)},
    "II2": {"remainder_num": enc(I2V, R2), "remainder_den": enc(I2V, DEN2)},
    "II3": {"remainder_x4": enc(I3V, R3), "c_prime": enc(I3V, CPRIME)},
    "examples": EX,
    "orbit": {"example": "E1", "nmax": NMAX, "runs": orb},
}

text = json.dumps(cert, indent=1, sort_keys=True, ensure_ascii=True) + "\n"
with open(sys.argv[1], "w", encoding="ascii") as fh:
    fh.write(text)
print("wrote", sys.argv[1], len(text))
for o in orb:
    print(o["init"], len(o["sign_change_indices"]), o["num_negative"],
          o["first_V_negative_while_positive"], o["first_negative_after"])
