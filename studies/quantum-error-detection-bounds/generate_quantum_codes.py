"""Rebuild all certificates from compact search seeds, using exact arithmetic.

The integer seeds approximate Young weights and tangent locations from
a constrained search. They carry no authority in the checker.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
import runpy

ROOT = Path(__file__).resolve().parent
V = runpy.run_path(str(ROOT / "verify_quantum_codes.py"))
# One-millionth units for r, p-r, lambda*r/sigma, x/b and L0.
SEEDS = {
    9:  (145388, 97931, 538418, 749430, 383091),
    13: (65426, 228321, 366340, 802829, 485900),
    15: (86563, 417037, 240551, 807188, 479412),
    17: (91100, 526358, 204847, 809135, 499436),
    19: (89396, 609257, 186186, 813899, 522957),
    21: (78696, 703420, 168488, 820325, 542864),
    23: (77709, 783542, 156454, 824351, 560968),
    25: (76652, 860513, 146573, 828298, 577265),
}


def root(x, precision=10**8):
    return F(isqrt(x.numerator*precision**2 // x.denominator), precision)


def weights(target):
    method, n, K, d, q = target
    if method == "swap":
        return {"weight": F(1)}
    if method == "linear":
        # Recovered from the support of the HiGHS feasibility dual.
        v = (3, 1, 14) if n == 5 else (9, 1, 1, 50)
        den = 16 if n == 5 else 384
        return {"reverse"+str(i): F(x, den) for i, x in enumerate(v[:-1])} | {
            "spin": F(v[-1], den)}
    N = n-1
    a = dict(spin=F(2*(N-1)), energy=F(6*N), edge=F(7*N))
    for i in range(1, N+1):
        f = (-1)**i*(3*N-4*i)+N
        a["price"+str(i)] = F(f*f, 6*N-f if i % 2 else 7*N)
    if method == "shell":
        return a
    b, psi, h, g, _ = V["shell"](n, K, d, q, a)
    t, c = (N-1)*h-N, N-2
    r, step, fraction, share, L0 = [F(x, 10**6) for x in SEEDS[n]]
    p = r+step
    x = share*b
    C2, D2, _ = V["locality"](n)
    u = root(F(t-F(b, 8), c))
    v, w = root(F(C2*(t-F(x, 8)), c)), root(F(D2*x, psi[4]))
    rho = F(N-4, 8)
    sigma = F(3, 8) if n == 9 else F(2, 7) if n == 13 else F(1, 4) if n <= 19 else F(2, 9)
    l = F(sigma*fraction, r)
    M = 2*c*u+2*p*L0-2*(p+r)*h-F(h, l*g)
    slope = F(D2, 2*w*psi[4])-F(C2, 16*c*v)
    mu = max(F(sigma, r), F(rho, p)+M*slope)
    a.update({"even": rho, "odd": sigma, "root": u, "cubic": v, "quartic": w,
              "p": p, "r": r, "lambda": l, "tangent": L0, "budget": mu})
    return a


def pair(x):
    return [x.numerator, x.denominator]


def build(name, target):
    dual = weights(target)
    gap, grams = V["prove"](target, dual)
    doc = {"schema": "QEC-v1", "method": target[0], "theorem": V["header"](target),
           "U": pair(target[2]-1), "gap": pair(gap),
           "dual": {k: pair(x) for k, x in dual.items()},
           "blocks": [{"index": i, "gram": [[pair(x) for x in row] for row in block]}
                      for i, block in enumerate(grams)]}
    raw = (json.dumps(doc, sort_keys=True, separators=(",", ":"))+"\n").encode()
    V["verify"](name, raw)
    return raw


if __name__ == "__main__":
    data = {name: build(name, target) for name, target in V["TARGETS"].items()}
    out = ROOT / "certificates"
    out.mkdir(exist_ok=True)
    for name, raw in data.items():
        (out / (name+".json")).write_bytes(raw)
    print("Generated and checked", len(data), "certificates")
