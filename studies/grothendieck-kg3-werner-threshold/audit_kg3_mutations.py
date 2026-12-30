#!/usr/bin/env python3
"""Negative controls for verify_kg3_werner.py (standard library only).

A mutant is KILLED when the verifier's own functions raise ValueError.
Scope, stated honestly (see REPORT.md, Checks):

* The baseline functional is recomputed end-to-end by a full run of the
  verifier's own analyse() on every execution; no cached intermediate is
  read or written, so there is no cache whose provenance could be stale.
* Structure, root, degree, radii, cell, claim, enclosure, constant and
  purity mutants are decided by the verifier's own functions on the full
  certificate data (end-to-end decisions).
* Curve-validity mutants rerun curve_nodes() on the mutated curve and
  conclude() on the patched aliasing term (end-to-end decision).
* Curve-coefficient mutants are SUBSAMPLED controls, not end-to-end
  reruns: their effect is evaluated on the degrees n <= 21 only, with
  every 8th node, replacing the old pair contribution by the new one in
  the baseline functional, and the verifier's conclude() decides on the
  patched functional.  They test sensitivity of the low degrees, not
  full recomputation parity.
* The dynamic division check instruments every '/' site of the verifier
  source; path joins use Path.joinpath() in both files, so every
  remaining '/' site is a numerical division and must return a Fraction.
"""
import ast
import copy
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_kg3_werner as V

SRC = HERE.joinpath("verify_kg3_werner.py")
LOW = 21


def baseline():
    """Full end-to-end recomputation; no cache is read or written."""
    cert, _, _ = V.load(HERE.joinpath("kg3_certificate.json.gz"))
    V.structure(cert)
    return cert, list(V.analyse(cert))


NODES = {}


def nodes(c, N):
    key = json.dumps(c, sort_keys=True)
    if key not in NODES:
        NODES[key] = V.curve_nodes(c["coef"], c["M"], Q(*c["eta"]), N)
    return NODES[key]


def low_lambda(w, C, N):
    """w * mean of P_n(x.y) dx.dy, n = 1,3,..,LOW, units 2^-(UNIT+F)."""
    (P1, D1), (P2, D2) = [(n[0][::8], n[1][::8]) for n in (nodes(c, N) for c in C)]
    out = [0] * ((LOW + 1) // 2)
    for (a, b, c), (d, e, f) in zip(P1, D1):
        for (x, y, z), (p, q, r) in zip(P2, D2):
            t = (a * x + b * y + c * z) >> 60
            g = (d * p + e * q + f * r) >> 52
            u, v = 1 << 60, t
            out[0] += g * v >> 60
            for n in range(2, LOW + 1):
                u, v = v, ((2 * n - 1) * (t * v >> 60) - (n - 1) * u) // n
                if n % 2:
                    out[n // 2] += g * v >> 60
    sh = V.UNIT + V.F - 60 - V.WB
    return [(x * w << sh) // (len(P1) * len(P2)) for x in out]


def main():
    cert, data = baseline()
    N = cert["N"]
    v0 = V.conclude(cert, *data)[0]
    print("baseline accepted, v_c lower bound", V.dec_down(v0, 15))
    killed, alive, groups = 0, [], {}

    def trial(group, name, fn):
        nonlocal killed
        g = groups.setdefault(group, [0, 0])
        g[0] += 1
        try:
            fn()
        except ValueError:
            killed += 1
            g[1] += 1
            return
        alive.append((group, name))

    def cert_mut(group, name, change, stage):
        c = copy.deepcopy(cert)
        change(c)
        trial(group, name, lambda: stage(c))

    concl = lambda c: V.conclude(c, *data)

    # 1. structure and mixture weights
    def setw(i, x):
        return lambda c: c["pairs"][i].__setitem__(0, x)
    for i in (0, 7, 45):
        w = cert["pairs"][i][0]
        for x in (w + 1, w - 1, 0, -w, 2 * w):
            cert_mut("weights", "pair %d weight %d" % (i, x), setw(i, x), V.structure)
    cert_mut("weights", "drop pair", lambda c: c["pairs"].pop(), V.structure)
    cert_mut("weights", "duplicate pair", lambda c: c["pairs"].append(c["pairs"][0]), V.structure)
    cert_mut("structure", "missing key", lambda c: c.pop("radii"), V.structure)
    cert_mut("structure", "extra key", lambda c: c.update(x=1), V.structure)
    cert_mut("structure", "inexact coefficient", lambda c: c["pairs"][0][1][0]["coef"][0].__setitem__(0, 1 + 1j), V.structure)

    # 2. Legendre root, degree
    q = Q(*cert["root"])
    for k in (39, 36, 30, 24, 20, 12):
        cert_mut("root", "root + 2^-%d" % k, lambda c, k=k: c.update(root=[(q + Q(1, 2**k)).numerator, (q + Q(1, 2**k)).denominator]), concl)
    for x in ([1, 1], [0, 1], [-1, 2], [3, 2], [9, 10]):
        cert_mut("root", "root %s" % x, lambda c, x=x: c.update(root=x), concl)
    for dm in (-1, 1, -100, 100):
        cert_mut("degree", "m %+d" % dm, lambda c, dm=dm: c.update(m=c["m"] + dm), concl)
        cert_mut("degree", "N %+d" % (2 * dm), lambda c, dm=dm: c.update(N=c["N"] + 2 * dm), concl)
    cert_mut("degree", "m-1 with N-2", lambda c: c.update(m=c["m"] - 1, N=c["N"] - 2), concl)

    # 3. Taylor radii and cells
    bounds = lambda c: V.cell_bounds(c["cells"], N)
    def with_bounds(c):
        w, r = V.cell_bounds(c["cells"], N)
        V.conclude(c, *data[:6], w, r)
    for l in range(3):
        for a, b in ((1, 2**40), (1, 1)):
            cert_mut("radii", "level %d radius %d/%d" % (l, a, b), lambda c, l=l, a=a, b=b: c["radii"].__setitem__(l, [a, b]), concl)
    n = len(cert["cells"])
    for i in (0, 400, 870, n - 1):
        cert_mut("cells", "drop %d" % i, lambda c, i=i: c["cells"].pop(i), bounds)
        cert_mut("cells", "shift lower end %d" % i, lambda c, i=i: c["cells"][i].__setitem__(1, c["cells"][i][1] + 1), bounds)
        cert_mut("cells", "shift upper end %d" % i, lambda c, i=i: c["cells"][i].__setitem__(2, c["cells"][i][2] + 1), bounds)
        cert_mut("cells", "radius below cell %d" % i, lambda c, i=i: c["cells"][i].__setitem__(3, 1000), bounds)
    def merge(i, k):
        def f(c):
            c["cells"][i][2] = c["cells"][i + k - 1][2]
            del c["cells"][i + 1:i + k]
        return f
    for i, k in ((5, 3), (400, 4), (800, 6), (900, 4)):
        cert_mut("cells", "merge %d cells at %d" % (k, i), merge(i, k), with_bounds)

    # 4. claimed value and recorded thresholds
    cl = Q(*cert["v_cert"])
    for x in (v0 + Q(1, 10**15), cl + Q(1, 10**8), cl + Q(1, 10**6), Q(692, 1000), Q(1), V.RECORD_V, V.RECORD_V - Q(1, 10**12), Q(1, 2), -cl, 1 / cl):
        cert_mut("claim", "claim %s" % V.dec_down(x, 15), lambda c, x=x: c.update(v_cert=[x.numerator, x.denominator]), concl)

    # 5. enclosures handed to the final inequality
    one = 1 << (V.UNIT + V.F)
    def data_mut(name, change):
        d = copy.deepcopy(data)
        change(d)
        trial("enclosures", name, lambda: V.conclude(cert, *d))
    def lam(k, dx):
        return lambda d: d[0].__setitem__(k, d[0][k] + dx)
    data_mut("Lambda_1 - 1e-6", lam(0, -one // 10**6))
    data_mut("Lambda_1 sign", lambda d: d[0].__setitem__(0, -d[0][0]))
    for k in (1, 2, 3, 10, 50, 200, 800, 1700):
        data_mut("Lambda_%d + 1e-3" % (2 * k + 1), lam(k, one // 1000))
        data_mut("Lambda_%d - 1e-3" % (2 * k + 1), lam(k, -one // 1000))
    data_mut("drop top degree", lambda d: d[0].pop())
    data_mut("shift degrees", lambda d: d[0].insert(0, 0))
    data_mut("aliasing error 1e-6", lambda d: d.__setitem__(1, Q(1, 10**6)))
    data_mut("mass 3", lambda d: d.__setitem__(2, Q(3)))
    data_mut("end mass x 10^4", lambda d: d.__setitem__(4, d[4] * 10**5))
    data_mut("product count x 10^3", lambda d: d.__setitem__(5, d[5] * 1000))
    data_mut("coarse remainder 1e-6", lambda d: d.__setitem__(6, [Q(1, 10**6)] * 3))
    data_mut("rounding constant 1e6", lambda d: d.__setitem__(7, Q(10**6)))

    # 6. constants of the program
    def const(name, value, fn):
        old = getattr(V, name)
        setattr(V, name, value)
        trial("constants", "%s = %s" % (name, value), fn)
        setattr(V, name, old)
    const("KRIVINE", Q(17, 10), V.check_krivine)
    const("KRIVINE", Q(1782, 1000), V.check_krivine)
    const("PI_HI", V.PI_LO, V.check_pi)
    const("PI_LO", V.PI_HI, V.check_pi)
    const("PI_HI", Q(22, 7) - Q(1, 100), V.check_pi)
    const("T_ERR", Q(1, 2**30), lambda: concl(cert))
    const("KRIVINE", Q(1000), lambda: concl(cert))

    # 7. arithmetic purity
    class Fake:
        def __init__(self, t):
            self.t = t

        def read_text(self):
            return self.t
    src = SRC.read_text()
    for extra in ("x = 0.5\n", "x = 1e-9\n", "assert 1\n", "x = float(1)\n", "import numpy\n", "from numpy import pi\n", "x = 2j\n", "import random\n"):
        trial("purity", extra.strip(), lambda extra=extra: V.purity(Fake(src + extra)))

    # 8. curves: validity and strip
    p0 = min(range(len(cert["pairs"])), key=lambda i: cert["pairs"][i][1][0]["M"] * cert["pairs"][i][1][1]["M"])
    big = 1 << V.CB
    def curve_mut(name, change, k=0):
        c = copy.deepcopy(cert["pairs"][p0][1][k])
        change(c)
        def run():
            n = V.curve_nodes(c["coef"], c["M"], Q(*c["eta"]), N)
            V.conclude(cert, data[0], data[1] + n[3], *data[2:])
        trial("curve validity", name, run)
    curve_mut("winding three times", lambda c: (c["coef"][0].__setitem__(2, 2 * big), c["coef"][1].__setitem__(3, 2 * big)))
    curve_mut("reversed longitude", lambda c: c["coef"].__setitem__(1, [-x for x in c["coef"][1]]))
    curve_mut("no first coordinate", lambda c: c["coef"].__setitem__(0, [0] * len(c["coef"][0])))
    curve_mut("large high mode", lambda c: c["coef"][0].__setitem__(-1, big // 100))
    curve_mut("ragged coefficients", lambda c: c["coef"][2].pop())
    curve_mut("two coordinates", lambda c: c["coef"].pop())
    curve_mut("strip x 10", lambda c: c["eta"].__setitem__(0, 10 * c["eta"][0]))
    curve_mut("strip / 10", lambda c: c["eta"].__setitem__(0, c["eta"][0] // 10))
    curve_mut("odd node count", lambda c: c.update(M=c["M"] + 1))
    curve_mut("half the nodes", lambda c: c.update(M=c["M"] // 2))
    curve_mut("three quarters of the nodes", lambda c: c.update(M=c["M"] * 3 // 4))

    # 9. curve coefficients, through the low degrees
    w, C = cert["pairs"][p0]
    old = low_lambda(w, C, N)
    dev = max(abs(a - b) for a, b in zip(old, low_lambda(w, C, N)))
    if dev:
        raise ValueError("low-degree evaluation is not reproducible")
    def coef_mut(name, k, change, group="curve coefficients"):
        cc = copy.deepcopy(C)
        change(cc[k]["coef"])
        def run():
            d = copy.deepcopy(data)
            for i, (a, b) in enumerate(zip(old, low_lambda(w, cc, N))):
                d[0][i] += b - a
            V.conclude(cert, *d)
        trial(group, name, run)
    for k in (0, 1):
        for e, i in ((2, 0), (2, 1), (2, 2), (2, 3), (2, 6), (0, 2), (1, 3)):
            coef_mut("curve %d coefficient (%d,%d) + 1/50" % (k, e, i), k, lambda c, e=e, i=i: c[e].__setitem__(i, c[e][i] + big // 50))
        coef_mut("curve %d sign of the third coordinate" % k, k, lambda c: c.__setitem__(2, [-x for x in c[2]]))
        coef_mut("curve %d flattened" % k, k, lambda c: c.__setitem__(2, [0] * len(c[2])))
        coef_mut("curve %d scaled third coordinate" % k, k, lambda c: c.__setitem__(2, [x * 11 // 10 for x in c[2]]))

    for g, (a, b) in groups.items():
        print("%-20s %3d mutants %3d killed" % (g, a, b))
    print("total", sum(a for a, _ in groups.values()), "killed", killed, "survivors", len(alive))
    for a in alive:
        print("SURVIVOR", a)

    # 10. dynamic check: every executed division returns a Fraction
    seen = {}

    class T(ast.NodeTransformer):
        def visit_BinOp(self, x):
            self.generic_visit(x)
            if isinstance(x.op, ast.Div):
                return ast.copy_location(ast.Call(ast.Name("_div", ast.Load()), [ast.Constant("%d:%d" % (x.lineno, x.col_offset)), x.left, x.right], []), x)
            return x

    def _div(site, a, b):
        r = a / b
        V.need(type(r) is Q, "division at %s is not a Fraction" % site)
        seen[site] = seen.get(site, 0) + 1
        return r
    ns = {"__name__": "instrumented", "_div": _div}
    exec(compile(ast.fix_missing_locations(T().visit(ast.parse(src))), "instrumented", "exec"), ns)
    ns["check_pi"]()
    ns["check_krivine"]()
    c = C[0]
    ns["curve_nodes"](c["coef"], c["M"], Q(*c["eta"]), N)
    ns["cell_bounds"](cert["cells"], N)
    v = ns["conclude"](cert, *data)[0]
    V.need(v == v0, "instrumented run differs")
    static = V.purity(SRC)
    print("division sites", static, "executed", len(seen), "calls", sum(seen.values()), "all Fraction")
    if alive:
        raise SystemExit(1)
    print("ALL MUTANTS KILLED")


if __name__ == "__main__":
    main()
