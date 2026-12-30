#!/usr/bin/env python3
"""Independent re-checker for cert/hagihara_certificate.json.

Written from the mathematical statement only (no code shared with the
primary verifier / mutation suite / certificate builder).

Methods used (deliberately different from a symbolic-expansion verifier):
  * polynomial identities are proved by exact evaluation on product grids:
    a polynomial whose degree in variable i is <= d_i and which vanishes on
    a product grid with more than d_i distinct points in coordinate i is the
    zero polynomial.  Degree bounds are derived from the certificate data and
    printed. C04 uses d_i + 1 points and grid_zero uses d_i + 2.
  * discriminants are checked twice: by the closed-form cubic discriminant
    and by an exact Sylvester determinant Res(F, F') = (-1)^(m(m-1)/2) a_m Disc.
  * root isolation by an exact Sturm sequence, cross-checked by Descartes'
    rule of signs and an intermediate-value sign check; rational roots
    excluded by the rational root theorem.
  * f(n,t) evaluated directly from the binomial sum with incremental exact
    integer binomials, and independently as [y^n] phi(y)^n by truncated
    integer polynomial powering; long ranges use the certified recurrence in
    integer arithmetic with the a-priori denominator b^floor(m/2) (t = c/b),
    where every step is an exact division whose remainder must be zero.

Usage: /usr/bin/python3 -I -B independent_recheck.py [path_to_cert]
Prints one line per check, then ACCEPT (rc 0) or REJECT: <reason> (rc 1).
"""

import sys
import os
import re
import json
import hashlib
import ast
from pathlib import Path
from fractions import Fraction

ALLOWED_MODULES = ("ast", "fractions", "hashlib", "json", "os", "pathlib", "re", "sys")
FORBIDDEN_NAMES = ("float", "complex", "eval", "exec", "compile", "__import__")
EXPECTED_SCHEMA = "hagihara-ex37-pringsheim-v1"
EXPECTED_KEYS = (
    "L", "M", "Pw", "alpha_bracket", "beta_issue", "chi", "g",
    "hagihara_alpha_decimal_6", "p", "phi", "recurrence", "resultant_cofactor",
    "sanity_N", "schema", "telescoper_Q", "witnesses",
)


class Reject(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Reject(msg)


def report(tag, msg):
    print("PASS " + tag + ": " + msg)


# ---------------------------------------------------------------------------
# 0. self audit of this very source file
# ---------------------------------------------------------------------------

def self_audit():
    path = os.path.abspath(__file__)
    with open(path, "rb") as fh:
        raw = fh.read()
    src = raw.decode("utf-8")
    tree = ast.parse(src, filename=path)
    bad = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        line = str(getattr(node, "lineno", "?"))
        if isinstance(node, ast.Constant):
            tn = type(node.value).__name__
            if tn in ("float", "complex"):
                bad.append(tn + " constant at line " + line)
        elif isinstance(node, ast.Name):
            if node.id in FORBIDDEN_NAMES:
                bad.append("forbidden name " + node.id + " at line " + line)
        elif isinstance(node, ast.BinOp) or isinstance(node, ast.AugAssign):
            if isinstance(node.op, ast.Div):
                bad.append("true division at line " + line)
        elif isinstance(node, ast.Assert):
            bad.append("assert at line " + line)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_MODULES:
                    bad.append("import " + alias.name + " at line " + line)
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if node.level != 0 or mod.split(".")[0] not in ALLOWED_MODULES:
                bad.append("from-import " + mod + " at line " + line)
    if bad:
        raise Reject("self-audit failed: " + "; ".join(bad))
    report("C00 self-audit", str(nodes) + " AST nodes, no float/complex constants, no float name, "
           "no true division, no assert, imports within stdlib allow-list; source sha256="
           + hashlib.sha256(raw).hexdigest())


# ---------------------------------------------------------------------------
# 1. strict parsing
# ---------------------------------------------------------------------------

INT_RE = re.compile(r"\A-?(0|[1-9][0-9]*)\Z")
RAT_RE = re.compile(r"\A(-?)(0|[1-9][0-9]*)/([1-9][0-9]*)\Z")


def _json_no_float(s):
    raise Reject("JSON float literal " + s[:40])


def _json_no_const(s):
    raise Reject("JSON non-finite constant " + s)


def _json_pairs(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise Reject("duplicate JSON key " + repr(k))
        d[k] = v
    return d


def parse_int_str(s, label):
    need(type(s) is str, label + ": coefficient is not a string")
    need(len(s) <= 64 and INT_RE.fullmatch(s) is not None, label + ": bad integer string")
    need(s != "-0", label + ": negative zero")
    return int(s)


def parse_rat(s, label):
    need(type(s) is str, label + ": rational is not a string")
    need(len(s) <= 20000, label + ": rational too long")
    m = RAT_RE.fullmatch(s)
    need(m is not None, label + ": bad rational syntax")
    need(not (m.group(1) == "-" and m.group(2) == "0"), label + ": negative zero")
    num = int(m.group(2))
    if m.group(1) == "-":
        num = -num
    den = int(m.group(3))
    fr = Fraction(num, den)
    need(fr.numerator == num and fr.denominator == den, label + ": not in lowest terms")
    return fr


def parse_poly(obj, names, label):
    need(type(obj) is dict, label + ": polynomial is not an object")
    need(sorted(obj.keys()) == ["terms", "vars"], label + ": polynomial keys")
    need(type(obj["vars"]) is list and obj["vars"] == list(names),
         label + ": vars must be " + repr(list(names)))
    terms = obj["terms"]
    need(type(terms) is list and terms, label + ": require terms")
    out = {}
    nv = len(names)
    for term in terms:
        need(type(term) is list and len(term) == 2, label + ": malformed term")
        ex, cs = term
        need(type(ex) is list and len(ex) == nv, label + ": exponent vector length")
        for e in ex:
            need(type(e) is int and 0 <= e <= 64, label + ": bad exponent")
        c = parse_int_str(cs, label)
        need(c != 0, label + ": zero coefficient stored")
        key = tuple(ex)
        need(not out or key > next(reversed(out)), label + ": monomial order")
        out[key] = c
    return out


# ---------------------------------------------------------------------------
# 2. sparse polynomial arithmetic (dict: exponent tuple -> coefficient)
# ---------------------------------------------------------------------------

def p_norm(d):
    return {k: v for k, v in d.items() if v != 0}


def p_add(a, b):
    r = dict(a)
    for k, v in b.items():
        r[k] = r.get(k, 0) + v
    return p_norm(r)


def p_scale(a, c):
    return p_norm({k: v * c for k, v in a.items()})


def p_sub(a, b):
    return p_add(a, p_scale(b, -1))


def p_mul(a, b):
    r = {}
    for ka, va in a.items():
        for kb, vb in b.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            r[k] = r.get(k, 0) + va * vb
    return p_norm(r)


def p_const(c, nv):
    return p_norm({(0,) * nv: c})


def p_var(i, nv):
    e = [0] * nv
    e[i] = 1
    return {tuple(e): 1}


def p_pow(a, e, nv):
    r = p_const(1, nv)
    for _ in range(e):
        r = p_mul(r, a)
    return r


def p_deriv(a, i):
    r = {}
    for k, v in a.items():
        if k[i] > 0:
            kk = list(k)
            kk[i] -= 1
            kk = tuple(kk)
            r[kk] = r.get(kk, 0) + v * k[i]
    return p_norm(r)


def p_eval(a, pt):
    s = 0
    for k, v in a.items():
        term = v
        for x, e in zip(pt, k):
            if e:
                term = term * (x ** e)
        s = s + term
    return s


def p_deg(a, i):
    d = 0
    for k in a:
        if k[i] > d:
            d = k[i]
    return d


def p_split(a, i):
    """Coefficients w.r.t. variable i: {e: poly in the remaining variables}."""
    r = {}
    for k, v in a.items():
        rest = k[:i] + k[i + 1:]
        r.setdefault(k[i], {})
        r[k[i]][rest] = v
    return r


def product_grid(counts):
    pts = [[]]
    for c in counts:
        axis = [j - (c // 2) for j in range(c)]
        pts = [p + [x] for p in pts for x in axis]
    return pts


def grid_zero(fn, bounds, label):
    counts = [d + 2 for d in bounds]
    pts = product_grid(counts)
    for pt in pts:
        v = fn(pt)
        need(v == 0, label + ": identity fails at grid point " + repr(pt))
    return "degree bounds " + repr(list(bounds)) + ", grid " + "x".join(str(c) for c in counts) \
        + " = " + str(len(pts)) + " points"


def disc3(a, b, c, d):
    return b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d - 27 * a * a * d * d + 18 * a * b * c * d


def disc3_degree_bound(da, db, dc, dd):
    return max(2 * db + 2 * dc, da + 3 * dc, 3 * db + dd, 2 * da + 2 * dd, da + db + dc + dd)


def det_fraction(mat):
    n = len(mat)
    m = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        pv = m[col][col]
        det = det * pv
        inv = Fraction(pv.denominator, pv.numerator)
        for r in range(col + 1, n):
            if m[r][col] != 0:
                fac = m[r][col] * inv
                for cc in range(col, n):
                    m[r][cc] = m[r][cc] - fac * m[col][cc]
    return det


def sylvester_res(fc, gc):
    """fc, gc: coefficient lists highest degree first (formal degrees)."""
    mdeg = len(fc) - 1
    ndeg = len(gc) - 1
    size = mdeg + ndeg
    rows = []
    for i in range(ndeg):
        rows.append([0] * i + list(fc) + [0] * (size - i - len(fc)))
    for i in range(mdeg):
        rows.append([0] * i + list(gc) + [0] * (size - i - len(gc)))
    return det_fraction(rows)


# ---------------------------------------------------------------------------
# 3. f(n,t) by independent methods
# ---------------------------------------------------------------------------

def binom(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    r = 1
    for i in range(1, k + 1):
        r = r * (n - k + i) // i
    return r


def direct_scaled(m, c, b):
    """Return the integer b^floor(m/2) * f(m, c/b) from the binomial-sum definition."""
    kmax = m // 2
    c1 = binom(2 * m, m)
    c2 = 1
    cpow = 1
    bp = [1] * (kmax + 1)
    for i in range(1, kmax + 1):
        bp[i] = bp[i - 1] * b
    s = 0
    for k in range(kmax + 1):
        s += c1 * c2 * cpow * bp[kmax - k]
        if k < kmax:
            q, r = divmod(c1 * (m - 2 * k) * (m - 2 * k - 1), (2 * m - k) * (m + k + 1))
            need(r == 0, "internal binomial update not exact")
            c1 = q
            q, r = divmod(c2 * (m - k), k + 1)
            need(r == 0, "internal binomial update not exact")
            c2 = q
            cpow *= c
    return s


def direct_f(m, t):
    t = Fraction(t)
    return Fraction(direct_scaled(m, t.numerator, t.denominator), t.denominator ** (m // 2))


def coeff_power(base, m):
    """[y^m] base(y)^m for an integer/rational coefficient list base (index = degree)."""
    acc = [0] * (m + 1)
    acc[0] = 1
    nb = len(base)
    for _ in range(m):
        new = [0] * (m + 1)
        for i in range(m + 1):
            ai = acc[i]
            if ai == 0:
                continue
            top = min(nb - 1, m - i)
            for j in range(top + 1):
                bj = base[j]
                if bj:
                    new[i + j] += ai * bj
        acc = new
    return acc[m]


def phi_int_base(phi, c, b):
    """Integer coefficients of b^dt * phi(y, c/b), dt = deg_t phi; returns (list, dt)."""
    dt = p_deg(phi, 1)
    dy = p_deg(phi, 0)
    base = [0] * (dy + 1)
    for (ey, et), v in phi.items():
        base[ey] += v * (c ** et) * (b ** (dt - et))
    return base, dt


def power_f(phi, m, t):
    t = Fraction(t)
    base, dt = phi_int_base(phi, t.numerator, t.denominator)
    return Fraction(coeff_power(base, m), t.denominator ** (dt * m))


# ---------------------------------------------------------------------------
# 4. univariate helpers (Sturm etc.), lists index = degree, Fraction coeffs
# ---------------------------------------------------------------------------

def u_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def u_eval(a, x):
    s = Fraction(0)
    for c in reversed(a):
        s = s * x + c
    return s


def u_deriv(a):
    return u_trim([a[i] * i for i in range(1, len(a))])


def u_rem(a, b):
    a = [Fraction(x) for x in u_trim(a)]
    b = [Fraction(x) for x in u_trim(b)]
    need(len(b) > 0, "internal: division by zero polynomial")
    while len(a) >= len(b) and a:
        shift = len(a) - len(b)
        q = Fraction(a[-1].numerator * b[-1].denominator, a[-1].denominator * b[-1].numerator)
        for i in range(len(b)):
            a[shift + i] -= q * b[i]
        a = u_trim(a)
    return a


def sturm_chain(a):
    chain = [u_trim([Fraction(x) for x in a]), u_deriv([Fraction(x) for x in a])]
    while chain[-1]:
        r = u_rem(chain[-2], chain[-1])
        chain.append([-x for x in r])
    chain.pop()
    return chain


def sign(x):
    return (x > 0) - (x < 0)


def variations(signs):
    s = [v for v in signs if v != 0]
    return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])


def v_at(chain, x):
    return variations([sign(u_eval(q, x)) for q in chain])


def v_minus_inf(chain):
    return variations([sign(q[-1]) * (1 if (len(q) - 1) % 2 == 0 else -1) for q in chain])


def divisors(n):
    n = abs(n)
    out = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            if i != n // i:
                out.append(n // i)
        i += 1
    return sorted(out)


# ---------------------------------------------------------------------------
# main checking logic
# ---------------------------------------------------------------------------

def load_cert(path):
    try:
        with Path(path).open("rb") as stream:
            raw = stream.read(4 * 1024 * 1024)
    except OSError:
        raise Reject("cannot read certificate")
    need(len(raw) < 4 * 1024 * 1024, "certificate too large")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError:
        raise Reject("certificate is not pure ASCII")
    try:
        obj = json.loads(text, parse_float=_json_no_float, parse_constant=_json_no_const,
                         object_pairs_hook=_json_pairs)
        canon = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
    except (ValueError, RecursionError) as e:
        raise Reject("JSON parse error: " + type(e).__name__)
    need(canon.encode("ascii") == raw, "certificate bytes are not canonical JSON")
    return raw, obj


def main(argv):
    sys.set_int_max_str_digits(20000)
    self_audit()
    need(len(argv) <= 2, "usage: independent_recheck.py [path_to_cert]")
    if len(argv) == 2:
        path = argv[1]
    else:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert", "hagihara_certificate.json")
    raw, cert = load_cert(path)
    need(type(cert) is dict, "top level is not an object")
    need(tuple(sorted(cert.keys())) == EXPECTED_KEYS, "unexpected key set " + repr(sorted(cert.keys())))
    need(cert["schema"] == EXPECTED_SCHEMA, "schema mismatch")
    report("C01 format", "canonical JSON, ASCII, no duplicate keys, no JSON floats, exact key set, schema ok; "
           "cert sha256=" + hashlib.sha256(raw).hexdigest() + " (" + str(len(raw)) + " bytes)")

    YT = ("y", "t")
    phi = parse_poly(cert["phi"], YT, "phi")
    g = parse_poly(cert["g"], YT, "g")
    p = parse_poly(cert["p"], ("t",), "p")
    L = parse_poly(cert["L"], ("w", "t"), "L")
    M = parse_poly(cert["M"], ("w", "t"), "M")
    chi = parse_poly(cert["chi"], ("lam", "t"), "chi")
    Pw = parse_poly(cert["Pw"], ("z", "w", "t"), "Pw")
    Kc = parse_poly(cert["resultant_cofactor"], YT, "resultant_cofactor")
    need(type(cert["recurrence"]) is list and len(cert["recurrence"]) == 4, "recurrence must have 4 polys")
    rec = [parse_poly(a, ("n", "t"), "recurrence[" + str(i) + "]") for i, a in enumerate(cert["recurrence"])]
    need(type(cert["telescoper_Q"]) is list and len(cert["telescoper_Q"]) == 7, "telescoper_Q length")
    Qs = [parse_poly(q, ("n", "t"), "telescoper_Q[" + str(i) + "]") for i, q in enumerate(cert["telescoper_Q"])]
    for i, a in enumerate(rec):
        need(len(a) > 0, "recurrence[" + str(i) + "] is zero")
    need(type(cert["alpha_bracket"]) is list and len(cert["alpha_bracket"]) == 2, "alpha_bracket shape")
    lo = parse_rat(cert["alpha_bracket"][0], "alpha_bracket[0]")
    hi = parse_rat(cert["alpha_bracket"][1], "alpha_bracket[1]")
    beta = parse_rat(cert["beta_issue"], "beta_issue")
    dec6 = parse_rat(cert["hagihara_alpha_decimal_6"], "hagihara_alpha_decimal_6")
    sanity_n = cert["sanity_N"]
    need(type(sanity_n) is int and sanity_n == 36, "release requires sanity_N=36")
    wits_raw = cert["witnesses"]
    parameters = ["-1/2", "-4/25", "-17/100", "-33/200", "-31/200", "-153/1000"]
    need(type(wits_raw) is list and len(wits_raw) == len(parameters), "release witness count")
    witnesses = []
    for i, w in enumerate(wits_raw):
        lab = "witnesses[" + str(i) + "]"
        need(type(w) is dict and sorted(w.keys()) == ["f_value", "n_first_negative", "t"], lab + ": keys")
        nfn = w["n_first_negative"]
        need(w["t"] == parameters[i], "release witness parameter")
        need(type(nfn) is int and 3 <= nfn <= 20000, lab + ": n_first_negative out of range")
        witnesses.append((parse_rat(w["t"], lab + ".t"), nfn, parse_rat(w["f_value"], lab + ".f_value")))
    report("C02 parse", "all polynomials (integer coeffs, unique monomials, nonzero), rationals (lowest terms) "
           "and integers parsed strictly; " + str(len(rec)) + " recurrence coeffs, " + str(len(Qs))
           + " telescoper coeffs, " + str(len(witnesses)) + " witnesses, sanity_N=" + str(sanity_n))

    # own constructions -----------------------------------------------------
    y2, t2 = p_var(0, 2), p_var(1, 2)
    one2 = p_const(1, 2)
    phi_own = p_mul(p_add(one2, y2), p_add(p_add(one2, y2), p_mul(t2, p_mul(y2, y2))))
    need(phi == phi_own, "phi != (1+y)(1+y+t y^2)")
    # grid confirmation of the same fact
    msg = grid_zero(lambda pt: p_eval(phi, pt) - (1 + pt[0]) * (1 + pt[0] + pt[1] * pt[0] * pt[0]),
                    [max(p_deg(phi, 0), 3), max(p_deg(phi, 1), 1)], "phi")
    report("C03 claim1 phi", "phi == (1+y)(1+y+t*y^2) as exact sparse polynomials; also on grid: " + msg)

    # claim 2: f(N,t) == [y^N] phi^N, 0<=N<=sanity_N ------------------------
    dtphi = p_deg(phi, 1)
    total_pts = 0
    for nn in range(sanity_n + 1):
        bound = max(nn // 2, nn * dtphi)
        cnt = bound + 1
        for j in range(cnt):
            tv = j - (cnt // 2)
            lhs = direct_scaled(nn, tv, 1)
            base, _ = phi_int_base(phi, tv, 1)
            rhs = coeff_power(base, nn)
            need(lhs == rhs, "f(" + str(nn) + ",t) != [y^N]phi^N at t=" + str(tv))
            total_pts += 1
    report("C04 claim2 f vs [y^N]phi^N", "for N=0.." + str(sanity_n) + ": deg_t <= max(floor(N/2), N*deg_t phi)=N, "
           "checked at N+1 distinct integer t (" + str(total_pts) + " evaluations, binomial sum vs truncated powering)")

    # claim 3: g ------------------------------------------------------------
    g_from_phi = p_sub(p_mul(y2, p_deriv(phi, 0)), phi)
    need(g == g_from_phi, "g != y*phi' - phi")
    g_own = p_add(p_add(p_scale(p_mul(t2, p_pow(y2, 3, 2)), 2), p_mul(p_add(one2, t2), p_mul(y2, y2))),
                  p_const(-1, 2))
    need(g == g_own, "g != 2t y^3 + (1+t) y^2 - 1")
    phi_y = p_deriv(phi, 0)
    msg = grid_zero(lambda pt: p_eval(g, pt) - (pt[0] * p_eval(phi_y, pt) - p_eval(phi, pt)),
                    [max(p_deg(g, 0), p_deg(phi, 0)), max(p_deg(g, 1), p_deg(phi, 1))], "g")
    report("C05 claim3 g", "g == y*phi'(y) - phi(y) == 2t y^3+(1+t)y^2-1 exactly; grid: " + msg)

    # claim 4: p and disc_y(g) = 4p -------------------------------------------
    t1 = p_var(0, 1)
    one1 = p_const(1, 1)
    p_own = p_add(p_add(p_add(p_pow(t1, 3, 1), p_scale(p_pow(t1, 2, 1), -24)), p_scale(t1, 3)), one1)
    need(p == p_own, "p != t^3 - 24t^2 + 3t + 1")
    gs = p_split(g, 0)
    need(max(gs.keys()) == 3, "g is not a cubic in y")
    gco = [gs.get(e, {}) for e in (3, 2, 1, 0)]
    dg = [p_deg(c, 0) if c else 0 for c in gco]
    bnd = max(disc3_degree_bound(dg[0], dg[1], dg[2], dg[3]), p_deg(p, 0))
    msg1 = grid_zero(lambda pt: disc3(*[p_eval(c, pt) for c in gco]) - 4 * p_eval(p, pt), [bnd], "disc_y(g)")
    sb = 2 * max(dg) + 3 * max(dg)
    sb = max(sb, dg[0] + p_deg(p, 0))
    msg2 = grid_zero(lambda pt: sylvester_res([p_eval(c, pt) for c in gco],
                                              [3 * p_eval(gco[0], pt), 2 * p_eval(gco[1], pt), p_eval(gco[2], pt)])
                     - (-1) * p_eval(gco[0], pt) * 4 * p_eval(p, pt), [sb], "Res(g,g')")
    report("C06 claim4 p, disc_y(g)=4p", "p exact; closed-form disc: " + msg1 + "; Sylvester Res(g,g_y) = -a3*4p: " + msg2)

    # claim 5: p - 27 t^2 g(w,t) = L^2 M ------------------------------------
    w2, tw = p_var(0, 2), p_var(1, 2)
    L_own = p_add(p_add(p_scale(p_mul(w2, tw), 3), one2), tw)
    M_own = p_add(p_add(one2, tw), p_scale(p_mul(w2, tw), -6))
    need(L == L_own, "L != 3tw+1+t")
    need(M == M_own, "M != 1+t-6tw")
    bw = max(p_deg(g, 0), 2 * p_deg(L, 0) + p_deg(M, 0))
    bt = max(p_deg(p, 0), 2 + p_deg(g, 1), 2 * p_deg(L, 1) + p_deg(M, 1))
    msg = grid_zero(lambda pt: p_eval(p, (pt[1],)) - 27 * pt[1] * pt[1] * p_eval(g, (pt[0], pt[1]))
                    - p_eval(L, pt) ** 2 * p_eval(M, pt), [bw, bt], "p-27t^2 g = L^2 M")
    report("C07 claim5 p-27t^2 g(w)=L^2 M", "L, M exact; vars (w,t): " + msg)

    # claim 6: Sturm root isolation -------------------------------------------
    pu = [Fraction(0)] * (p_deg(p, 0) + 1)
    for (e,), v in p.items():
        pu[e] = Fraction(v)
    chain = sturm_chain(pu)
    need(lo < hi, "alpha bracket not ordered")
    for x, nm in ((Fraction(-1), "-1"), (Fraction(0), "0"), (lo, "lo"), (hi, "hi")):
        need(u_eval(pu, x) != 0, "p vanishes at " + nm)
    vinf = v_minus_inf(chain)
    vm1 = v_at(chain, Fraction(-1))
    v0 = v_at(chain, Fraction(0))
    vlo = v_at(chain, lo)
    vhi = v_at(chain, hi)
    need(vinf - v0 == 1, "p does not have exactly one real root in (-inf,0]")
    need(vm1 - v0 == 1, "p does not have exactly one real root in (-1,0)")
    need(vlo - vhi == 1, "p does not have exactly one root in (lo,hi)")
    need(Fraction(-1) < lo and hi < Fraction(0), "bracket not inside (-1,0)")
    need(sign(u_eval(pu, lo)) * sign(u_eval(pu, hi)) == -1, "no sign change of p on bracket")
    need(hi - lo <= Fraction(1, 2 ** 60), "bracket wider than 2^-60")
    need((lo, hi) == (Fraction(-694723988058456011, 2**62),
                      Fraction(-2778895952233824043, 2**64)), "release bracket changed")
    # Descartes on p(-x): one sign change -> exactly one negative root
    neg = [c * (1 if i % 2 == 0 else -1) for i, c in enumerate(pu)]
    need(variations([sign(c) for c in neg]) == 1, "Descartes: p(-x) does not have exactly one sign change")
    # rational root theorem
    lead = pu[-1]
    const = pu[0]
    need(lead.denominator == 1 and const.denominator == 1, "internal: p not integral")
    need(const != 0, "p has root 0")
    for dnum in divisors(const.numerator):
        for dden in divisors(lead.numerator):
            for sgn in (1, -1):
                need(u_eval(pu, Fraction(sgn * dnum, dden)) != 0, "p has a rational root")
    need(beta == Fraction(-200065405507, 2 ** 40), "beta_issue != -200065405507/2^40")
    need(Fraction(-1) < beta and beta < lo, "not -1 < beta < lo")
    need(dec6 == Fraction(-30129, 200000), "hagihara_alpha_decimal_6 != -30129/200000")
    need(abs(lo - dec6) < Fraction(1, 10 ** 6), "|lo - (-0.150645)| >= 1e-6")
    need(abs(hi - dec6) < Fraction(1, 10 ** 6), "|hi - (-0.150645)| >= 1e-6")
    report("C08 claim6 alpha", "Sturm chain length " + str(len(chain)) + ": V(-inf)-V(0)=" + str(vinf - v0)
           + ", V(-1)-V(0)=" + str(vm1 - v0) + ", V(lo)-V(hi)=" + str(vlo - vhi)
           + "; p(lo)p(hi)<0; hi-lo=" + str(hi - lo) + " <= 2^-60; Descartes(p(-x))=1; no rational roots "
           "(rational root theorem); -1 < beta=" + str(beta) + " < lo; |lo-dec6|<1e-6")

    # claim 7: chi and disc_lam(chi) = 16 p^3 ---------------------------------
    l2, tl = p_var(0, 2), p_var(1, 2)
    chi_own = p_scale(p_mul(tl, p_pow(l2, 3, 2)), 4)
    chi_own = p_add(chi_own, p_mul(p_add(p_add(p_pow(tl, 2, 2), p_scale(tl, -22)), one2), p_pow(l2, 2, 2)))
    chi_own = p_sub(chi_own, p_mul(p_add(p_add(p_scale(p_pow(tl, 2, 2), 22), p_scale(tl, -22)), p_const(4, 2)), l2))
    chi_own = p_add(chi_own, p_add(p_scale(p_pow(tl, 3, 2), -4), p_pow(tl, 2, 2)))
    need(chi == chi_own, "chi != 4t lam^3 + (t^2-22t+1) lam^2 - (22t^2-22t+4) lam - 4t^3 + t^2")
    cs = p_split(chi, 0)
    need(max(cs.keys()) == 3, "chi not cubic in lam")
    cco = [cs.get(e, {}) for e in (3, 2, 1, 0)]
    dc = [p_deg(c, 0) if c else 0 for c in cco]
    p3deg = 3 * p_deg(p, 0)
    bnd = max(disc3_degree_bound(dc[0], dc[1], dc[2], dc[3]), p3deg)
    msg1 = grid_zero(lambda pt: disc3(*[p_eval(c, pt) for c in cco]) - 16 * p_eval(p, pt) ** 3, [bnd], "disc_lam(chi)")
    sb = max(2 * max(dc) + 3 * max(dc), dc[0] + p3deg)
    msg2 = grid_zero(lambda pt: sylvester_res([p_eval(c, pt) for c in cco],
                                              [3 * p_eval(cco[0], pt), 2 * p_eval(cco[1], pt), p_eval(cco[2], pt)])
                     + p_eval(cco[0], pt) * 16 * p_eval(p, pt) ** 3, [sb], "Res(chi,chi')")
    report("C09 claim7 chi, disc=16p^3", "chi exact; closed-form disc: " + msg1 + "; Sylvester: " + msg2)

    # claim 8: disc_w(Pw) = z * (z^3 chi(1/z,t)) --------------------------------
    z3, w3, t3 = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    one3 = p_const(1, 3)
    pw_own = p_mul(p_mul(t3, z3), p_pow(w3, 3, 3))
    pw_own = p_add(pw_own, p_mul(p_mul(p_add(one3, t3), z3), p_pow(w3, 2, 3)))
    pw_own = p_add(pw_own, p_mul(p_sub(p_scale(z3, 2), one3), w3))
    pw_own = p_add(pw_own, z3)
    need(Pw == pw_own, "Pw != t z w^3 + (1+t) z w^2 + (2z-1) w + z")
    ws = p_split(Pw, 1)
    need(max(ws.keys()) == 3, "Pw not cubic in w")
    wco = [ws.get(e, {}) for e in (3, 2, 1, 0)]  # polys in (z,t)

    def rev_chi(zv, tv):
        s = 0
        for (el, et), v in chi.items():
            s += v * zv ** (3 - el) * tv ** et
        return s

    bz = max(disc3_degree_bound(*[p_deg(c, 0) if c else 0 for c in wco]), 1 + 3)
    btt = max(disc3_degree_bound(*[p_deg(c, 1) if c else 0 for c in wco]), max(dc))
    msg1 = grid_zero(lambda pt: disc3(*[p_eval(c, pt) for c in wco]) - pt[0] * rev_chi(pt[0], pt[1]),
                     [bz, btt], "disc_w(Pw)")
    mz = max(p_deg(c, 0) if c else 0 for c in wco)
    mt = max(p_deg(c, 1) if c else 0 for c in wco)
    sbz = max(5 * mz, p_deg(wco[0], 0) + 4)
    sbt = max(5 * mt, p_deg(wco[0], 1) + max(dc))
    msg2 = grid_zero(lambda pt: sylvester_res([p_eval(c, pt) for c in wco],
                                              [3 * p_eval(wco[0], pt), 2 * p_eval(wco[1], pt), p_eval(wco[2], pt)])
                     + p_eval(wco[0], pt) * pt[0] * rev_chi(pt[0], pt[1]), [sbz, sbt], "Res(Pw,Pw_w)")
    report("C10 claim8 disc_w(Pw)=z*rev(chi)", "Pw exact; vars (z,t) closed-form: " + msg1 + "; Sylvester: " + msg2)

    # claim 9: y^3 chi(phi/y, t) = g K ------------------------------------------
    dyphi = p_deg(phi, 0)

    def lhs9(pt):
        yv, tv = pt
        ph = p_eval(phi, pt)
        s = 0
        for (el, et), v in chi.items():
            s += v * ph ** el * yv ** (3 - el) * tv ** et
        return s

    by = max(max(el * dyphi + 3 - el for (el, et) in chi), p_deg(g, 0) + p_deg(Kc, 0))
    bt = max(max(et + el * dtphi for (el, et) in chi), p_deg(g, 1) + p_deg(Kc, 1))
    msg = grid_zero(lambda pt: lhs9(pt) - p_eval(g, pt) * p_eval(Kc, pt), [by, bt], "y^3 chi(phi/y) = g K")
    report("C11 claim9 y^3 chi(phi/y)=gK", "vars (y,t): " + msg)

    # claim 10: telescoping identity in (n,t,y) ---------------------------------
    nq = len(Qs)
    r_order = len(rec) - 1

    def tele(pt):
        nv, tv, yv = pt
        ph = p_eval(phi, (yv, tv))
        php = p_eval(phi_y, (yv, tv))
        lhs = 0
        for j, a in enumerate(rec):
            lhs += p_eval(a, (nv, tv)) * ph ** j * yv ** (r_order - j)
        qv = 0
        qd = 0
        for i, q in enumerate(Qs):
            qi = p_eval(q, (nv, tv))
            qv += qi * yv ** i
            if i > 0:
                qd += i * qi * yv ** (i - 1)
        rhs = yv * qd * ph + (nv + 1) * qv * php * yv - (nv + r_order) * qv * ph
        return lhs - rhs

    bn = max(max(p_deg(a, 0) for a in rec), max(p_deg(q, 0) for q in Qs) + 1)
    bt = max(max(p_deg(a, 1) + j * dtphi for j, a in enumerate(rec)), max(p_deg(q, 1) for q in Qs) + dtphi)
    byy = max(max(j * dyphi + r_order - j for j in range(len(rec))), (nq - 1) + dyphi)
    msg = grid_zero(tele, [bn, bt, byy], "telescoping identity")
    # direct recurrence check on f
    tvals = [Fraction(-1, 2), Fraction(1, 3), Fraction(2), Fraction(-7, 5), Fraction(3, 11), Fraction(-153, 1000)]
    for tv in tvals:
        fv = [direct_f(m, tv) for m in range(34)]
        for nv in range(31):
            s = sum(p_eval(a, (nv, tv)) * fv[nv + j] for j, a in enumerate(rec))
            need(s == 0, "sum a_j f(n+j) != 0 at n=" + str(nv) + ", t=" + str(tv))
    # leading n^3 coefficients
    for j, a in enumerate(rec):
        lead_n3 = {(et,): v for (en, et), v in a.items() if en == 3}
        need(p_deg(a, 0) <= 3, "recurrence[" + str(j) + "] has n-degree > 3")
        chij = p_scale(cs.get(j, {}), 2)
        need(lead_n3 == p_mul(p, chij), "n^3 coefficient of a_" + str(j) + " != 2 p(t) [lam^j]chi")
    report("C12 claim10 recurrence", "telescoping identity in (n,t,y): " + msg
           + "; sum_j a_j f(n+j,t)=0 for n=0..30 at t in " + ", ".join(str(x) for x in tvals)
           + "; [n^3]a_j == 2 p(t) [lam^j]chi for j=0..3")

    # claim 11: witnesses -----------------------------------------------------------
    dt_rec = max(p_deg(a, 1) for a in rec)
    for wi, (tw_, nfirst, fval) in enumerate(witnesses):
        lab = "witness " + str(wi) + " (t=" + str(tw_) + ", N=" + str(nfirst) + ")"
        need(Fraction(-1) < tw_ and tw_ < lo, lab + ": t not in (-1, lo)")
        c, b = tw_.numerator, tw_.denominator
        # integer coefficient polys in n:  b^dt_rec * a_j(n, c/b)
        aint = []
        for a in rec:
            d = {}
            for (en, et), v in a.items():
                d[en] = d.get(en, 0) + v * c ** et * b ** (dt_rec - et)
            aint.append(sorted(d.items()))
        checkpoints = set(range(min(nfirst, 40) + 1))
        for i in range(1, 9):
            checkpoints.add(nfirst * i // 8)
        checkpoints.add(max(nfirst - 1, 0))
        direct_vals = {}
        for m in sorted(checkpoints):
            direct_vals[m] = direct_scaled(m, c, b)
        # independent truncated powering cross-check
        pow_ms = [m for m in sorted(checkpoints) if m <= 40]
        if nfirst <= 400 and nfirst not in pow_ms:
            pow_ms.append(nfirst)
        for m in pow_ms:
            need(power_f(phi, m, tw_) == Fraction(direct_vals[m], b ** (m // 2)),
                 lab + ": direct sum and [y^m]phi^m disagree at m=" + str(m))
        # recurrence in integers with a-priori denominator b^floor(m/2)
        window = []
        min_pos = None
        for m in range(nfirst + 1):
            if m < 3:
                fm = direct_vals[m] if m in direct_vals else direct_scaled(m, c, b)
            else:
                nv = m - 3
                av = [sum(cf * nv ** e for e, cf in aint[j]) for j in range(4)]
                need(av[3] != 0, lab + ": leading recurrence coefficient vanishes at n=" + str(nv))
                k3 = m // 2
                s = 0
                for j in range(3):
                    s += av[j] * window[j] * b ** (k3 - (nv + j) // 2)
                fm, r = divmod(-s, av[3])
                need(r == 0, lab + ": recurrence step not integral at m=" + str(m))
            if m in direct_vals:
                need(fm == direct_vals[m], lab + ": recurrence disagrees with direct sum at m=" + str(m))
            if m < nfirst:
                need(fm > 0, lab + ": f(" + str(m) + ",t) is not > 0")
            else:
                need(fm < 0, lab + ": f(N,t) is not < 0")
                need(Fraction(fm, b ** (m // 2)) == fval, lab + ": f_value mismatch")
                need(Fraction(direct_vals[m], b ** (m // 2)) == fval, lab + ": direct f_value mismatch")
            window.append(fm)
            if len(window) > 3:
                window.pop(0)
        report("C13." + str(wi) + " claim11 witness", lab + ": -1<t<lo; f(m,t)>0 for 0<=m<N and f(N,t)=f_value<0 "
               "(integer recurrence with exact-division checks; " + str(len(direct_vals))
               + " direct binomial-sum checkpoints; " + str(len(pow_ms)) + " [y^m]phi^m powering checks); "
               "f_value has " + str(len(str(fval.numerator))) + "-digit numerator")
    print("ACCEPT")
    return 0


if __name__ == "__main__":
    try:
        rc = main(sys.argv)
    except Reject as exc:
        print("REJECT: " + str(exc))
        rc = 1
    except BaseException as exc:
        print("REJECT: internal " + type(exc).__name__)
        rc = 1
    sys.exit(rc)
